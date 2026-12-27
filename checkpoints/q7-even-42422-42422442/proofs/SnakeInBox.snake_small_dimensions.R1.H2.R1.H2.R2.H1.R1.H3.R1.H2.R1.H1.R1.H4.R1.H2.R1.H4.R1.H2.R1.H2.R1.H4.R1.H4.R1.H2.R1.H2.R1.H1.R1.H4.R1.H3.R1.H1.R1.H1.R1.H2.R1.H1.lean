import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 891820490707468344) (lf 57349)) (node (lf 10773348923200854310916) (lf 8264952076524132401176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 70922862534705) (lf 137997836484616) (lf 70922862534705) (lf 70922862534705)) (node (lf 197919140266084) (lf 1130533264412213352) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 756688309476966532) (lf 810734798842003486) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90671650296583557193433100) (lf 6420241643651337650206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 936833944174329870) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 9445615746041636225032) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 14362673238) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 15570526312) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 936857583674327054) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 11677319184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 963869282075738164) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 129752774836272) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195173) (lf 16509747248) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 9445795923012080205892) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 139648178307096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 9445363544462503018504) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 1597608) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060967) (lf 8265006123018195828766) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223433) (lf 1130504671472320532) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 78074720927756) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626131) (lf 954846689523597328) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 7527091331768779194412) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 1130504672546062372) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067201) (lf 738671705970737172) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715094462613) (lf 589840) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1144014369366540342) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1130537659237564472) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 15570878568) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074117765) (lf 3211649) (lf 9445804936808404729936) (lf 11074117765)) (node (lf 92919941079177) (lf 6715389547731715719196) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023044231) (lf 1130511268005314572) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523735147) (lf 7231799291609604079624) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828892453707908) (lf 918829986596020270) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1071952929991475342) (lf 1008900885806055468) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 85222217875478) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7674674273965792755724) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957683957892) (lf 92369580179472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 139649520484396) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 1130538757407031332) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 972859988790083606) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 6346391613663047041048) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 9371954901322555981888) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 135255768875116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 918817891968114712) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 105563585773596) (lf 3154485291) (lf 3154485291)) (node (lf 12101460473106039078920) (lf 1130538755796418572) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17248936169) (lf 135249057988616) (lf 17248936169) (lf 17248936169))) (node (node (lf 26939175854093) (lf 1144019866924638272) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 918834390816620598) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 11007123492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985273) (lf 107761669537806) (lf 17248985273) (lf 17248985273))) (node (node (lf 118208171548823) (lf 116559507521552) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 9371864819434403758126) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 1071947981182058534) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 13288898596) (lf 3162391) (lf 3162391))) (node (node (lf 855771350710796430) (lf 11275534360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 139652339056726) (lf 8523341871) (lf 8523341871)) (node (lf 7986864231) (lf 972891879123910736) (lf 7986864231) (lf 7986864231)) (node (lf 3457359) (lf 1044936275599491120) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 972886383511928888) (lf 1138821)) (node (lf 125905692598437) (lf 100065759117336) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705601584) (lf 1130511267736879112) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 197919140249672) (lf 1071986464089030764) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 92369178402950) (lf 954849988058832926) (lf 92369178402950) (lf 92369178402950)) (node (lf 130303739125925) (lf 94568603549726) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1130531059349127182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16309182643) (lf 1062958372838277128) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7084333445201925619756) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 15973179502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720445434923434046) (lf 8560226076996030562318) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 48929945346069) (lf 954862082686615568) (lf 48929945346069) (lf 48929945346069)) (node (lf 499763) (lf 112162266251316) (lf 499763) (lf 499763)) (node (lf 876645) (lf 138005084799024) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 118759604551736) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 1071971073811923024) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 7895918118056491204636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 698139315498287116) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1639370194860933164) (lf 7969633025762309292040) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 81000834017453136398098436) (lf 878297596391964716) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91276186993368266130636814) (lf 112160789856286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388905489) (lf 936833944576983060) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975260727) (lf 9395634188) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99516339658901) (lf 711654505045000208) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 9371810775139363586092) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691760790363645214744) (lf 138001998184484) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2105569) (lf 9445705824631253565460) (lf 2105569) (lf 2105569))) (node (node (lf 101715094446217) (lf 14227767312) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 936856485035114564) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 16510402678) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 95662008287248) (lf 9445831973799331790956) (lf 13221798021)) (node (lf 128104447402121) (lf 9371720694350722990108) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 1130517865075179532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735087) (lf 8559964864919107715080) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154255887) (lf 13087653934) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 95668786495534) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 108862054252566) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 1153030365654286348) (lf 17249001717) (lf 17249001717))) (node (node (lf 30238650343447) (lf 864777994168942608) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 7527091332868290822190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 882796796832153638) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 7674728322658879438870) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 7526983234382605828120) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 14227767368) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 138002669551696) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 108862657396772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 1143997876692082712) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 8265060165114212745244) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1130485979371716622) (lf 1679437) (lf 1679437)) (node (lf 15906709713) (lf 9002758780282980319240) (lf 15906709713) (lf 15906709713))) (node (node (lf 44533509398543) (lf 589891) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 105564391145536) (lf 31339638464533) (lf 31339638464533)) (node (lf 188024407916631) (lf 1269808) (lf 188024407916631) (lf 188024407916631)) (node (lf 17248887001) (lf 127552879132686) (lf 17248887001) (lf 17248887001))) (node (node (lf 100615985488019) (lf 783720896249823248) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 123156980039726) (lf 12953526455) (lf 12953526455)) (node (lf 14967038111) (lf 1130538757541249062) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 135250937036836) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140077751713934) (lf 7527046284777389129752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 698136016694919176) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 1130533262801600592) (lf 16577798375) (lf 16577798375)) (node (lf 3473751) (lf 1107986671322202160) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 9445669815625443835960) (lf 1138823)) (node (lf 125906229502117) (lf 10201137176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 1130517864806744072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908965) (lf 1108016360619688046) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 1144001175226966046) (lf 13624254603) (lf 13624254603)) (node (lf 846771849111306380) (lf 9371729702649489375262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 22415015950) (lf 1107970730014720014) (lf 22415015950) (lf 22415015950)) (node (lf 1675403390463279156) (lf 9445669789237164769288) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 29139004497941) (lf 92369177477136) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 95669054717996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 16846340214) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 82473304375316) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759285257) (lf 1008906378532012048) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 942183) (lf 108864000450616) (lf 942183) (lf 942183)) (node (lf 3260711) (lf 140749837434936) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 1062968272603676760) (lf 2483200005)) (node (lf 100616656707719) (lf 810740302372831260) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 738675560435449868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726093) (lf 891794099206782984) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479093893) (lf 94568939323436) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 9371954882630858309662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15034097868) (lf 1071941933398343700) (lf 15034097868) (lf 15034097868)) (node (lf 17114783987) (lf 135249326424076) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626117) (lf 810733698323546128) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 8265060173910305767468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272279) (lf 1130531060825522212) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 118757322850326) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 5829873772398985314328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 139650191573046) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 1044942876092203076) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 135253889826896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 112163272884240) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 1130531059214909452) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 101164197019656) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911367) (lf 954862082686738484) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381430800) (lf 819754099502661684) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 117112149942421) (lf 1130522263792844822) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 9445705820233207054348) (lf 17249001705) (lf 17249001705))) (node (node (lf 30238650327047) (lf 1144001175226662928) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 9371765740242601426990) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 936839992360697894) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 936857584211197974) (lf 3162383) (lf 3162383))) (node (node (lf 846763051944411276) (lf 783718704340123672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 116561923440716) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 138004280164456) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 8707836070477622345764) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 954848888547205148) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 1130493675953225742) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198504) (lf 1152996279987863560) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 44533509398537) (lf 13691805772) (lf 44533509398537) (lf 44533509398537)) (node (lf 93089501971846011145191444) (lf 12886278208) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 13154607172) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913527000) (lf 140747018862606) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118208171532423) (lf 1008900880973791248) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703145) (lf 7527091336166825705524) (lf 106115288703145) (lf 106115288703145)) (node (lf 8657838161) (lf 138001863180336) (lf 8657838161) (lf 8657838161)) (node (lf 3391773) (lf 130853024677926) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 6715398552731947221016) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 698140414741495816) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 1130538760359821392) (lf 16040911047) (lf 16040911047)) (node (lf 3277145) (lf 118760544075824) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1153030369412382788) (lf 1204363)) (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 1130533257969762312) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449976939) (lf 7231754255613330292744) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 98967322124340) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7084369466302363254814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 738675560972320788) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 9445705818034183798792) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840614172431630340) (lf 819738698689216528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 7527082324569524437036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1130494776941264932) (lf 53332287348809) (lf 53332287348809)) (node (lf 70927023611969) (lf 118757188632596) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10330428896601853558792) (lf 1008911876090232848) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548459) (lf 7527136373262611120182) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 972878684984377400) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 127556503011396) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 1153049061244272744) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 954855490448949276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284410613892) (lf 85221546786828) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676909) (lf 9076464691784659927048) (lf 15906676909) (lf 15906676909))) (node (node (lf 918820095354028164) (lf 13087637548) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384938639) (lf 819749701456150572) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 10403102742) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 7969732107153134878732) (lf 17114783959) (lf 17114783959))) (node (node (lf 6641530511650192507012) (lf 954848888546885648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 116559775957036) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 1130534359360454692) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293443) (lf 135249997512726) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 702645109585575960) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 8265096213702441074752) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 1130534361507938372) (lf 7852630117) (lf 7852630117)) (node (lf 3522871) (lf 140751984918616) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617434119) (lf 548880) (lf 2617434119) (lf 2617434119)) (node (lf 8560118005452542083208) (lf 7527091322972686172188) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 1130534357749841932) (lf 57730333810761) (lf 57730333810761)) (node (lf 1144045712696983726) (lf 118756383326216) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95668115988618) (lf 1144014369366499382) (lf 95668115988618) (lf 95668115988618)) (node (lf 12148170899) (lf 1008905283852566580) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 1071941933532561430) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 90169483231246) (lf 16577798329) (lf 16577798329))) (node (node (lf 100615582834835) (lf 100066832859152) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 9371810776238875213870) (lf 35737953542169) (lf 35737953542169)) (node (lf 794653) (lf 1044926383417786406) (lf 794653) (lf 794653)) (node (lf 3457297) (lf 9445669796933746163734) (lf 3457297) (lf 3457297))) (node (node (lf 157234323775510) (lf 92369177870360) (lf 157234323775510) (lf 157234323775510)) (node (lf 4228309039) (lf 117661971955796) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 138004682817646) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 9445669805729839185958) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205143287027277830) (lf 1144000075715338268) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 864783498035593246) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 882790748645785614) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753327947984) (lf 7969822176946659196936) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10035389090457605750792) (lf 14362001443) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973740181) (lf 1376328) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 13959913552) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153056760108089528) (lf 7674728318260832927758) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 7895918115861830975622) (lf 864786790262095888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 8265006135112823734324) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490641) (lf 138002668585008) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473695) (lf 13959299120) (lf 3473695) (lf 3473695))) (node (node (lf 29140078338053) (lf 95667712540696) (lf 29140078338053) (lf 29140078338053)) (node (lf 9371810785588483047582) (lf 738675560167014408) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15503777959) (lf 1071975468972752984) (lf 15503777959) (lf 15503777959)) (node (lf 3473761) (lf 140750776959024) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 7674728341350577111096) (lf 90119)) (node (lf 10773348927598900822020) (lf 98966247473176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779568176) (lf 828747552714588168) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1621353597059760200) (lf 1071984265065775208) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83572078723204) (lf 819741998096760862) (lf 83572078723204) (lf 83572078723204)) (node (lf 90673421184014633310388236) (lf 7084324430306089467934) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062963875027697860) (lf 1130517865209397262) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443662515) (lf 936857583271673864) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 15033761888) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 16846225512) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 972886380693356558) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1144009971319816208) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 12080185396) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668560) (lf 138004547862576) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227941) (lf 17180917808) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3228021) (lf 9445804930211334963268) (lf 1089541)) (node (lf 10847144912193109418018) (lf 6346391615862070296604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1728707) (lf 1107970729612066824) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 78074452492296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 783720896249823267) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 105563719991326) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416017) (lf 882790749048438804) (lf 5436416017) (lf 5436416017)) (node (lf 1103514964915290292) (lf 666609713886167052) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670547) (lf 963853888912556048) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 100067101294636) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972287513) (lf 882795697320525860) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067233) (lf 1062930883168043028) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307280507029) (lf 1008918473160097808) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 7896125297933001785398) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1130538758749208632) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 15839314028) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221601413) (lf 86865915133968) (lf 9445831958406169002064) (lf 13221601413)) (node (lf 128104447402149) (lf 7527046286976412385308) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200121538) (lf 108862054170636) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826438324271) (lf 891795198718427144) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 918841538044854318) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 11544100908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 1130504671606538262) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421687) (lf 7969876222341210996748) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7822230220957885309060) (lf 774706000279355408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 7527082325669036064814) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 91269867372582) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 891813891355901974) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 6420178589958019465240) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 139650862661696) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1153029267149291588) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 135255903092846) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 954846689523949592) (lf 10134610055) (lf 10134610055)) (node (lf 3020251147) (lf 918820090991411228) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 1153006726154289164) (lf 15772262603) (lf 15772262603)) (node (lf 16040927441) (lf 140746616209416) (lf 16040927441) (lf 16040927441))) (node (node (lf 44531361898509) (lf 112161125400648) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 963870387090407478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098997070629994644) (lf 16845668388) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443580633) (lf 13288718350) (lf 16443580633) (lf 16443580633))) (node (node (lf 100615582834823) (lf 123156577386512) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 116559910174766) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 1130534359494672422) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 114360215797796) (lf 3277079) (lf 3277079))) (node (node (lf 999886538786652302) (lf 1144006674530418712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 139653010145376) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 1130522267685158992) (lf 7449927719) (lf 7449927719)) (node (lf 3539279) (lf 1062950674377408560) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1044943977549987896) (lf 1204357)) (node (lf 99517145063557) (lf 7527136356769936703512) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806492703664705568816) (lf 108862054137864) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1908967) (lf 1130534364192292972) (lf 1908967) (lf 1908967))) (node (node (lf 92369178402948) (lf 963857187447791646) (lf 92369178402948) (lf 92369178402948)) (node (lf 103915460010125) (lf 7084333437505344225310) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027648652) (lf 1071941932995690510) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056519836713138) (lf 1107994369112064008) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 783720897994670124) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 16846274670) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 9445669792535699652622) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 31337759301641) (lf 12080021520) (lf 31337759301641) (lf 31337759301641)) (node (lf 499755) (lf 7896161325630509187124) (lf 499755) (lf 499755)) (node (lf 942181) (lf 135250333057072) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 127555697705016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3277175) (lf 1107999870830952528) (lf 4630585349)) (node (lf 100617059377319) (lf 86871887822876) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 698140415009931276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13429720636300764741676) (lf 8559928836122088685576) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049483) (lf 810742501865848876) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 116558836432926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 972862741596012564) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975162455) (lf 13288701964) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117108525703317) (lf 92369445945360) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 918828887084433452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 972867689868099620) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105537) (lf 9445831925420820168724) (lf 2105537) (lf 2105537))) (node (node (lf 119307280490633) (lf 14362001424) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 117659958689846) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1130517868833275972) (lf 1990891) (lf 1990891)) (node (lf 3309873) (lf 17181491328) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 4832387088) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 6715398554930970476572) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 972862741059141644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114718443) (lf 9445408580458776805384) (lf 17114718443) (lf 17114718443))) (node (node (lf 3154370575) (lf 1144009971319816227) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622097) (lf 1008901985317683246) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530437) (lf 138001998069782) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896681) (lf 9445669791436188024844) (lf 16577896681) (lf 16577896681))) (node (node (lf 47830836387863) (lf 86866250678288) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 7896026214343152943150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 8560172038198548529174) (lf 3326217) (lf 3326217))) (node (node (lf 86321998758028) (lf 86871619387416) (lf 86321998758028) (lf 86321998758028)) (node (lf 12684992669) (lf 14362001480) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 118760544624728) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 972867685371478052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 711654507528044572) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 10403037198) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248919761) (lf 9445480638052814864392) (lf 17248919761) (lf 17248919761))) (node (node (lf 26939175837705) (lf 1597512) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 918839888374759488) (lf 64325255864357) (lf 64325255864357)) (node (lf 188022394642454) (lf 2056240) (lf 188022394642454) (lf 188022394642454)) (node (lf 17248886969) (lf 129751902421006) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171532435) (lf 810742494416699408) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107875993) (lf 9371954891426951331886) (lf 101717107875993) (lf 101717107875993)) (node (lf 17114587295) (lf 1153012774474874918) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 140748495257636) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1130481580922486792) (lf 17114341567) (lf 17114341567)) (node (lf 15638257863) (lf 1071971070926241872) (lf 15638257863) (lf 15638257863)) (node (lf 3490135) (lf 108864805044272) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 936857587298205764) (lf 1204359)) (node (lf 125906229436549) (lf 7896125281440327368728) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 972862740790706184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241449) (lf 1130538762373087342) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 94569275613228) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674276) (lf 6715425577628246376478) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 183625824469006) (lf 698140415546802196) (lf 183625824469006) (lf 183625824469006)) (node (lf 1675403390463148084) (lf 8560262102494514708488) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 46731190542357) (lf 774702701744422928) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 9371729710346070769708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 17181139072) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099197104318) (lf 101165002326036) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945329673) (lf 12214255632) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414164371881738282) (lf 123157382692916) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 843843) (lf 138001998348344) (lf 843843) (lf 843843)) (node (lf 3309863) (lf 13289160772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 1153040265151250520) (lf 4630683653)) (node (lf 127005875314855) (lf 864783497901375516) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 1130493675819008012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 8559955857719852957704) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552835717) (lf 918828892922937388) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 139648580960286) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 1130534358286712852) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 140746884644876) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 819740897712504848) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 112161729380396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509721) (lf 1062939682415673380) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 129752439291926) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 756690509505986584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150015983770) (lf 918839882200711232) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1130531062973005892) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 140751448047696) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 116553870237712) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 7527082315773431414812) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 1062934733606715404) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718383) (lf 107761266884616) (lf 17114718383) (lf 17114718383))) (node (node (lf 783713206178758790) (lf 12080144436) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 864790095776448564) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 1044920335768289302) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001689) (lf 82472901722126) (lf 17249001689) (lf 17249001689))) (node (node (lf 47832447049751) (lf 94569274638352) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 7527136368864564609070) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126021966727823514) (lf 1130517866820010022) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3244303) (lf 972886381230227478) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 810740302104395800) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 117661435084876) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 129755660902508) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 9445705833427346587684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 963856087936163868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 747682759824424974) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723298000) (lf 7231952413996934955016) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10035244958226898321416) (lf 963886874261880899) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025198314593337380) (lf 112161460944968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 16845930564) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153056760913526968) (lf 828740400520232974) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118209782210711) (lf 11543085072) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 8264961099116549947444) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585337444088873040) (lf 13288824880) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3359007) (lf 135251071254566) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 783709902878392344) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 1130485978969063432) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 1153035864219058256) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 127556637229104) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 7969930296323065118788) (lf 1335435)) (node (lf 8412526037914533249156) (lf 117657945423896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 1071941932593037320) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 891789701160206344) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957888523) (lf 100066833752118) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763625100) (lf 7527091324072197799966) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448841) (lf 1130493676355878932) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 9445795890026731372552) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 864774695634010128) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 90170355744804) (lf 53332287348761) (lf 53332287348761)) (node (lf 211114890608736) (lf 127553281785876) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 10330573028832560988180) (lf 12885426192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548443) (lf 8265006136212335362102) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1130522266074546232) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 135253084520516) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 1153051260267528300) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 11275567132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 137998104920076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 9445399573259522048008) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 95668450951214) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458745999) (lf 864785697729937452) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 16845553686) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 828739301008605196) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822122132367603810436) (lf 1008892084880637968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 1098968479434702884) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 140747555733526) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850651272) (lf 7526974227183351070744) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074925) (lf 116561118134336) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1098986071620747332) (lf 7315693637) (lf 7315693637)) (node (lf 3178809) (lf 130857453863016) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 1597456) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 100066027552796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 1098963530625744908) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960233) (lf 127552476479496) (lf 16040960233) (lf 16040960233))) (node (node (lf 95668115988614) (lf 954868679756505152) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308936883) (lf 12080971828) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109380) (lf 1130534358420930582) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577667257) (lf 91268994875406) (lf 16577667257) (lf 16577667257))) (node (node (lf 118207768879251) (lf 105564391079952) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405154423445291032) (lf 11677532206) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 696397) (lf 1130531060959739942) (lf 696397) (lf 696397)) (node (lf 3490065) (lf 8560262110191096102934) (lf 3490065) (lf 3490065))) (node (node (lf 157234323775502) (lf 918826693161484312) (lf 157234323775502) (lf 157234323775502)) (node (lf 4228309023) (lf 123159530176596) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 134153707413620) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 9445705834526858215462) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143287027277828) (lf 774708756708950046) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926672416805) (lf 92369580523550) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 1130511268139532302) (lf 130306155323589) (lf 130306155323589)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090457605734408) (lf 14362001475) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517816152213) (lf 139649252048968) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 16846028880) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153055660596461752) (lf 7969876223440722624526) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7896026205551489900690) (lf 95662343831568) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 105565196386356) (lf 12416622745) (lf 12416622745)) (node (lf 141302345441489) (lf 138003205521456) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490079) (lf 14496235568) (lf 3490079) (lf 3490079))) (node (node (lf 55528894341157) (lf 9371729699350954491928) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 1130493675550572552) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1130534362850115672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 1153035862406725680) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 8560172056890246201400) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 7527091320773662916632) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 1130504670667014152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1621353597059760200) (lf 1130534363923857512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 92368171745412) (lf 86866250981406) (lf 92368171745412) (lf 92368171745412)) (node (lf 90673421238059478307651596) (lf 774706002158518302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936861435992506508) (lf 972862741193359374) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577880275) (lf 972886380290703368) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 17047027838) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 15838961772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70927023792239) (lf 1044943974731415566) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 13745439023113) (lf 98960878764048) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084382990303170461848) (lf 1144013269854912564) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 140752589619408) (lf 130852286480432) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260709) (lf 13289062456) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3277173) (lf 972891882009591888) (lf 872488965)) (node (lf 10847144907794593103878) (lf 6715326497336932417564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 1130538755527983112) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 7231763262812585050120) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 783720904101576748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 10603790366) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223377) (lf 108862054236180) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 7969669056758351577100) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 10200743952) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287234073) (lf 1130511269615927332) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067201) (lf 936857584076980244) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715094462601) (lf 13690830864) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 112162400469046) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 108864805756996) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 15973531758) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 94562496643088) (lf 9445795934007196483672) (lf 11074183301)) (node (lf 101716168335497) (lf 7895981168451274506268) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661100425350) (lf 138001997987852) (lf 117661100425350) (lf 117661100425350)) (node (lf 8523735143) (lf 7674521149379438624776) (lf 8523735143) (lf 8523735143))) (node (node (lf 25840603766799) (lf 954858784151855150) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 819750800967778350) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 882790749182656534) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 8560172032700990390284) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 783713199668314128) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8264952088618760306734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 828753601303609382) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 9445561710542689075222) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 6641539518842936737816) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 954875276826345544) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 1153059506470518852) (lf 15906709733) (lf 15906709733)) (node (lf 3506491) (lf 135256305746036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (node (lf 7181017131) (lf 10469572636) (lf 7181017131) (lf 7181017131)) (node (lf 13758980235) (lf 698139315632504846) (lf 13758980235) (lf 13758980235)) (node (lf 17248936145) (lf 7969732104954111623176) (lf 17248936145) (lf 17248936145))) (node (node (lf 26939175854089) (lf 112155286896707) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 1008906383364194358) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 11141341222) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 114358739402766) (lf 16443580601) (lf 16443580601))) (node (node (lf 118207768879239) (lf 1376272) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719529) (lf 9371900848231422787630) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321375) (lf 1098969578946330662) (lf 15101321375) (lf 15101321375)) (node (lf 3375385) (lf 118758262374436) (lf 3375385) (lf 3375385))) (node (node (lf 999903581552459926) (lf 6420241640352802766872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 698134917183275016) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1044949473161969744) (lf 7986798631) (lf 7986798631)) (node (lf 3359063) (lf 1071957873766367280) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1107994372333289528) (lf 1335429)) (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664571351088) (lf 138001997955080) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638257833) (lf 1130537662727225452) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 8264925058224903012382) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747471) (lf 1130534357884059662) (lf 7449747471) (lf 7449747471)) (node (lf 2007157) (lf 1153030365385850888) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465171) (lf 702645106632753168) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460773) (lf 7527055302971760164908) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 16846323828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 8560262105793049591822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346057) (lf 864791188308672528) (lf 48929945346057) (lf 48929945346057)) (node (lf 516147) (lf 8265096207105371308084) (lf 516147) (lf 516147)) (node (lf 827427) (lf 882806692436803640) (lf 827427) (lf 827427)) (node (lf 3211559) (lf 130854232637496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 1153035867104739408) (lf 2483134469)) (node (lf 96218610196615) (lf 774711505353801756) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 10403020812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1639370194860736556) (lf 9445372551661757775880) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 112710479093899) (lf 810742495423397932) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957880799342247591950) (lf 117658348077086) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750363153) (lf 1130522263658627092) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975031351) (lf 114358605185036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516071190661) (lf 774704900767711248) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 11543314476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 1130522264732368932) (lf 14564384981) (lf 14564384981)) (node (lf 17248821441) (lf 101165136543766) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428007061) (lf 15033171984) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 9371909859828724056118) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 972885282054144068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 118761215164496) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 13086818320) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 7527055294175667142684) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 1130522263121756172) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 90169080578056) (lf 16040943791) (lf 16040943791))) (node (node (lf 81604190059559036492267526) (lf 1144009973803499566) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 11678318638) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530389) (lf 936833944711200790) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896665) (lf 8560262104693537964044) (lf 16577896665) (lf 16577896665))) (node (node (lf 47832447000599) (lf 918821190502694928) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 108862792491046) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 9076680872263355498518) (lf 3195149) (lf 3195149))) (node (node (lf 103364630364308) (lf 9371657641756916432920) (lf 103364630364308) (lf 103364630364308)) (node (lf 864795044384964764) (lf 15033172040) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906676933) (lf 138003206422616) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 1062958374717325348) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 783715955829489692) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 9371864809538799108124) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 16845488142) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248886993) (lf 828737101985349640) (lf 17248886993) (lf 17248886993))) (node (node (lf 44531361882121) (lf 139646433034307) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 954868685393788992) (lf 64325255864341) (lf 64325255864341)) (node (lf 1540295949653041174) (lf 12349300792) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 17248755897) (lf 130851414065166) (lf 17248755897) (lf 17248755897))) (node (node (lf 118209782145171) (lf 94562832187408) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 139649654702126) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 138001057775664) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 11140464678) (lf 3522841) (lf 3522841))) (node (node (lf 319523) (lf 94568200896536) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 698139315229851656) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 1130534362313244752) (lf 15638257831) (lf 15638257831)) (node (lf 3539287) (lf 1153029265336860720) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 972886384317235268) (lf 1335431)) (node (lf 6641602578041397330052) (lf 112160387203096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 1130522262853320712) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241449) (lf 76974940848136) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 95668787241006) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 8264952079822667284510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 183625824469006) (lf 10403086356) (lf 183625824469006) (lf 183625824469006)) (node (lf 13724904574675183108148) (lf 9002983960264349253640) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 783709901133381648) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 6715425585324827770924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 17181925504) (lf 48934106603593) (lf 48934106603593)) (node (lf 9408965512754617893054) (lf 13288767508) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48932092846101) (lf 105557948629008) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 9371954894725486215220) (lf 1564861) (lf 1564861)) (node (lf 942115) (lf 936849887965347896) (lf 942115) (lf 942115)) (node (lf 3326247) (lf 114362363281476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 1062977068696698984) (lf 4630814725)) (node (lf 100617059360903) (lf 92369446305820) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 747682759690207244) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900154029) (lf 8707529810309797806088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552966797) (lf 918841537910636588) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 783720904437121068) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 1130537656821645332) (lf 16309199059) (lf 16309199059)) (node (lf 16577880247) (lf 891802895568371724) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136348821) (lf 864776894657298448) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 9371864818334892130348) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384921) (lf 1130533259848810532) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 130851950936086) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850667668) (lf 6715317487938654404632) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 12885491776) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181)) (node (lf 3473719) (lf 127557845188696) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1543626759) (lf 117653516083216) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468516) (lf 8264952078723155656732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 1130533258238197772) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485231) (lf 13288669192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86871016292486) (lf 954863182198366262) (lf 86871016292486) (lf 86871016292486)) (node (lf 3691421747) (lf 98967321378868) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 1130531059885998102) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001657) (lf 6789077437138304417806) (lf 17249001657) (lf 17249001657))) (node (node (lf 84023517546404981246148614) (lf 95668786282512) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 8265006131814288850990) (lf 31339772813337) (lf 31339772813337)) (node (lf 794709) (lf 972868789379727398) (lf 794709) (lf 794709)) (node (lf 3375377) (lf 1044943975268286486) (lf 3375377) (lf 3375377))) (node (node (lf 1288063580368977934) (lf 819747501359153176) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 138004548599916) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 9445615762534310641702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 10469531676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 139648446742556) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 85221681004558) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753462198480) (lf 891813890416377864) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10035389073414974177288) (lf 14227767363) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 117659019165768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 1622171) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153056760913395896) (lf 7969822180245194080270) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 118209782145159) (lf 1144008871808172048) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 100067638165556) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179345) (lf 16845946928) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408159) (lf 12348489776) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 7527055291976643887128) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 10402988040) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 1044953871208480856) (lf 16577781959) (lf 16577781959)) (node (lf 3375457) (lf 129755660517424) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 9445669822222513602628) (lf 1597579)) (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1130534357481406472) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 7969624018563054534664) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 105564391891008) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 8264961087021922041886) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 747682760227078164) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 9445804897225986129928) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516071190675) (lf 83567715745808) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 137999715532836) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105599) (lf 135249863294996) (lf 2105599) (lf 2105599))) (node (node (lf 10330573028832560988168) (lf 112155286896656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056381) (lf 105565330604086) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1130531062167699512) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 13960265808) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 1153052359779156078) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 6420241642551826022428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 828747552983023628) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1067481769849749676) (lf 82472499068936) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707914) (lf 918829986595848227) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 855780147877691534) (lf 94569274867756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 738675561106538518) (lf 16309182611) (lf 16309182611)) (node (lf 16577781975) (lf 108861046784012) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309074) (lf 10469212176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 123156845821996) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272217) (lf 1130537657895387172) (lf 15101272217) (lf 15101272217)) (node (lf 3449251) (lf 7969732112650693017622) (lf 3449251) (lf 3449251))) (node (node (lf 1286299) (lf 85772107743256) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 117660629778496) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1130537660042870852) (lf 7315693605) (lf 7315693605)) (node (lf 3211577) (lf 135255500439656) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 139646432993296) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 9371765730346996776988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 1130537656284774412) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936173) (lf 130851011411976) (lf 17248936173) (lf 17248936173))) (node (node (lf 783713206178758790) (lf 12885450816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 864791195288076342) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 1098963531296833558) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17248985321) (lf 9529851918) (lf 17248985321) (lf 17248985321))) (node (node (lf 87421443301511) (lf 11274878992) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 7822338317239982850094) (lf 106115288719541) (lf 106115288719541)) (node (lf 696349) (lf 1062940781927301158) (lf 696349) (lf 696349)) (node (lf 3522833) (lf 9445705825730765193238) (lf 3522833) (lf 3522833))) (node (node (lf 1288063580368977934) (lf 954855490180513816) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341879) (lf 139652204838996) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 138005085470836) (lf 7986815079) (lf 7986815079)) (node (lf 3457353) (lf 108863999639600) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92919001325703) (lf 878296495940796446) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 1008898686111711262) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 108862054187022) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 891820487486242824) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 13691584588) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 14496784472) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 8560172033800502018062) (lf 2089211) (lf 2089211))) (node (node (lf 7896026202252887867526) (lf 918829986595848208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288604825) (lf 918833285130944564) (lf 106115288604825) (lf 106115288604825)) (node (lf 1153045214564909264) (lf 127553751547952) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522847) (lf 15838576688) (lf 3522847) (lf 3522847))) (node (node (lf 10773132750418740527108) (lf 6715425574329711493144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 70922862583857) (lf 747682759421771784) (lf 70922862583857) (lf 70922862583857)) (node (lf 1908841) (lf 1130537661385048152) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 1062968266563715120) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 936857586492899384) (lf 1106053)) (node (lf 95119098552453) (lf 8264961083723387158552) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664705601592) (lf 882790748243132424) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 197919140266056) (lf 1130538761970434152) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 756688309476966532) (lf 918821190502998046) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90673421238059478307602444) (lf 7527046288075924013086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697804) (lf 1044920335231418382) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880243) (lf 1044943974328762376) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 6641611587432091074604) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 16846258284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720445434923499582) (lf 7969930266636251168782) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 31337759301653) (lf 918833285130780688) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 7822338320538517733428) (lf 516157) (lf 516157)) (node (lf 843877) (lf 134150821412912) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 114361557975096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3162487) (lf 1044949476047650896) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 7526983236581629083676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 698136016963354636) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162339885) (lf 891790800671850504) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 81000834017446539126980612) (lf 783720897659125804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 7896125284738862252062) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 138001998053396) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260759) (lf 90169349013516) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86321931657349) (lf 1143997876691730448) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 105564659515436) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438565960) (lf 108862658273316) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304358772929) (lf 1044943975134068756) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 119307280507017) (lf 1144026463994478608) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 9371864823832450269238) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 138001998446660) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 16376184948) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 95660598910992) (lf 9445804941206451241048) (lf 13221666949)) (node (lf 128105521160359) (lf 94568469331996) (lf 128105521160359) (lf 128105521160359)) (node (lf 126457193447558) (lf 936833944040112140) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438291503) (lf 7969669054559328321544) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080514063) (lf 11677491246) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622125) (lf 864786797241565230) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433477) (lf 1130511268676403222) (lf 7852433477) (lf 7852433477)) (node (lf 9372058511608756486326) (lf 1062958373106712588) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 17044108140563) (lf 819741997224149008) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 98967723868206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 1130504672680280102) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 891820488425766934) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281468375052) (lf 711652308840333336) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685058221) (lf 13690830920) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 114362498113616) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 828752495148138532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 3154468875) (lf 7822338307344378200092) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 698140415144149006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248919785) (lf 9445471630853560107016) (lf 17248919785) (lf 17248919785))) (node (node (lf 44531361898505) (lf 112163272884296) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 12215189558) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 16845684774) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443449529) (lf 118756785979406) (lf 16443449529) (lf 16443449529))) (node (node (lf 118209782161559) (lf 139649252048912) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 117659421818926) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587351) (lf 1107976778201088038) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 129753378816036) (lf 3424537) (lf 3424537))) (node (node (lf 999903581552459918) (lf 7084324427007554584600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 1130531063778312272) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 1098979471933243440) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 8560226100085774745656) (lf 1597573)) (node (lf 99517413499013) (lf 9371810764144247308312) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 936833943771676680) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257833) (lf 1130537662861443182) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 13087522846) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 95668115193886) (lf 130303739076749) (lf 130303739076749)) (node (lf 22415261776) (lf 1098963530759962638) (lf 22415261776) (lf 22415261776)) (node (lf 64329148440629) (lf 7969930263337716285448) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46731190509587) (lf 711652306021711888) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 8264925065921484406828) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 16510050422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106302) (lf 9445705821332718682126) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48932092846103) (lf 918834384642424848) (lf 48932092846103) (lf 48932092846103)) (node (lf 516139) (lf 116560312827956) (lf 516139) (lf 516139)) (node (lf 876647) (lf 1130511270958104632) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 135252279214136) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1044953874094162008) (lf 4630618117)) (node (lf 127005338443943) (lf 783718704608559132) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 16845471756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639370194458083372) (lf 81372987424776) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 95118293049477) (lf 878307491996762156) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 123155906297886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 1044920335634071572) (lf 15101206733) (lf 15101206733)) (node (lf 13798700558169410289718) (lf 129751768203276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136316053) (lf 783712100156669968) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 1144008871808401452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764505) (lf 1044925283906158628) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248821441) (lf 13288783894) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428007049) (lf 17046683664) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 123157516910646) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1130522266879852612) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 127557308317776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 112155286855696) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 7895990175650529263644) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 1044920335097200652) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 9127198728) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911371) (lf 1144009971319988270) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369121227842879504) (lf 1144009974139043886) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134704470319301) (lf 972862741730230294) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896633) (lf 8707836057283482812428) (lf 16577896633) (lf 16577896633))) (node (node (lf 30238650327059) (lf 10603446288) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 138001998200870) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 9445615753738217619478) (lf 3244301) (lf 3244301))) (node (node (lf 103364630364300) (lf 774711505085366296) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564735) (lf 17046683720) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 127556637646952) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 1153030367264899108) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 738675560569667598) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153052362330144976) (lf 108860778348552) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 44533509398541) (lf 13690830915) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 1008911880922333248) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 16845832248) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 135249460641806) (lf 15638143161) (lf 15638143161))) (node (node (lf 100615985488007) (lf 918828887084204048) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 819754093060210740) (lf 12416639129) (lf 12416639129)) (node (lf 8657838169) (lf 107762541953072) (lf 8657838169) (lf 8657838169)) (node (lf 3375389) (lf 118758396592166) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 9371720692151699734552) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 1130484879457419272) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 1130537660848177232) (lf 16577847527) (lf 16577847527)) (node (lf 3211609) (lf 114362497499184) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1044943978355294276) (lf 1597575)) (node (lf 8412526040113757855906) (lf 9371864807339775852568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 1130531058946473992) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908905) (lf 6789032397843495747592) (lf 1908905) (lf 1908905))) (node (node (lf 7453250302387237781643) (lf 95668786454574) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 98966650126366) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 22415261710) (lf 16845537300) (lf 22415261710) (lf 22415261710)) (node (lf 1675403389523623988) (lf 9076770936559321677832) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 46732801187861) (lf 810731499300257808) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 810742495758942252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 747687708499165220) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105473) (lf 114359142055956) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846089) (lf 918839882200645648) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 139650057355316) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1130517868027969592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 118760409858116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 1108013064970485864) (lf 9463472261)) (node (lf 127005875364007) (lf 918826693429919772) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839618) (lf 1130494775330652172) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676941) (lf 9002677715489687502856) (lf 15906676941) (lf 15906676941))) (node (node (lf 774704907278172292) (lf 11543273516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131404458746023) (lf 810742502201393196) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 1130538756333289492) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7674584201973245181964) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283269) (lf 85766739034128) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1071946881670430756) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 134150485868566) (lf 3219847) (lf 3219847))) (node (node (lf 7969822186296669536392) (lf 7084252369413516525592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 112163071557696) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 1071964473856475204) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 135254426697816) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 286736) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 98966515908636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 1071941932861472780) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 114358336749576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95667109314694) (lf 12214362166) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282405043) (lf 954862088324022324) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 1130533258909286422) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577798361) (lf 9445408583757311688718) (lf 16577798361) (lf 16577798361))) (node (node (lf 87421443301523) (lf 98967321214992) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558553) (lf 105564793733166) (lf 35737953558553) (lf 35737953558553)) (node (lf 794701) (lf 1130522264866586662) (lf 794701) (lf 794701)) (node (lf 3440913) (lf 8560226081394077073430) (lf 3440913) (lf 3440913))) (node (node (lf 157232243326990) (lf 864783497632940056) (lf 157232243326990) (lf 157232243326990)) (node (lf 8523358271) (lf 139651667968076) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 130855172530286) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195205) (lf 1153030367399116838) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143286557491204) (lf 13087506460) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 783718704742776862) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 828747553117241358) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753462165712) (lf 7674674271766769500168) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10035389090457605750796) (lf 14228676692) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 123156577386568) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 2056390) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019664322756792) (lf 891820487888896014) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6715326495144419672198) (lf 819750793317302288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973658265) (lf 864790089333997620) (lf 101716973658265) (lf 101716973658265)) (node (lf 141302345490649) (lf 114359611818032) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440927) (lf 1622064) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 8264925054926368129048) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 16845438984) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 1130533263338471512) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 135253218738224) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597587) (lf 3178869) (lf 9445705851019532632132) (lf 1597587)) (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1098963530357309448) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 8559919828922833928200) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 1376419) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 828747553519894548) (lf 5436448785) (lf 5436448785)) (node (lf 16443547829) (lf 9445831918823750402056) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108257235091) (lf 918817891967762448) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 9371756731943835041836) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 828752501791981604) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067233) (lf 140747421515796) (lf 17249067233) (lf 17249067233))) (node (node (lf 84122774184073) (lf 117653516124176) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 12214403126) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1130534360702631992) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 14497136728) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 9445705857616602398800) (lf 10000375941)) (node (lf 101716168335525) (lf 6641602571436743295004) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 882790748511567884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 6789077433839769534472) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 918829992434565166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 918828893258481708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 747682760361295894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 972854491231944716) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 1144000075715018768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 9371954890327439704108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905638552) (lf 1107975678689460260) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3482023) (lf 108861717872662) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 756691609017630744) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 123158187999296) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 1107993270875504708) (lf 7852564549) (lf 7852564549)) (node (lf 3277113) (lf 140753058660456) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 711652308504789016) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1107970729880502284) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960209) (lf 134149546344456) (lf 16040960209) (lf 16040960209))) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 100066833006646) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109332) (lf 1130538756467507222) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248985305) (lf 101164599672846) (lf 17248985305) (lf 17248985305))) (node (node (lf 100615985504407) (lf 112161460944912) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974313) (lf 112161863598126) (lf 101717107974313) (lf 101717107974313)) (node (lf 630813) (lf 1130533259983028262) (lf 630813) (lf 630813)) (node (lf 3195157) (lf 11006246948) (lf 3195157) (lf 3195157))) (node (node (lf 122606218043535) (lf 1008898685709058072) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 123159664394326) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 138005219688566) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 936849882931986480) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92919001325701) (lf 783713201077731358) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 11275583518) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 138001998004238) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 7969876220142187741192) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 1144031961552699459) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 14228455508) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068487) (lf 16846094424) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 9445615749340171108366) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551489900678) (lf 1008901980485435408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526441) (lf 954862082686779444) (lf 12953526441) (lf 12953526441)) (node (lf 123709958062288) (lf 138004279394352) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178789) (lf 15972810800) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927599370608674) (lf 7896017195049270280216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738222010417) (lf 1130494775062216712) (lf 35738222010417) (lf 35738222010417)) (node (lf 1621353597059760200) (lf 1130538760896692312) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539297) (lf 1153040260453302320) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p31677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10748da513584e20eca3ebd1350fad46d6023843ca1f717b487d513b83da062c190913b00f146ce14f8224a3630a7406e51af85ca0d6a8d6c3f70ad60792409c8130f2920a619082ed222e20a28d5c4d5027546a62a18482a34f16c430251a585420892893c41b0b7e130c217450d883e449a285c50b0a8214328d1c06d217946862598508a33f19fc2e885aca33b131421751298ba2134c8944801883a20028cdc3291051204e3e388130c013ade01480251d6d1d263f987488893069c02e8086869b17d4030844886970d2c1cf834ca32b00dc8b2511b83d6446a414c1ed23291d4e4148752a333002c0038176a32f001c0bc51958bbe01641134443883e110a3b1c1ed01fa061c190822702aa1e4440d8762a327019c223431b841604dc18bc31b072e0c5a8c8c707231f416c0ec47eb80da1faa8c6c1610ad214228c5c12b09bd462627a8442a30f2dec8c2c3b5076e2c728c1cb030e322c120bfc17f1e26064c7c4417f8322065c78c417b82fe004c0bd50f38d7643ca8c0c1ef008208528bfc0ff027145f600c80ad20e11e6e40e879aa2f7098415751798baa08728bbc4d10aa5079e1cd83950aca079a11ec3ef07e608f28bac3ed068945ce07f8178a2e31ca42c25067a0ce0aba8b7c7c7102508060f5802d04fe08028b6c0ff027d45ae1bf91698e56022a8b3c08f01a5459604780baa2c7421c1d9868705c541fe0df907f0aa545860f885f70479457e3968584a2bb0f9c858515b86fe022a8acc3a10829455e19788390f6720b43d941cf837a073a8aac37f081d454e2b2857ea2a3023c05c514f838606f405c514d896a1a2a410c8311041452e04780d4a29307cc1358020a28f0c8c113514587ce103a8a1c0150b5945063c288259036209289fc047027544f60f885f30b5944ee11391398fa61d12278c10709e212fa89bc0750f031e0489ac8310e8d44ce40687a990521ea2898c603044a44be3e988088f4b20bc3d2512d8026006406a512b88ba303265acda105d232d2894c41d224f00f421e51258b5a1bfc3428552880b0f4c202442d883610b2891c1eb0401448602e8082a23f248c48c8153121d1a0637f8680a23b106c2da844f08591a063408552a2370ba42db8031040544662da84530c09445e1ad878b105e1eea88ad11501de038477251159d4203a4756511381fe04ea060c56b07ee1c4a05ec0bd00120302835c3ef20d51b1637e85670d8a1c42888c3db02920762887c3df0196076a886c7fb0ffa1f420f2c1bf03c9442e2b186fd0e4e0fac389441989da050e39e8776827b04f40058142882f07bc01d85d3060e092c10d408b88320e5420b40898116001c0445109808e10e2883c7470e6f001439b8734a20b187c2335103812211d405d444b80d6112a880c6fd0d621c442a0868a8ecf20b43b3444b883e140c2fa844aa1ff0fd438a50fd8b8e10da87dc1f10672091c11d50f781d643dc7bb50f98b6e0802868c41f21a143de0758053009a42f47b650f586de1be2879c3f10e1d43c627a8448899f133c2a950ef8bb6181a876c2df076543ae35086f6a1d3011c09f50e7a1ae1ef238ac6fd0e291efe40d87be888b107c22250e5883a07bc0248020a1c712cc2a950cda19a14a2870d0db0c09437e13482908ebf20c43af50dd991a322c2a950dba1ae202a86cc5d5009210ea3ecc7f30fb11fbe3f790d790621e0286ac35313a5111627b8444a1a717ac86450d189ee1122867c10107651e26022830f027d1cee39d8788812f070c04b50cd901e1fc640d87f0a197107c22250c9883e111a863c5f1218b17e415f50bd883e42f2859d09318e90bf617e85d30d061a8a3b9d0b30ee5430e31f82c2a183124441dc73f0ef11f8641d87e0a17f1bf411e85f30bee1c5285ec5f9088d42ee2fb823aa17307c411e50b781fe05da85ac3cb03991f7e3ef90b3906e1fd2091c13302460082858c269058542be20f844aa15b107c2fc844aa15707c42fc823ca1530f1420a50a7896613823a7c8290e9d42760de909ca14b20dc3ef48179052205a851c63b1679428641887d68fd717e411d47e5906e1f9239fc73f0fc11e6641987988fcf1ff43f5473d8e7a1f9a84fc7eb0ffa1eda84ec3c5039d426e3ec87f30f0d42661e190848e1f1bf438750978c0a42563eb88311015424e0df81c301a9424613482bea11f04dc21a84e2a11b0df4207508b87120cba844c0b1039d421e0f981f5076542161348296a107016c042800901a941b61e8906c8ee31cfc3ac80f68eb720cc3b847418fa203dc3a0875aa10308141e38290a0ff041c0f247ad90661eb283ec4210846154a83dc41f0be201ac223507985ae41d283bc3b914c941d613483c7076541ce1e481290815252e065894aa0e3073c0e583c9027d41be1578391065d41b616a832ea0d706fc0af81e49003174421e47d3905e1e2a06dc0c51db9036606c801101b51d0e3a187d28f471d0c3d147338e6620042cb5067a0ce1c2241dc81d107541a6157906790761e7e40e879e8f3b20dc3ce506581fe0082831c1bf03cd418625984dea0bf1f2482ec8370ee5416e41e877b8ffa1dea41ac837106941661cb8346a0af0f1c14950558812414e41a88370f9141460de80b5081b0f2c0e741cd837a04ac0e6440b837a07321c3c40d070e102a827c3d503b141361ab83d10815412e31183ad0aa5) (ReplayFast.packedGroup 6 0x9402791f6a56708fc3f552b189ee42b2957c049087945be8b7807489df13cc2778552a55b135488452ab8b8e20b290fc047243d20b6021882ca553156c21651a58bc64692953c24d0b924a96182821aa54701b486948058bc6201294cc2eb25314a8603590d2a53f11a494ec5c308594a6e2f59192a527178c01280df25254a662e08202a52f118c31150e7a1ce0d6a94ac5e300a6039c949c2a7252301d489c8224a51f17e411c528d834e448284bd09708594a2e016827922454a260188202a50f01641908226a50b13dc90e52838ba6086a940d0db0c0d49fe16b83ed069144ce16791330c0d49f62cc90c8a4f70f1c842527982b6042293bd2050ce549d62e48218a4e713142175271a1c21fca937c23b0472086c83c8218a4db175410d4147828e0012935c3a1052d49a62ea8218a4cf01740d28080a4cb446c931d0d724c3202c3004ae386a20d2c1908ae2a4bf0f24205525d806a16dc301880b2142435c216912308d209d48ca525b8b6e1812897c5df225d496631d8672a4af0ae42f990b8a22f0ae488b525587de0d22926c5b5249943a607f90e8a4a709c42d6525187d21052927c6a109b5493684b9208a38f01648e3524b87ce104a897d12f23e9182630491f4a4934284923c80b0c0d49161fb92438ad6418a920c8110c0d18263e98608a23342844059118a47f04940845209805e482291ec5bf085d48ee2da904aa47309240435237807a48d62e3843aa467150c2c152318fa60882917c3c5081548b61f481e0a4570b6408452298492017c042522785ba0422912c36f0695182640486078c12161c30352238aca078a910d21d1ec1487e26c8800a43b0184865521b80c242fa90cc56b03d1485e2328096a42b349c6948552a25f44bc9075213a41e16d4019880b214210ba8fac05723e948462ef8224a41f16d4301520d8be242ba905c8090c014826236911ca4071bec33f86f8a3f7173421d51c98c2a1b5c371868b0b59467e2b29062a33b1cb404551318a82137a88bc5f3047143e62d88600a17f17ac8574681a0fa1a02838c05b219141b60de9070a097177c89848378bbe181a11ec1bf047920ce0299116906307c485f482f8e02412a416c41d23f520760349202900f013c8fa480580a646ca3fec05923911fee20e919e8fe707ac87c41ff83d607fa0fec1eb03f9080e0f582028853106c214442b883610aa218c41b08611f761a9906c845307b4114422183da0882112c1ed0449088e0f682228fab114c8ce47b98faa1ee23bec7d50ef91db63ea876c8ebb1f543ae47c78ffa1fea3b5c7fd0ed51d2e3e3874a8e731fcc39c47c5903a1f723acc81d0eb11ebe41687ae8e6320cc39847b1906e1ec23a6c8310e99001641780048b2f201c2cb47c3900a165a1c9c7c507251cc63e18392800b1cc400247398e7200128c9c41f232545e60f79178a29b1bfc8a642018b7a0802278c42309e144162109104a2131074884444580d6111287ec41d21f9434603590d0881b06f4206410983820422345c6ff0d1509ce0f982728e1b1bf438647118dfa1c42389c6fd0e2508e60f8823888cf108423341cb837a072a0e8c1bd03a108760f7821c843707bc10d421783de085a10cc1ef043110e620e8438887f107421f46238e02188a171c1f505c512fe21184be842b07bc10a41e3837e078a0f4c1bf03d107860df81e08877107421d4437883a10da85dc069217543ee03490fa8d8b0fc436240c18dfa0302855c06d2155436620e90d8a3f711f421d4827874e0e841a3473582ae0082357c45323f50a6e33f86c6852b0a541cc829a8b2b202c4048831105e1cd441380050b2a1aba8cec0332339481e03092058be243221a6c41f09ea0d328ddc5cd237541e61f69078a40703fc90147958f8e1e52901c34302f948062328486866b0cd41d9513183da0a848984449807a11228ffc17d0032035a2ffc5b30bfd47f62b390fea3f700cc88c9095233946e68978604a17707c41a190ba847b07c411e81e0905707c48dc481b8cfa1abc415881b101e18028c4c5f5231104661728118a33b106c2da919c8d031a042a98107097d47e603690ac885f106c217422783da089a8e3c1ed0bbe471a8fbc0df00e91fae0f887eaa34b07b48d247eb86721faa8fac5df236547ce0488552a3e3019c85751ef8b6a176c30151ed81d601d28dcc5f7237145be3a5916f0c0547ae8b7874aa3d31f5c03b51db8352476a8f3d13900e546fe03591be899b13342a9476380b21d8a8f2c5eb088f107c0308446902b20c440a51178646445c03d4751905e1d428f1c27d0b7611c48e251e18f160b3a8efc01901b91e960f687a4a3bb06ac8edc039010d46d62e391b4a3b31c8c8ebc5630b0546d626a91b48f8320dc3e08392a3ab18542d651d387d61c9420a51b383da46ca8e8c1ab0072020a8e7c1f10fd54736360834aa397067c043443d883a10f23d2c22505a21e2e3d2878a8ec320bc3b051c98b1a161c8e3c321044d46ee20e91ba85f30c0c17c83b280f707b403d51c58c3218aa8e1c3090279470607e8154a37f17ac86845a78b4e16a401051bd883e17148ddc043090210ea23cc4790aa543c620f85e921e10d0635885ac867f0cfc1a083b2900720c44018596847707c411d514783da014c03dc5e5228d01e603c800100f546e619d823aa36f106c015842ea36b)) (q (ReplayFast.packedGroup 6 0x6fc15085e300a608943c6879321421d2495f8c4b01ba309c96a8c43030a1114615487b9a0a0e6c1d682970aa2070c0e0887b21ca12240f7802127864f1a43dc87b07360eb414b81c10746070c45a88c918a621f415f81f11172008243ecc530382070c454887d1c120a846ae81f12792008243ec8a9038606fc06e81c103864f3c0f88021083a21f2699c2a301ba309a629cd332782314a464c8b510f60e6c1d682970aa207041d181c30912107401081f1057e36049e788a91a6623246294d3384f209f469953cfa79e0a8c14f8d60a79f15442a3854d18e60a8486e4d81838606fc06e48b590f60e6c1d682970aa207041d181c3037e360461c8d851a3622d413f8489083a00840f882bf1a8622a415380dd18e921ee1cd83ad052e15440e081c310f6360461c93c7116a122420e80210b5243246b948b59a3609fc0e081c3116a11c46b7841d0042168421d53c78382070c0f78021083e35ca6e9cd49053e31e2464cc35184e30c414f827b1151167e0e081c30b3d21ee6e9839b075a0a5c9e381c1038621ec13d827d186207bc010827d212630d41d683a3057a309c14f88c8a79744e403a459f843207bc2cf802090f70e6c1d68297278e374c9e585510912424c43d53cd87aa101a45ac1c1038622cc45a802090f70eb40e083a3038606fc15e88a910fa008443d93cd116521f60df88b510fa4f360658c7908e2309a9e5c39b075a0a5c0e181c1083a00842d08dd3278e15441d1843b090e4f3c9e58c3521264ec49e68c26a79f070c0e090e519c14f3614f88a8a797070c0e0841d0042168421d8469037e21ec1d185bd04021e0c86b88171016198c84993b11152032c3158c870b1e18026e9c1c103864f2401085a92192374a9e3c1c1038607c4010841f278e374a9e4c41f1ba54f1e2a8841d09124f0a9e2d2630fe54f0e20f841d188609f445a84711b4922a60e081c31152229401053c184f630c210bc1c30382439461f8023007601145f28c2908ae484c30184c91022316c3a485d3277e064461e823f042d4efe0e181bf25aa0354613526f8bf201b49374217860e085a9dec22b06d6096a9ddc65121914ee631886370b594ede2b486c102e614229dac3d10656101c9d9c7b30f99187e380861f0aa54ec60f981f1057905c60b5817100414ebe1879392a75b09bc161506784c2032483353ab8ad205840f153a989221fa639f87e8a74f15a40b081e4a0cf0b241f0864920cd4e961f7816f03c14e8e06384a503b61dce3b98572a74315cc07b875d0ffd4e7e05881d0850f15242a1850885070a1c1c58282a70b14bc9c2539d88a239d29cdc22b05814e66118834a8c3b187423353978ac214c42bf53958a6e16129c5c3b7058e4e2a9c9c5d304394e4630b86f8a71f0fd4162c6b90ace1c42160c2c507420b029c6c12b03954dc61e49370a7170984142538984560d2a9c3c7232707194c9c1538582561372413c827057d4e0e1fa8712a703032c9bfc649055d4df63948580a0d31924834870aa6f7046c25d810886fb0df48b4537987ce0f141c0872d08254dde1c0935c83bb0f8c35681dc86e70f041b98412a6eb0f8c38453738ac616029b8c12903a14dbe2e78218a5d70abc9758492a6db040c34284bea6d70ce403490b683bb054c385905b03b9475e39391d6a187030c8615369a6c20aba9b3c37508254d962e78216a6c71aec38853618ef61e828ecc4af23b14d7e11582bea6bb0f14209534f89324d3a9adc5630e3e16029acc5d30ded4d5e38e865321e54d5630b825ca6a714f42c053518a7a16129a7c5610b054d3611a9174a69718e431985aca6930f5c38352ff8e564bfa3f3c7e709d94d1e16b8314a68b1cfc24953438a86121a9a0c5cd08794cfe1188344a67b04bc26f533b881a102c01f80ab0236008299cc7b30eed4cde2e8843aa66b194c1fa82bf00ca0b0a999c4b702114cc61c0840ea65f173c10d532d840a0c4a995c3c325f54ca62598506a64f1cac98e532587024672991c5610a661602990c12f06294c7e03e825ca63b0e04045531b9076124a98cc3e506d2103a98bc56520d54c561f2836908254c4e1f187072623416c0ed530f8bea110a986c6490e114c2e0a990c103b94c2638487e109254c1e1d38292a60b0fac3938414a6071cb497f5301826a102a97fc37501154bf62b085310b014bee1f38414a5f30f9c16152f78d5a1c1a97ac72d25e14bce16a87c0a5db158497652f18a6e1602977c5390b014bb62958580a5d71e8c3f147e78fce20f2974c5f5088d4b9e2338552a5cb137c26d92e3808e47ea970c36901154b7e0a286a506914b7611582bca5b701ac865436787ca0d9c20952d98eb21de296bc5c32515243e48a80cb121d439e94c82eb21cd4b5602780e500e54b4e01a92992136449a832c06320c94b4607f90e48203040417152cf80ca495a3c4c4d70f11477e03191df03014b3601480eb226e4ae287bc07721ee01e2965c5df24b54b260339204a3d347a4893523d899248f2963c5d51059445e0329116a58b177c30252c3878a103a960c0cd029e1cda95fc02708aa49ca957c5d5255d1e062e082ef00e61e0410152a7808a4a9a95ec56920c549be2ea804924dd4aee0218438a57316dc94552b78baa012421f52b5a48201d28b7c5b722dd09ce3108272a4831d2492050e18b6e176c870928aa3ef) (ReplayFast.packedGroup 6 0x370c20f9189088a36fc66287051aba03f446788cb220d2df61d683a3038606fc06e90c52325298e3a3807291cf322c6588cd9100e03f40c28d6102aa0c7485c46af809e014464290d118cd0c3e85e8256842f4f24662404b99d22fd40258201061e1abc10b88e70bfa15442a3854d242a4b348708053009e01446eb8d4d18fa332488b925706720972473c5510382070c872848511ce36924cad09318f1239e6e381ef004a07040de81c3241211b43ed88e715e6298c3a58021041643dc0228b7d0222329210bcbf5040233a4025830f0d5e00942a881c1037a15340e1841f042e37844ca8d2b03de43940108dad090a0114904846d09ba32ac3ed8a63178a044c3a590f6932b4b348708053009e37e46aa88ad1909085e1008ce900962fd418786af06762654670830f040233a45fa804b0d5e300c19d8995083e07040e181ef21ca008402282171b6e328c877802510162044850874921ee35740c193c9183d085e20f8025042e202c40890a10e9230ac90490f71aba060c9e48ccc842f47bc90785d90bba085c7084c03867649046014c2b8382070c0f790e50042011465492091945307e0e081c3197a333487292091989300e01290f723ee01d40c1805300a24f2465f88ad18cd2656012827925724b343c18787009e01443d48749059e43dc14e81832792360463346af8676312c62186af186200a492093bf00ea060c02887ea8d5f310c20f81c1038607bc2e790e5004230fc011804518521abc9df8d5d03061fae9e48c2a8d5f1d1c3a490a1102248f48f7920f18b6315c2ee85df0c36317c61a867f22790cee07880eb188d0c3e67a8bf5009633f4100865f212633a41d6839b07460ea4161830912ba25ec9e785f9217242b486884f5069208fc1b28291132a0b1c4b6430981ca03ac613421789ea42ba025cce90382070c025821717ca301c872830917f1085e6748217187e181c07580251016204486b8749257243dc03a8d23032e06340298d8d198a36949598d48842f33a40e081bd0386439410b8c310b6e00a4303880b1022435c3a48203277e0b940c1818d032630ac614804722fd085e18480eb038607048729241004a07040df90f700ea060c0cb818d00a6347c65e82171a2d0c2694092b8828301e487b80f1188d012e674924102820c3c924802b0b6a10943ea842f224e1304676830901d643dc03a81830096014c0de8d6523863272025c30921ee06340c181c1038607c419d823f0d5e329402593d48d5f06f40df86ae861306f46148c5b061204f40c181a100ee0144615433b837a06fc87b8183031a0cec357d36b027a0c2466e433b994a1fac6494141861e2f9460181410bb2176c2ee85df1836308c5fe833b105642e4967823f053a2fa45fc80e104f244ca0a0c02f0b6a07040de86050d5e202c5f690a121ae10bc89392d70982307c5fc8309008a0502187c5b5038206f492386050d5e202c40890a121ae1d249e98be517da00bc96b842f224e2fe42608c1f008a0c3c0a05247a48e177c0e081c32142435c3ea860710221d249e98be518162ff45f692d703e22fe402293d5883e00829e9c02b032e43dc9df53d18c3644f29e4c1c1037e13dc0bc53c78bba18129e1c20f05214f062e692bf88f610ea8f1c19700ed169e0e081c30b4d47563348200a3830ba4878c32315a108061008ce89c1303bc236896e840308046824d5d80a206140394d33a40a369261ec08d01c2029a100c201240a33d258fc96f01de33e2521d24123ed22d66e3845b1b951f5e3eb8074915b070c0df82b901b921ee86b87a684030eb41d182011033424c16146c38672466233dc5f9232517860e081bf030606440c28d1f197a085e19c81768403085c67085e1042e342462982010f061ea443e81c3037e037463545e190320e6c1d6829710f6085c6848c530a8e15442a6882f004630c45f285bd22461dfc3e988b50bc230d4323c0532349178630c8c310b7a008c89190d710161e1c3a4877f0ec207ac006800f1486313c2f68247217230f43238c3f08361784399867b23a917862f08c5f188643c494d8c4b184e065c96a4647987a30c40f5800d001e0e6c1d480470b8e30a418885ad05d219ec4568b070e6617843238c5f0d862c7a521c5db0c06115c22f8c3f1886312c02392b1215a42ac6148c2b09ca0c740288185238122d61cd83ad052e070c0df8d3315692066616855110f600f4244839b075a0a5c10b8d0918a6070c0df881904021e0c40b87a923c621f40698c7890fb0a8c07082ce903300f40e181bf1a4611c458682a301a631ba218c0dd21b9085e684855103860704872848910f6011401d802307360eb414b8431103230fc5f28c290b7621f461a82390bb217b410b8c4e9033070c0df827d103211c458688b501ba4f3a45acb0d0a8e0e8c11c85f70e2a192459a481984fa20646a482390bf2369240cc2a1156910c6022803b038607048728023041622d413e8431180e328c07588191a92232615085e300a60b3c3c582249033070c0e090e5047e090c6c68db10322176c40c91a723d643da40cc3a30752117c6d28dad215642b42fc90d109ea0d22218c27d037a11c42dd91e3161a290c58c881905421f642168431022e32745f6824308ae32ba45ac0450076070c0e090e5004630fc5f28c290b7621f461a8243189e176c10b487d8386))) (q (q (ReplayFast.packedGroup 6 0x121423688508e6f1e9c674859f005a000c0f8858d185a0eb41cd803b05221cdc90487db0e764ae469347a7805a0cec2f993bb04711cde01d810f1579167e100802d0aa2000c0f8858d090a0cec32d8ce9185a0eb40e0839b038636c42368dcf083e008401d82911a5e09e458f433b99d2000c016859f048242f406e855119d2000c01681f10b1a121419d859f07360eb412082910f4e42f439b47a7988e36a46f58de51ec64b5c2ed85b524c5167e67c8003005a07c40e081c3015233a4001802d0676167c0f8858d075a0e6c14890bd0aa2121439bcc431b4a11b4595844f1b9d167e13a859f0e6e10c22cfc03b0b3d1cde0f8858d021e1cdc2278c4f04f234ba39bc1f10b1a043c0e081c301ba107c010802300721cdc13c8d2f1a6e176c9264737837a30c46278c571852170c2ed921323de202c86b8203022e28d2218cc4704f23d8a087c10f187d0cee1d683a3005a17b4001824904720b0c8388cf48283344c2008cec805b00b40a0802d259233d206ec5510a8e15346218279242900b606e8cf9000633a4100843106764f3c32d8737005a09e43a692b90f061e1c3a787d90f4e48246e947a78b9a00f421d8469187a31f401e842a8e9b321c14f8d588e6f345c14f8c6e867733a421883a3075a0af41cd80dd05220cec2d488a504f2169e8648d26867733e4674843101de0e8c1d682bd000607040e180a5067600822c6c1c10386107401e802088630e8c1d682bd19f2000c6748c43186a309c074829f067610ae2d390c88677154401e848512fa126c4bd42d1933a24dc051896c83fb24ac4af80a312a505061d683a31179043e13c8d2281bb070c0e081ef000602a601d80a78042029620f8cf480ab197416782d11be609d413c84011ec6365401d824b0b3d000e4608b430006371a025c2eb156d000e02a8b43000636942368c4280070154053810f093633a4460833b00962d0c6e782010aa20eb40e08547074615340e181bf083a439432d8c43242a375c13c80a9091a1e9c3d58c7d0e9a435c3a480dd03fa01d40a082bf000607c405280210222011c652410f8382070c18490e51145015602a80a79686302a02ac20119d2012c4608b431b9e15440e085470a9a070c19d805508a222d46218da5236a4394652921504f2029c054865b1bad02a60e181bf10fa0b3c8d88c7c814f00943d387ab0e9a435c3a480a7015207f4001811100e501565a18c4300aa043c1cd83ad03ee0a4467488c1067625b2087cb430aa2151c2a6921500aa009467488c1067608040258b431b9e15440e081c321ca121457982431a9a014c03a87470e8a1d343e98c3d234a090c32d8551075a151c1d1854d038606fc15f843080ab10ac3a287d30e8e33a413c8025118208040258b431b9e1cdc02a409ba126437202ad0a104f209d42a881c1037a070c69390e5090a369432d841b085a375c2c685bf234a376c6a680550486329451b809b021d1cde67488c10676012c5a18dcf0aa207040e180531a9a349c8728243090a257a215cce904f209d4460833b00962d0c6e7842b00a601446a68d271992090c2cf90fb008a3644652819100f110ae674802511820cec03a410fa1421cdc087842a9687012c8698d00960f36340cb8dac94c732ac0cb8c9e945f014c8f391a4919737ac2288db69183012c8ea8d00835b07040de8045060a06b409c48bd857e3602451c025005630fa422c36306291fae6d284551b950c2601480251861015602293ae8097080402a865f0095051e9028c0b08ae34ca025c20100aa186c0258ce9075a07041cd81c30f0217348728291028e2f945fc8279005a4ae43c18c0b0e9e4b245f48c3d08d218f20a3c39b075a070c0e0804b0f024394148805519d206fc22f845d067637846238eb71ec6371c0f5827925724b24906877f0f0e320427b8749108a250c046804f199a051c96a4055809607040e18055061243943c0c78108ae11746d44781981e113c603430980aa012c67481c3037e0c245f28c1b17f2303c13c92b901de1e0c3d4887d059e46c45f443098382070c22f845708ba0cec6d48de1188e3adc6f58f631b8e107413c92b90f061e1c3d48749059e0a846a881f12562008466680471aba32a202ac04b19d208041d6839b00aa0a44465845f08ae228c6258c31187e310c01485cd08f64b8c21b8b7d1852134c1848c2718b6013c3c08183030a1faa451c5951a122df446088a31a5622f464248c19a4622f463c48a396fa0e6c1d485cd278211ec023843709a60c644518c9918ca22f613c92b910f621f2451c3ad07462df416180eb004a17f40de88a304f231bc046804f05460c3c0518b43117a0444531430f861e28ba45ec0a3021a22f44608736914703ac0128bc50e9a435c95c8c6f011a013c15180a51146229c583810d0e6d2f1607580250e8e1e9c6ae887d059e319c95893ce8b2b15442a3854d242a16546eb48cb80aa33a45f28c1b17f216562ed85b724c64ae202ac04b0382070c87288cb17ca306c60385db08a6302c6098b7d17d2070c0e081ef083e00840228bed011a4394603802f0b6a106c8c48445219643246118bf109ca17e402a80fd17fa18041948594919f028c4b448cb8386070487281ef19d208041d685470746117c22b8dad187e36dc6d2802501d6107c010804519462df41618c79011a013c151866b0e26) (ReplayFast.packedGroup 6 0x35242ff8c9d0c3617c491e920f1aca17742e58d670cfe16b2402cd231a2e16d496247a78c1233d420f80051a0a07040e1859310de11a424088c30f4e24dc03a87470e8a42843e988cd223a348c6a481ef100e00840338804926f07040e1804d00a600840f78d168f4f0014304886f118633d420f8593126e1e9a461cd05037a070c07880b71186426c46649379a0a120423487470e924284408911d25963522437d14f00091e9e03a805319c9182667a841f000a01bc68281bd0386008c0158029004e21bc2c980f1125a120405f8275051e345c3049133100a0a743d3492d9a46328c2e788a5051e0874182825a8b2b11a42ca88ba919b11a423f84811aee44746b748c39a0a09d414787f31a3521be0de81c310dd23060039092917b0a3c7b148bb88fe12046d44805837a070c63c880518dd21be011802b005235bc68d88058902037614780be800b03740028003075a0e8c03282bf10dd00166828003000a0134016865f100921be0df80d8900b373c6218dc7004a117495a40dd800a03746e78c7d18863414521845d1b8e115c4578da48b2b16d421640dd800a000c026802d1a0a0c242ca80750e8e435c6e78d7301ba1fcc69345959ae6373c621845d1b8e197c2ca433b8cbe3412002c00300de01b4002825706751d366be84571add06b61538c74800b000c033806d00d60134016806f1a0a0cec12d80050cbe22bc0d68d851ade350c63a8d7d1872115c94941ad835a1d346458c8718e648ec63c474d91761d143a487d3102217fc40388051c0517fe6ac8d6123de35220d6cd05115e228c2ff874d08ae1d3c6a48cc5035a201c65187930e9235723a6c5ff1146313c6698d590e9a36c40468455117917fe643845718f10016037800300da0cec12d83a300ce0eb415e806b009a001c01685ff10de0014643845d190100160378d05118211743c0845f199a311c6a893411bc20094046829f09aa001465487451ab923066278cd31ab21d346f28025011a116c45ec0051bea1d140d68d5d195d21be033806b00da013445e8c4f19a6321c6ac874d10dd22f60368067117a4f3c4bd48bf804a28ba436cc81199a311c6a888bb004a023414f886c917b0054682861b0b9e005c2f885ad00ce01ac036804d117a31cc6338c270bbe009403a87450e921f4c408919b0c0632442d9867f191d22f603688bb0e8a1f4c8fa8ce4917747dc61645ff8006019c036806b002a34146a18c751afa30e46608d770bbe009422e929523ee36143a387450e92186c2f890a10fa62044904919b1ade362c3fd85ff1b0d22be23d90d89153197c6bb48a5808222922cfc0470b3d22962e7828f043121f623f914e90f7001c01b800290df00948fb808d10db00143a24851853e062c19092d52272088240cc96b0146261a3ecc3ad073606f40e180b9017a01041494751806e02122c9c1c1038607c40368020819b170c01a9137224500160f687510fa6089411080cd0b26053c00247ab88ba177c8b747a780ce36023cdcd771bd646946a8478ba0be101a3a7c45708be36b22d4c5a918f91cee036928e8e6f1e6c3e745a9891a375a2d3cc731ac212346a8459f838206f48d5433b805a2592100c1bf12820eb41d182c312aa032c63a93cf00da31f2087d2b910f60b3a054c29f1569015615091e1234900be1908ac4805b000c6748c2d01c203ac635805b17e9000e00181c1038600b40f780a8805b0804001802d014e33c46748055185a11a40178ce104f24b5c3c1874f187a043a168c0350b861cec96b410fa12631aa02ac02d04020e6c1d6800300aa00ec148865f19d20e8c6168d09103200ec67082791b0231ac07082a312d10156100802d0cd230b40e181c1021e008420f8201000600b402a8ce907360e8c168865f0cd60cec1228241082203740a088ae86770eb40de83a3057e36049e7886f1152028c46142d1985a070c0e0810f00420804001802d00aa33a41d6839b04ea0a4412082d1083e373a168c41f075a0e8c32f82bf1b02353463e8dd723ea1e2c43e410f8402000c01680a719d20eb41cd81bd0a8e0e8c0f781f10522197c334866b0e260afc6c093cf115222ec466886d117e043c0518c4f18ae318c22987051886312c1a68c5e814f173401e92be80ab33a41d6839b00aa07bc1488893014e09e484981f1186a0e8c9d88c27053e2252053c5a903de169a02ac003014e015467482d1185a09e495c87830f5233d49028b7d1a1221f463542d180763382053c1c10386029a02acd0123aa00b6100833b05a200b432d8de4805b000c01681f105a207040e1805500761cda02ac2d1188e33a4016833b0b3e445c64080e10be608e414e800304023d8c95c87830f5201522cfc003005a07c42c682d1188e15442428ce9075a07041cd81c3048a090414884310b3e1cde010841f1b8d167e7b18d95073606f41d4803919520c4458f82e9147e027c4b542d18aa2000c01681f10b1a121467483ad03820e6c0de83a9038630b4077859f0492091412082910e6e107c010803900fe0c4416887a7089e043c651892d122604444b547a79b6234bc13c8e088e6f1cdc6e7473ba13610b239bc5510a8e15346d292090fb61cec95c92148b3f000c01681f10b1a167c3d38737089e369239bc7a7005a000c0f8858d1b4a070c0e0802d03e21cdc0108ce9185a03bc2a880030b1a)) (q (ReplayFast.packedGroup 6 0x33403980dd011a07c42f68669035a10748fd93412772134c36b868a811b3414002865b011903763f593c11169023603983ad07460afc10b81bf01b216a46e34073819a33a403c80051a0a0eb42a383a30a9a107c2f585930676000c016804d00d6019c15e865b279e037410084430b4e01cc284808d1bd6116c6fc408d87460eb415e802d07521b641a28977011a123466683211b290236633832118ed01ce9e785a7108e21240df894507460ea427a834f12ee05543c6878f0f261d4c3a4808d028201541268309086201cc246814918cd02362a885470a9a315c86e8cd9004a02320a0cd050bc61e94333814081bb107c03c85930676000c0338ce91a0a00141d183ad057a196c9e7806b019a151c1d493c101ba352465f8d6108aa355436b86e90dde1c541a78d671ad63514192870516a103760028ce9019a107c03c8593067600b4001806b00ce34141d183ad057a196c9e080dd0bd610b49e7804d0a8e15342ca85e10db2142422145e18bc211546db8b07145d178666788511b311656016839b07461ba43778411028225e2216cc7918e6322c6338455145e062c64286ef18ed0cee002929b1a0a001432d80cd1a0a46ec10b88cb19f211442468c78819b3414002866919ea0cec849841f00f2164c0668053009e31ca066c41f00f2164c67481c303820cec01081ef0b2a001468291bd0cb6033219dc595000a34148de841f00f2164c67481bd0386013403580670676196c9e780cd114a0a3c12680bf08d2178401580750e8e1d1485087d3085a1e6c2c3822518e612346b045e1998a35246db8d8d0bc644ea066c33b019a17846d4879b00564f2a066c1bd038634dc6db8029019a01d413a8747017e428494f45e1837a070c2f08275017e11a42f291a50f261d2403a848d005631e22f2cd171a9200a43eb929c8bc3015468b80cd1a91165603c8ce9000600b42ca804d002e371c2c9806b00ce21b22cac003002e00b467480791a0a00141d683a30b2a164c03382bd12f6196c9e74595800601340168ce9000a3414621802500ea1d143e9865b009a375c8d28d4d00ca16a206ec029005606f40e193c11146348c23f80dc898b01948a5433b81e21652187c0172285023604692c0842f3414334800480f301e467a41ad9b4a11446e34155a34a08942f28e10828f051c48b81131261051e08b8115121901e600390d3000b01bc68283ad037a0e8c002807923761d3468084570f021d3c6d2867f000e008c01f8041028e328c6918db716fa0b0c2db8c79009e0394151830f035a01cc51787470e8a352486b87610bf242b4855820321a2139418e810d02aa33120d6c183030a085a04dc1ef0082008203ccd01000a01bc68281bd038633d420f860900f2008c0158029004e164c45d892d017e178445e40798c1233d40028d0500f2026c19d81ad1a0a107c2c980430cbe36a219dc00519ea182403c809b083e0cec2c98043007e01046b7886f01ca265219dc0050c1201e404d8d050382070c19d90e50bc23d8c6f58d771aa216dc262433b9a92424c0298d6f18f2039419d80748bc31734416433b9ade4f3c2f0409b9a0a22ec003914e80f3182467a80051a0a01e404d8007009a019c43e8d770d5e354204dc0790c12341404d81ad8cbe354402981ad0676424c357cc8101ca4f2c40341ad9152341204dc0790b6a10943048cf5000a01bc1d683a3057e026c6a18d771b0a19fc020825716fa06b4564467f90fa341204dd093279e026c02785e10bff039403a45e18e8a1d243e98811242217fa04dcc7301361316029904a80f333d420f800500da164c01f807919d20394262909318c913163d3841f0b2601042fc806d0b6a039404d867f0bb6202c408921321ae1d2426285e100ee424c35747a780da48122cac0e5190101e60028cf5083e164c020803f0b6a182468288c300f232a48f7865f196101e667a841f0b26001401f80410b6a230c3048d05037a01e43a387452142435c3e987610b2a10bc3ea87a706763d8c3f9827501791e9e036841f0b2601042da85e1007e01bc1d681bd07461e9c161873b215609741b583390f56346c101811713711eae2fc86af00da47bc47384e521591e9e061867e80f3107c2c9803f008216d446185f900da01d403c804f03261abc456867fa3de026e2a885470a9a026a304ccf5000a18243d38007008600fc02087ab100a19fc456886f0b6a181c461c007037e202c40890a121ae1d24217807500f201440c185e119261b0c9e48a628bc3230c2f0486f837e348c65185b71b6e176c301880b1022435c3a4911b00f235746c681830d86331233fc00700862014020803f083e34144378d23194631e42db804f00ea1d1c3a490d71022080c30182ef0bba176c6dd8dbf0cfe36da437c007100a010401f841f1a0a06f4466911d08d202f413a89370e8e1d2486b88110fe647bc9078c990bba48f4437493780ea013c63548cd837e1f6c850874b101601d403c920f009e01440c185dd18ce32441a1919891870454101486f9a6e34fc69d867f8c3619fc2e5913c900b06fc07880e7229631d23d5c7a7000e1eac07880e721651eae00287a7007e001c3048cf50f5601d403c805300a2060c64e8cbf2792064c6aa47ab800a1e9c020803f008600343048cf50e922044402886f00a61eaa437c74910221d1c850841f1a0a) (q (ReplayFast.packedGroup 6 0x350c1e48129167a35145b48261076e0b2c5f182e50e3a0c9c68087550f2e1f245578409018a1c6c42090d701e60a1414080290b7a080a6a2c09903a1350e1bd8b03040a185c69d931f1a8a193c85c4c0b99022f8c5d78a7316d2350c6d6871716d22cf41308a73013a0b2c1dc8be305ca1c6c42090d7064e1dbc3cb81c7050a0a042de9288864f2da459e82610f3a0c9c55780c10c7e302a6d8c69f041a0c5a6d6cb3d04c2027416583b906f610243e5855d0eb61e645ed8b3705021a846b54da58abe2f542ae863b17b62c0c35084309a872c0c38e837b1b4a350c30b8ca49b4b241c48183931b4936a631d82949b4b2da41658c668727030432583929b3304bc6cac55d17b5364606387708e6f1cdc9c54d8d813a3aa26c5c20b062d2cde085812f038e157404e8b3699a70e8414c4c7984d235943298d67266a334c63c4477878e2f54581863b08ed0c9e062832694c72cf46058a630fd5302e5b48c0b167934061fb856b1a01361e02d8063036530a6614883e9b0b185c33b4d3f818e34fa6c0c2cd081235f63e4905d187935de1ea8c3c9ae721b496f81d89adf185c3384d6b83ee0c5a0fac1f51951359e13483f50ca610b464785f72121359632980c09ac34dd486181da99d333ac67490789abb1c0413683b28e6b0f1c108869f06250c9e82e879d064e1f020aec15d0e69356602d80849aab1c747784d518e3a43ca3b8c7710ef135360ab93329a93128c2484d458e3a185c33886770c7612c26a1c617040a34ec98f91609a7f128c3a64d3b8c2e081412a432d8a5e12cc8c542a587220a941964d3783820b6483a4cc981a23322699cfd91eb20c848084d2f82624e7a695c25500be0972693c0c507be076a691c0d91db9340668f937098ef03041fb856b1a0231da68fd063011e317a63bc64f0c960f1c1fb856b037e418c62f8c77011e346e1e3863904220a6268bc069047134262b5906a9a0b0ecc680d0630126317a67ec12102620082678d05f03a9339682f840899bb22d42714cd98e3a10b435b865321e61d841fa826918f2323c99a8cd3a2964202418c83100ca490a605c2611815315e2d486bb18ad333e1d38399075a324a666c3a707320c4a664c0cf004133160f2907f02f9330616d868a997f0c4c18a8045043132f63b587d099630b6c34d910099571ae48fe4ca985b20082652c69f0de5328e1e39075210e0b6c2d64c9fa21e0f7c9b4432785520c9c0ea4c9982420082560c2cd1581323e15f8c8f0585322e2058c8b039d324e843925307652a761ea83d115392c3e16582cd161d3246020927499030f4c6404c8f80ca08ea645c03f0175321e0e7840b007e4592642d1151d523de40718edc99030f445a64c7d81da3aa263cc3f5216131de37e856b07ee418c62f9087003a024c2d68c7585b60eca639c0c503b52c7e58f831898df205c3c14c6781b23b74632c0c9018e2a32631c78b2221317e0f2906300c6035a62dd05f080510fe021843e98af15ac1fb85a903ca418c35c806323fd311e00c817c95970b2c5654c438d0a16b261ec0c703b530e617b83b2986b04d40e84c31a1fe195c2d64c2d814203da615c26d252d30a63a18406984f0f2c05a82969847030c8314c1f818a306e0a481d48cab195494b4c138ca619c2607c7430811302e06482ae980f0f249804c0382a607625fec3c7026a2fe605a81d097e304bc2714be586ae3dd25e2c20d04b92df64c382be96a309a482b4b438b5a2c1c11b8346963f0e9c14c4b078d6a1afc2d64a638f3a1f22521c2d724a928fe4c38670946b0f240e849b98eba1f8a4cec3c7042226561348292930f193432885ac92f70f6c985485180a621424bbc5df234d25ae02991e29297113c8974937801245f2422c6a1108905062e08140925b12cc9c24917804e35720aac155181524361e3932c806700cc93948e780ae46ca414c187105123361ee92f68b4f14ec2d348cb80c21d42461c06b279106860d0936a917b06f484448bb878a0732199c5cf0665164e20f8592916b012493448ad809245e2454c3e320ba20d443681d90d4a051428448a587ea195c117909091471594977487da1b246ec148487b8816073c047812290df04cc0e8484585ae04d4422486d87c61c1a424c22b22e9211e35a86bf2771201e2b183f10e212016257857c8fd70edc16684028faf0f2c99d47d584d20f2c1488293015e02ac01087ab845a0954129865b00b60b023d3c7a50b5a1bfc16d90748f4b08bc32890908f37052482747818d760d223b0c6530ea71c74060474f989a312c2a94419883207623a6c1db25b203e2357c14b03b119fe28d85728c13422c20145e58aca1cbc2c145e187da4b722d4c56b07ee1c422d3c5410b2b1a8499e455182be0fbc1a24477840a0a4a218c3c706f20814983932c885b0fd4329870e88571c4438683cf0c7e4c6c0ed43418d6e0d021c9c3f70ad60304388864f06810e361fb9218863f0e441e8831f08050cee1e882c704c2100c1c9831f863e0aa2199c041051e0872198c4770aa50c962e593d086130ccc1c68330842f43040eb4201a75213aa0d6c0532421026e0e081c30135055622b8da482830bbc10140dda3720892066c5b508a6412a002c00519ea018443d842a811b020c04281af04a901e64a5897a800b00145fa4073806a170c89140059a0a0ea42a6800500f2) (ReplayFast.packedGroup 6 0x10418b4d8b85860af42f9823a9ae70fdc68f4273800e035a049c09304e50a1663c82849a5f0f246974d43a0a634161db840899331ddc3b3819a926f301c1e481bd20e622f449b8c98850b341438e82849933326492f4d05850a1c5c1928b69167a419c5f14c8187de371a587c6a11b15298e1f1905d106a35ca17fc3f126c50a160458dbb05060bfc1928797050a2c3c060863f1a0a320450e8d4314c534160de83c90dfa0fdc16b8d04a1f70c442e9831498cf177c3004b0f81160c943cb8c6685ff2f8c17f8b69064a022c3cb83e1167a098406490690d4a1bcc30b8b0285ff2f8c5b483e1050a301c192808b0f2e2c3c59e90fb079206f44818907177e287488a8937117a102c17f81210042419c3248a6306ae460c3d38baea22b0984192879717aa44061f080c90c9242b624f92ea8f4f0fbc3d34b0f955e0c940458b69215a0a1459e80c5079231cc58790ab8132073a587c2610f2e1dd43bc87990eb21e7c07b82af093218fc33a862527162efa3cbcb0f0f2e2d52616c49f1859362e09a91069ad71ddc3b3819898cb20f43854c1f84aa097402f90b8964b4b64079479785960b245924285850a29ca1dfc12d1b150a161428325167a42ac8808b0f16d209841df879d20ba0a0c1e98d6b17c6319415782a90c7e087c3a98aaf183e07541f887969ad70c9459e8261077e1e7486e4797828a3f920bbc06302ed0efe1df876f0f2e071c6b58280a20f14b48304d6b821635aa880d169177d43fe852849286e71c941b94285850a29ca632c0c3248a319287dc283177d43de13090dd87c203249bf50c587be41740ed50c3a20e01da85ec6170cf142ce29a86f8a15b0f7c1f08ab09be70fac6f950ab967a02745394d2b815634ac010509b893e423e06480f6901b205c406508ba0be31ca844c05b00be0af2565cacb15dd083e1e3820f1bc1104e1f48412a1031a940a29190a0e3150c05580969fc73f8c3bb506f8c161be27f4c4b90d661a6c6604fe78a6a142a3eac3e30fa93f9616b83449fc71d9c0ce4fe183ca018c8314fc7810238447bfc03903a13db62a081e49d6f3db476e82a71efd384601b80809c1301740bb4e038c1a16b26fcc03701051da63ac87689beb03140a58ed69be71c842094deb87c623340a9918e85f70bec1d94de585ae1aec1a34dcb80ba05f2192c325177e0dd46e54de1806e0a426edc6a50e151f5613482bd2122030c31f87d503b5375e005817c9ba70fa42074d058ad634126e7c05f0475372e1928bbf0e560c946ddc08b177d267612e825500be45823ead05b26e91e9e0b7933e88ef1aec2d4432588ee06f41e3832504d2240c48386911606081414986330f4e0e7c1bc87d502420c42348c6391339163e0578290864b11dc1e3827505060b9450e8903120e2da41658b03040a0de430b8d3b04ba017c19283571b762eba192cfc71fc216dc0ff87830f0a435c40b8825101618042c785910bb217742ed86290d2242e47f48fe51fc63f9c35a8324986319246184dc78d8205cc1a44dc382920cba6dfc14503c936ee16b8233121a0c4434d813102424d2c8a482929b5b128c07c4c3181920ac2316c2d70e6a41e437f8c3088ef11dc3164ce987a20d5c203462d8c5a0b2c5b4462d8c5a11de1348a730abe11da316c62d18f30de4581462d8c5a0f1c63c82d719d2240c48387351b5a08144868d3b04661a6c9a585ad04da0a4a6d6cf830e06460a674c62d07ae1c5c5398b69077210243e48835261931e61418a1d17cb2f945d74c77818e1d32316c62d0e2e2f8c63b8ce918f131de38b8c7718cd36964ef835715c933668a086948c5b18b466c8be2906315ac1fb8830983f28745b48aaf183e2eba6ccc2d901fe0c426a1c357175d18b65f1871d0c5a1c7463b462f8ad603042d481e520c618fc3528145018641ba316c0d918ca3bc22c4c62f0b1218b2141d073050530c616b907907da1c045a148418716100a141c28305ae350c1bd8841160608ac4248617033e096a420cd43050621046188a729a8b18fc3374c3187da0b5c1bd89071206157c2ae8bd517b61a8429d84e3062e0c5426f908f086608641cc84b504562df2141cd4310820a0c53983d70e0636645818c31072a0e641bd8db10c2e241c481855d17b61a8429d84df21d612cc25a8d449b3336645394c31967a0b341bd83b91862097c581837b1b62185c48389030aba2f6c350853b062a137c37b839f05b612cc6a2c6c7130e08bc15f4d43850621045b48b030c2e350c1eb8a731b5a1c5c1bd8d451b4a2f6c6dbc6a1025e0c5a6d2c55d14e535161bd830d0df614ec6ca4d4387ae29cc59e8261059a0dec1dc8d9918630274618828103ee0a1418b4c318f2e1f04169855d062a1a845ed4c0b8bde1b1a59bc6a50c7e1c2a420cda514e51c6e1028294850b1a846ca4283850a0dec5f183f505060b5c35d834704562c0a193c0c70ef21cfc6a48bcc850741cc5d783d1050a2f8c53983b9064e2cf416682830eea30f42d3c761155d0a0e59e809d120e240c1bd875b0f322cdc2af855d17aa2f6c35085a70a76138c26f83170baa12d40fb82830502189412f8655068230c2193c28517c631e438e8be2850b0dec14282d717c62da41f886bb05960f4c1a4834702be087c55780c51a4e1de482e879f0f920aa4158838b0c7e102438b90f2850b302c6408be3175e))))) (q (q (q (ReplayFast.packedGroup 6 0x38e1dc83b7148d037e61c80e31d5a037c72b40e381c6039c70a540580c200ec0424c399dca3a840768e228d273b743498f78944f028404e8a26963f00ec6ac495f860230e2253c4ad094e257a4a4c3c70086011c58f4945928a2522a01d4031d5a03ac72b540381de03c470a53ff874e0e6418c4c7d9ef231f472753f780860a527f2c06300ca3f924bec97d058e25ba9f8c55715513f2e7e593f0a10f436418384e29ee3155c5db4ca9a10e32a41d94a8385460a7c7b8494995062a2c1648948a7e32b1c9ff8aba9f974fdc9f84a79928229e41658a76928b251454082cb1285251616382cd12893afe75f827f1f9550060758a2e95e712ac57953ff8592256a9fec5570aaa2f429fdc2cb13a14fe63e38572a7e34fc44aa53f7859a0b2c55a53f5876e25ca230c52500e212b423053f385960b344f24c478022311a9f8c2c712a546ae34c91aa95630f5c1ea8ab0a7df052c64c86ae915312cc45453ed82c608d41a553eb9afa1faa9f4c1491dad4f9e09581d0a6ff0f6c9bf53e580c605e20bbc5cf0439034e0698176a2c7024c8b152b595ca2b641a98aee9b634ad45c9458f86f236c2103c2070b1d4f8e05793e1824e07429efc3f708ee0b140be51f787a247da9eecea91c9e037c76e4273801209ca9edc1a503c94f66004800701a9034e00c801301a5310e83e8c430aa50b8e34382e2a7af0b548d9c3db23654da60649368a7ab03fc0f053b5824e4ed291dc15924754f4e3509320a79f059402d81b8a2df00dc0d84bf987962fe20ccc19922de0752437c3cb015e21ba899c3dd22654f2e062874c98e70f8463953c98ad24682158c3ed05614efe1ee81491ad735ac0ec42f5876a0bd29ddc04505214ed605881ca90930b7442453b382be06d2417c61f105d4ec6199825ca117422c20153938d664e4a9d7c68d0de14ea635986bd26954e7e5be8df8a7271af49dc51258bea44929c2c7e509d50aae38586a505554dfe3bb87b31b854dc613082c922014dae13083bb0e6149461e29250984f18ec6134dc385aa0d546e153698c924a4a9b1c5990b9e307a424c36d10914d361aa82f4a67f002400c813ea1030fb411583e3109242041a34c5b86a6316a2a8c22b06d6154299ec209052947de1a991f6a677082412a4e038c26380a8fec69d23f94ce61c193358c2e096a999c0190026035a939c6b924e54cc61aa832ea5e70f64979532d8eb2426a344c68909760b8a98fc71726554c461f18d7ca6170f8c631530785be0d1a980c22b07da1f5297bc2d505e54bbe11583ed2121450e1eb9142a5c712f4345515787ba44cc356814d22ad4b7e36992dea5970b54965429b8df20a6c37d52df8dbe1a2a96ec4dd09be1a7421d52cda59a03bc0788e20a59b3b2c0758e90a5970d4c9da52c18dfe0b841d942f186aa0bc295fc3e725014ad61a98baea563081c03f825c8c572034315529f83de07c412a529d8a6a1b0437c42ab87220b4c155529587d24cc2949c49f09254a3e10380b305294a2609e81131e254a0e01b80b8a11b0fa4846528187864552909c14d242549d616e8348a4e714b48d0526d87d249a61e18414871f0e3c3e447dd8d4a1f7292bc14b03351d063a08386a4ab14ec0db525386da0d1a90bc255242e096a924c3e506ca104259bc5eb0b590b9e1cb834885030b9c140482787c60f9c11583652492209c3bd8717107a10441cb8399068e2cdc15f524d8e2e456a413c3ed04560d94924877b107a21b49ba86a50c7e209a924c36507c60c940ec80c3028a490e92185e0a48f18fc3385243874e212291ec71d08ed376e6ed86f8a4770b7442442b587a21faa049c2b5012548661b2808aa42f00ec9c942ab868e087c155521387ba1ab48ab88cca4230f8c61e520f846a0af2904c269210a453614980411ac3172410d4a6385be1a648a6438fa0ba0c92158d05d106a298c1d38d60855b0ac41c782aca3ff1b040b391cd0e763f9a8fec4330bad47de3ee93b30805479e34e86faa3c70f442034d6187c63582601c3db18054786259918ca3ab17a436351c3809249b28d9c153065e4ce40ec47af8f5e1dda8d8c00b002602028d5c69d0b59464614b829322ff0104941513b905e0c3a34bc041007e0c42349c0e71c9d162e34b858b0d25375e5be8dd70175445e003813a98f3444c89d4be5862a011418944c58586131415f4b7d8022001c05d490387c60762192c3e303b50a0e63c8282850b12242a484e0850745fc5df8325167a0b344838903050a445c1f9828316060b5c5be4283a2fe2efc1418a1d064a2cf41668be4a313034402e81e0a22f46245df8aaf07aa0c9459e82cd076e445c1a8918f9afa100a88bc285222e0fb416b9189177e0c9459e82cd120e240c5818b7d84560d1c35f86b50c2e33ac12a820d199e2df288bd189177e0a0c50e8aaf07aa0c9459e82cd076e2ebc1ab9116a31345fc1b88b02a22f100c88b87c89b4b3694577517f850a0f048a2517d84de02b490b517987a2100a8bac63f01860b028b7c7670eed45860b7934c842704c41098316a29f01a4160514398521c220f9c1f303e20afa195d339065545069ba83e3262144ee18890fb043144de02d914aa26b08bc16051338d5a1c2a897c2d70d3e1a6c5a1511d8e0244d288bd05d1b8d44560b781690041362e6c580690579371e1ed8c3c98eb1bfc63a4dbb807e) (ReplayFast.packedGroup 6 0x93c40486071a0538862f786588b731c0437f81ef083a17542d644298b72130c23584289a670a7432c4c918bbe353a632cdd5014e3722627cce719d647d46364c4d8b6a16cc6de48bf80be091404247bd8f7a12bc05e88bf1c29312e13d9122987f204c8fa4a2f80ae0a7c06e48bfa40e12bc05e8eaa913709ec75c47fd80be00ec12080848f7b12bc05e8ea9095e02f433187bd1d5617c490284430022001c2b091051136314462784ef1d9a11543fe8ec49137115c22f889b0a5610e46208c3f09dd226e2b08ec3189a312c3fec439087645dc3dfc5d120c11ef625780bd1342039475592c91d411eee8d18eaa8f231c649a4478f8e560dd492546cb8bce17cc12b40dd8bbe03722f4c3e1221e19243bd8c648a9344348f144ff8c7619d21b9c3f706e513e60a4911106aa3262271c02b0b7610ba1adc30722fd0c3e02e8039239508e6190835b0f7608e43e987fc84731ef43dd88210fa64122028c3a907460d12011c617004500be27f930e8047184436585e90dae1b44028800f000e00340178047007a008c88b8239047613e458386690cc609c494b86230a9243f2011c6d10dae3e44028802f008e00f427186cb0db2012418b80430046001c2f4878f0cd2198c14a830f1f9e1e4474f8e9b1ce20bac13d8ab68f233fe47eb8ec9280240f23c7c4e3062e13e422590af036e1b044e989d52022410c22d8e9f05d6399a27cce8d2066116c81644e389c63a640ca8e3a89c7065c0c88f28805f014400385e90dae1b4401790c9205a40642269032805f014401780370cd200ec14a86cb0db200e418b86d709c6001c7c886d1061e3f3c7fc84f905d20bac79544f995ae2adc13d9020861f17a4864402f8bd2014400386d70da200bc864878e80a31b4436b889b00a20c3c3318f91005e1e3c94d84f9222e112c160879120463f547f68f4f05460c8456286c1261d1e4622a802b1fb63ffc4288f5c8f1f406422a903289f33c3c22a8efe805f198c7c886d11d1a4a6c74e8e711c5a0a8c2258e4b261e468c3608e6b058200ba187c30f1d023a642268e90861f0c3c22d845520390c3e80f8451207d014636886d70c223e4444d843b061e3a6481992a308963f6c7ae818b09f2014424c83210316014c7ff867525923c3c14f8851044200a43c88fd30f7e46bc6b044f988f6120432d903f1da23ffc82380ed117d0c3e308843b0da23e4444d830f08b6065c028847b0902196c8168ffb259a3b2c82092a3004a28bc7ec40518c2210f421d8f910db21b2c36880512556198c23984f91ff240ec764903d004a09f40758a2f1fae42ec4a98911052a49546b044f98c2217a498790d30d6613e427f913a80a340b4a1d8ffb0cea112c95192c91eb234cc7ec835b1e1601443dd829f24610c3e3688e8d0da24a8c735844b1c960164308843b1ce20c3c23d91bd0cb618ec71092cd1d3a4dbc02a82791ccd0c3e3688e6b1f2239c42258e4b064201643088e9b287a4b243318e2d1d220c3c14f80e904421e3c3d482cf04ea09ec6488e66a87b39c473586751d3a20b494d82a11c4238b416080e112a9226e2f486d1088e3eaa44cc89b113a0d4c44c543b85ca086c808543980b6020a187c6110bd2121c98790d308c61acc18751ed804a47b2a1bc02900e950d602980749f231b4436c8f90a0931a542c89286a08740cc22591cf1eba0c847ed457d8a8215f2810d021209140467b1904305d6404288bd1f90d82473a822c013222d408682284c3204150ce26d85410b0141862959060a2bf14f48af521385aa484a1c7c38f070d4c8616b8361264150c61f9856b248a07940ab8cc8a85f14642b9542d87ea1c3aa15c5eb088550a6065931aa4773fcc22b8fea9bcb0d8c6f24d3b86f234ea6a6c36b24750efe1bb83be88270f14209411f823e353232ac2710ca94c361f0930c908b0f24422414180620502971c2e125c51e861d680050c4a0e6c14b433b8f420cea571c14515c5472630791c883eb0f2467e81f506314b060e092c092bb107c0f8895ca84f0c4c90f8310a84b156443b5423872a0d226dbc37b1b6d2bce08e8af2a8430f5435753dd80d642ba7b7c011000e02da772c5f90b5930e69ee8c391c4603ac750499f808610ea21fc481087d248e491891d0a36267a349c6931ede388c0788ee4a83f0b6c96f541d8d3e50724a4c9490871507610885d6a8373eb474245498a92137a594c2c916512c4e16582cd1625506600c800b017504ee081813a9b7736ec8a849238a4a248aa0bc55715f950562ac893ca82715645325255825e495261ac3c91869504622e90e085b312dc16c4c6f80e20672314cc6f0c513eb6817845720292d762ab855516b9248e28c892295e712ec7d6495d8bf24ee2253c4a715e625724cbd0d9086e44242e8831692fb25f44cb5403a80610e2a07c5c7087950362aa8bbaa817502c50c851b17b1502e29085131435252602489489c2f385c73680ef1ced500e1e481310086074263ed40318f949e61e481f5062a0c4c0f78cfca47f07bca054a23813e288a16cc2d9247d421e2ac8a3a9f5b0b6493c4f7b860a421a7b7c69301ca03a472b4a6b8ab2155c53548958aae2692449c895058e224a537c5590aaa29ba4a5cf7b1f5a3dbc7da8ee712963e5aa05c1f104a550261ef8b52a80f003405f4ead8b9a10da21fc5cd087d30e607280e11c29)) (q (ReplayFast.packedGroup 6 0x43e2113c2211b5e131c6de82271a96473c03691f9063a481427284f51b7237042ed881a844f177c029860110121f4c113831d088a136466383291b81131e20f87010dfe07bc2e986e7060e16b46d18d8f1a9617646994411809a107c11087010a9e0ec41ce8545074a0eac0f785af0b620c1c8928b4d098e36bc6268da30dce1b7c1a38d8f1b8a10446b8832308022b72263c22123864abc35084c68a0701342f78221182e30248e192af0a0616cc3508c208a0707bc0268c090baa151420f87010a9e0ec48928c25044222d42f78c17075e0e742818c11115e31a2281d2af098216e42ec822123860b9422c8c1509a6308433e869510424982026c83708ae07bc026830708a608a45ff86ff0e02107c2d685f10a8a153c1d89125184a305411083a5075611145f9834f06520a9e60e8bff075e0e9415f8503180108a6110940480ab015c02a404d906e114c22b85d30b9e16642da841b074a0eac8c9927d009a01ac036806117e62ffc60a8c1918422fac2ef8e3b183a18641538229184a1b6c1a284d8845307b433e83290b2e1e5411448379a0617be0f785c9166d140e1508ac489b31bfc37e85f509b108861108425a34633da183c7010dfe107c772422199ce08841838bf68667304422c8c14860f0ccc3e988090f1a42847108c4f12ee17bc1838425106e378c281845d21dd17be62e83078bde1bfc18385d30d46130463385b508ae46da633cdaf106f117c41b4c5d98ce16c4303845f115e37da4bbc3330fa620243c987491c42177c62786e712ee180402985b10b66131c6c48e0d08ba47b48dd8c5c92ef313c37383330fa6202471085ef8bbe3672199c0531c42313c199845d08ae0de42f746039af247d48d286028bdf25dc6b885ef1af125de8fa91a50c0617bc6d38e3b1b7117be2f788ac8c0737b46e492c9190517be02483af073a38b2263c5b10b6638344578dee8667388462784c7066600ac2f744c78666131c686433380a638841998ceb234a06b414e8db91b4e1c0437e8e4a898f388419986031016428462684c7236d180e62692c48bdf16d437f83070ba61a8c260842f212a4b12199cceb00a638842ef8c4f049a469473585ef1bda03c41998307060a383c65985b3004e17ee30191eb28690cce02991a50baa1074380854f076215140f783331c2644946ec433380a646948fa8c8d0b721a948cd85fb19b6019c1998c59248247b2199c0530666023c70590e512ee03fc4088cb30e92009c03a45ef9c4239ac2dc85ef0be247d463f8ddf1b92466c0788ccb2482018c02991ed00ea3114013808f25a2329a735c053234a39ac408874923da39c462783af073a197c963829706f222b2738c5d5105a3162735c6071c41399e2f88dd09c771c041d783a50dfa17c496482bd0cb138b696393c1052d3886627824d1a0535fe13a85b90baa014c6bf85f11c0a3884628882d1bce03c402a4e218b7217c4702827500a635fc0758054966f1c0437f841f166d381e07f81a302f9368e380854f076215146e08da7083e4492699c813228d313e1109334969b354c6a588af1abd140e6e68daf1bf617c42dc44d989ea1b1a1a6c4571b4d0886120824b0442140c69984d925d20d325a5cda31b5e113c6f1434d869a0eac1d2834500760ebc37f85450dfa152c2838cc30d8e175421d85ef057e364c6ba8d4f199637646e68321054211645a58dc9095e14645a6434d869a381c6274d9d989a1802627cc911b39136669985030442092c120824f189e324426c8e071b3b364c6a78ccb1b4e36748e34e07a55e44a426a8d931a9e332c6ee8829194d13666488cc31b9a4abc6c98d4f1996377c2738763194e136437b4c4f9a6615142a58c4f0a1248726d1c45308b236aa67fccff08b233ea627cd330a0608841258241189e33ec6778d111976339c22785dd238e33cc3e99129101234346cfc5b30c01313e030841f1a66140c120803b075e153c2a283a50756152c0f79205057e474408481e50042036404b92c71a22313c67985dd1b3b1f4c2da920a9a6733dc2228d33044233dc225841f0a06092c120824f0e021bfc0f786f70ba616b42ec85f11b3a114c6794d9d9aae35ec6cd8dff1bf636bc19182a10b6a204c1114d33875e33dc2dc85f10076175421d850d0496112c127839d1b3a029c41682971a65367692c8d33a1d6087266fc6bd0a0933566e4844f1b4d330e6e684531b4d31a6416829691cf029c7064503849e340a110c24f18d23744634824f1c5a1f4c1258d9d0482356c6bf8cc319aa1bfc37e8cdf19120a7c02b88e7044201ec2ec831d0a06381a66fc24f0482092c6348d7f1c5a1f4c6ce8d5b1986335401d83af074a337c15f8e6699bf112c7384cc38e021bf402c9287064246942ec82211a663812634ce2d0fa6092c38086fd19d638ec73585df23ea368c6cf8cc318d2016c7108cdf199617d48c94e218a8a152c35283230a12088c66582a1241a336a6d1d1f50bbe368c6618c691c42337c191822319960a849648cda9c430d346654da38bbe1c0437e8d9f80b24a1c8cd8225234a367c6d1829d1c41140e28186c69cd709046734e3b9c76112c67b4e3b8482092c71d8e6b19cd39c61259285083e093c38086ff03de17c49ac85ac9cd733bc1918d109ccf017406c8083274e4b6a725c5f10cb138ee120824b07560e941a38b9e9c5b) (ReplayFast.packedGroup 6 0x11ae3768b4a8853153c241890b1a2a013451885bb1abe175c471846b08523d8c2468035278910a6235804d089e28e469e842911671bb4696446b801e01341d7839d05261c0437f8d311bce09ec23588b30ce6399c2d648e3801e153c241804d075e0e7414987010dfe17642d688e31a62379c13d846b1165238e0f885dd0bbe336c6a9846b11c5357e3708d1499b7113c5a586db1be128e62dd803504f649c2518cde91c02113c370800f1c02013438086ff0bae383451885d90bbe16b40f88d5e9463013469a80350b721bb46fb490b8dd63452478c27d18650ca6483832919b623c466b4907958a2ae4150804d1a7209ec70548f1854209ec55a48eb8ba20c1a070c0e1021d237e01c88b980ba22860cf808290b70d647674697896614ac26d44f5801e0fb413482d720f234dc0e187a10d2e00847f2920e88470e9c1cc8310821f09e408742519e5a39440c28f12813728e45184003801e026c00140a58016465a00ed30d20b6443a00bc2cd1a09003e4508423001e3674483400f814a094400b801d0aea159406a800e8847216c483825109ea22e442d8423120d22e625188ea90b7216c288825090b7228446f890b10b60f5c47888b9059a34143e887c70ae612b447548f191e23884a124f5d906a4c327acc3b51eb138b682e8835209e38b43c84f5986b2101a794c5630e193bfe2a2858291fb030c47e477387c61abc28d87729af31fd42b94a8387ce424247eca831d6d228639588a091ef0f8c357488f8a4a4e8a209c72b082521de1f5870e90cf1cac928484d87c219240649308891b01347b1827b1af110861d78efe883f117473e400f801e107c7ce8ee3091a3e92052c41f19ee029483e441d8dde022a1a6c537027d007e3948582801f108448382510a621ca4426841f003e005c43388fd001e159444781791e51003e4758421120e21dc0de907d0b06107c00b800f083a198c041834c90ef108448388771eb2157447b4f598a6e0942794c14b1e5d213621089070a7a0942211c4231099108621088f09e1f0f1438b92fa9d031cac6414d9d9d023ca2485ce81121522868ad88a0884322847408421249a3ca2210cf0f083e108420e8d9d090619748164d9d8cca36727a7c3c321193cae2da8035212d3ca6485871911bd3c3e25088ea9e170f4c2044eff809a0a4a1a6c34d1ba13b9602683af073a0a4a768c77103b53b3ea10905f27993b361f5872126ed3a067408017003a0354447841f1dc6031c42d4ecb85963b72764c0c71dc53a661fa8e989d8b0fdc1624e81803a3a02478c55711e13b0e08a84f89d7b0f148e942e787e20da435d82e726293ae636c86789d3f0f0439283eb26cd3a761ef93ca97e31a8429d8bf09d0315ac7404e218842107431d8e209d370b1c64fc2610196327a74cc6530585374e1e083751ba50d761e0835c9d230fdc9d3478185ae0fc43c04e818ec239c61fb8c5e86bb0b5c1ae83149cd70b5c1ae83e5068938ee1f493669c5b0514352850a9c4302d42444de587e23792709c24f0435094612888ea9aff031c7694cf58ac2141a128c25119ea1cac98e8017001e456c0434d1387d24af2128c25111bd15e67fa8fc904fe3af2226c3830105094620e8251083e3e4a128c2510e2e15e4229844d083e344c7d0425184a235fa6e2c4011eed35fe67a8017001e0212128c57919ea107c6e282511afe114c7d04dc59b3a107c7c28401083e3dda6e0c3f3274d36e61e191d29b4f09e47674c4b9f5a117c22a90168c5316ec01a827b0c52312a6d1c4531d0d33d62bc8cf5083e107467cc4551f2533d620f8e548af3107c7cf45778a6a46322a4c5490ae5108e20f857719ea108a2bbc41f19ed108e6ce8d7f0842108c2bc8cf90aee154a67cc41f19f2344c62645798842108c2bc85529b3b107c7d54d7f883e10747c94d13883e3e743368faa99f311347cf4cc788ae3a0a659c3c10f1d13d627a8cf919f63ecc2bb907c95af0f0420a44f58af6344c2bd85751a2a41f219bc4570b6a13d219ac337066928e608a8111147128c656b8a310226274a646c05f23b501d602780e708ba01d244ed23f1139320e1e292fa98d315942c04c67a47639ba236c3c510f50b4623682d0989b31347cf4c5d9e5e139c7d44c4f8b7a312a626cf9d169b11647d0442f806a10ba2c9c049009a164c93749778bee1bda406c80d0b1122be1b190ea854f309419182a6906f131c26f45fb8bbe03c42fd4821a346357a40dc6ed1b990ca61948d108853206c214481f8bde36e206ec05301b9206e850880b234d205615081ac8f2b0a74150873b17fd18ae0758053252117be8d18e3a8b7344648934597a3062bc227ac80b214213d2281c72b15d113d60158221a55246da026c04d04422be226cd1b1027d131e02292a4869b0d34606404d809a33da208d12b1b9108a630585ac844f369c6e6844d1b91013602682290a05013602685ef044e36cc2f781ef0baa0c1c6ad82211afe22d2113c04d08ba117c208841f04421c042a783b10a8a07bc11388b50baa470c2dc90d9255e09d4183912505ca17642f884690982131c26c8dfb1c26134c707867d0d2a207c3e9919b088a336a26cc5b90bb2180402990d908d2088445a82751016202440a87d3238a180c2a2841f03de1c042a783b10baa44944578fc11bee466c2228cd6898f2d346b186190c56))) (q (q (ReplayFast.packedGroup 6 0x8a40f881f3068e199c39582930652224c44e4329913235b2114c00f0dfe1c0411442cf801e48fc70142279b36363c22a8c0481d301341ce83ab01d1006e68180011a2a01341ce83ab003603a636e8312803734540008d0306521ba402e86dd0a96006c2e3803d087a228426f401b801e0e7437f82cf009a1c041d7854f0cce19b430886170c160a4c2418227061e16b4074840b0036501a194cd15000211ac368832888d71ba468a442986ae4c2a167c6e90dba0b3c01c86d111720b941944333809a35b468e82eb1b110ca6007854b0a8a142490d83ab074a0d241ce840f009a1c041d786ff0cc2199c30886170c16323c1498dcf0b5a48846ba83ab074a0d2419488991a8d0b3e02682cf1a4234f41768c9a844f2c5c4558b37044d0b3e65a82eb05de3282074c04d0b72347461d827f1b0502a60c389fd138a054c4ff40018002242c6814001884a33ac0008d150dc21b5437681eb0152117c1998dff1aae17bc2ee8dfb10262052054cd15084a33ac026890b000201bc12b80a90cca0ebc1d282bf159203a428141ed80a650da074c39d058e2af433584208003109467580a91216345400080e8821f3dfc04140018bde013437086d503d60b3c237800118c235a40878d40800317bc0f583af074a0afc02685dd0c02202c00090d708d63462000c5dd075e0e74026829100c207ac2f7880b1012435c3e9919b0cd616e421481ed2572448c62c8001234907b60f6804d1a7234f415086190cfa229c401446f80c2232c1c18df88853013466b8d35034a4ae46fc8c54859f07ac1d783a5057e01345ff8257184a307461081ed0bbe1e5433e8601112e202c401866b0c323062074cceb084a02a468a80e9059e1b8437681eb181a330c648804d007a34a46a786011016202486b87d3257247d46228c7f08fa4592167c429059d03a667584251a2a1b8436a81eb1bbe303402680e91016202486b87d31a52353c95c91f52336311463f8ccb006e016c0d2808288d74ae461b433388be206a167c6ed198507ae02685b70b6634f2074d2c50c0a17746b440bf8666117422f8de2815333ac4858d150a9607ac21480a9007a02fc8dd93410cba03a4167824500be323404381af0dc2137a167c54f0a8a152c1678c511892116462042cf875e0e9415f804d059e11ac7b18d3108b222ca235cce704f20a8458842cf809a381469c8d630b6e043e95c85df24c503a648581eb017e46ec68a865d0c82342c68190e1185d02fe0f580a9007a03a408788bf017d043e01e8545074a4f6c04140bf821e07ac3208429075e0e9437e80bf057e0af431f80c3259211ac5979141150902fe48581eb01521904074810f007a10a405f82cf24ee353c14f846b16150b3e93b8c7e817f153c05f84870b722cac6838cfb08de30ba074c10f121602a432083af0a8a0e9402f805d00b607a415e8c6d059e03a403c42cf9bce354c2db8a2e821f07ac054864108520ebc2a283a5021e017c030805d00b6353c0f482bd18fe0a7c167846b84f63752167c969018e2a02087cd1512161bb493b8c4c817f15141d288b0815307ac485804d015202fc6948dd10822181c40590d70fe600a460640bf809a02fc8dd8d2904f2311205fcdd5009a09ec69440a983d6242c68a804d08d602a407780bf1a6209ec70040ef809a2fec13d8c18817f345448581eb08d602a405f804d08ba03bc69a85b7005217ec41040ef817e117402685b104f6468c68c8a2f0ce64b2463840bf891a37a2054c04d017e02a47b18c110b6e00a43f990d7101618042ee8732815311ac05492c90ce502a605f84290c7a468c5f5804d075e0e9412b82bd01522ffa05fc0ef08d6013438086fd1a62379c7008c170b7a03c401491230f06205c3d482cf053a02fc23491c51c96381205fc00f008610a41ce843b087216842cc810f1912019c047887b017d043e14e829f1ab601b430140ef88d610a42a784870b7203bc6f38e01182e314423780f112dd03be23585b90852043c31e80ef17cd18f622e80f112d903be2dc80ef12da117422c8a308b7301342dc88f11a6916e613d827918a9043e0268f631822312407592b9021e1dfc14e87d30b72354c03685f90c071cec1b690b88b73014c301446b8852013438086ff0b9a46ec31e865d12ba095c23585b91ec630446248ded1aa603ac150810e8b730ebc1d282bf0b7201345ff8d191ac6504461b45b9809a177c2dc868f17f634e4619845d05420094315468f8b6e09e44718be68b732af455a845d05423072235c04d1a62379c60b8c511c0a356c0788279119110a602683af073a0a448dd842083d7242c68184291a2a013438081eb1ec636ac01a865d1bda176c5a5846b1e5611a431e85cb1bde16e43474b4b809a3d8c6d58035075e0e7413a82910fe6435c40591ef19aa2d2c22b8c11006e01840d780828e671b546f8468f8dda378a0f5c4291a2a33cc32e8d0b03d619060268ce283d7176c22785b50e023cac92d84691016202486b807304ea18f42e58d0d006a435c10190a1085e07ac20d86fd0d1e2f3c320873298831bb43a74a318dda3052471c45d005217ea458c08327b6459a214c90b1a2a013421488b10dc2175a458cdb308d6003c6d9804d1a4a36d413d85bd1b56153c24183af073a0a4c38086ff165622c455e846f0ce616b43658c41227a46546a58a2f18f5) (ReplayFast.packedGroup 6 0x192406581dc91531584454404b80963e7a06bc1e507e6035a4b4c38312d127f635691b2938b1c7c76249878d5a23aa4bbc08304ad201e0a5880692df31747cf496d82ce47324b4c617253d25762b39272926f4324285490b87aa4faa06dc2c901b5063e0c78e58920f23c47b382791ef923c613f827d1ebd23ae16a933091cf0d4c9eb47158ca61c52471c0a1013e2922217c2c3085e0af20f9c2c303e6140a465c011000e02e23c5c78b03b123265f890d91b6d22fe1ea82cb19ca349a45cc3f3233d12562518494916730f42528d9091631464455c4ad0ae5229e165908e914303fc205489d8ad639c232bc6b70cae50b2007c3f3001d226638f853d26e5225e8318fe108dd224e25d816b0a1121ee00c80130c79211e0a58f409043372c005928c903f1c647ac481b8ac61c9c1f58710902b3d743e4470d8ace1c32007c565233e003c0f2480787aa32640ec428da852443a144c289051a0eca156d361055902a617480a88faf1b040b38fe68f53023c01f800e8f2b418c3c1c395039d1d3e2d1836305ae16942cc8410850b22d414245ff8d76201a027c04f0bfd1cee03390ca8e6747d489c92d48da31aec87a46c98e523612347c6fd07ee41fa333c0c7093e085a330d2f10a6e44c2007c00f20c911b6007846c8c83003ca18463d801e49e20fac00f03e918b60078ca88c0f003c67e4603801e46aa2f7c00f22290576007815c8b97003c9c945bd801e4ea22dcc00f225d16b600789368b43003c6954503801e332227dc00f1945130e0078c92891b003c6674393801e0e4a241c00f0c5911be007887a8683003c1a0446b801e211a217c00f27a1109600787d68843003c9a54411801e2d0a199c00f130d0ca60078a3e8647003c5834171801e05c2183c00f2771048e007812285d7003c8e442cf801e4522153c00f0b5900860078020844f16dc8dc41eba192168c23340efa192432c2d1850109f60cc421d8ead0012119c26740e98ace1ae438640bf8bba367a03dc03b1c25012e67c8e54803713540d190e88003012c68a86d300f602fc000801b084a012c2fe804d073a0e941d5834704aa03a467380ef00b647741888c9719c633bc8e08d1081df177c0268411259203bc22e8d971ec637c42db8d3281df01342fe825507560e941a382a7180903a62128ce71a2a00040268425003617f412a83ab074a0d1c02683af073a33bc6758d110646199433582bf0526241a03dc001003610940258d150dbe07ac3698ce719de31b468885df00ae204c03d40bf884a0b3a039c03d0871012e02591a3009a153c2a2854b242a003c000801b009601cc05f81f1009a1c0437f839d0a8a1bf41d5854b0b6e03a42e8921f0b5a0c442ec85f70c0a141440590d701de2b545c28b81040608cc0188b6f0d5a32da077c00100e603a490f8d9305d2329a074c00f00360004025807303e217f438086ff01d217344bb85ac81d3375400080ef009a0eac1ce80010626006c05f85fd0dee1a940748421162d03a637e80bf170a345413d872b16ee0f5c6a1934880e7012c11380bf0036000468a82eb0c8233cc6c985b725a6377418380350b6e1bfc85090d7085e01cc10184c105ca1a8c2e580e91ba90c1e40593c70d92377a175d1a3009502fe025801b05d63454000801b009602fc113d1a31b9902fe05f868d009a16cc22f8459234634a40778c0d1b92029c6ea86651bb2176c87c880b21ae07fc074c27b1ae902fe0f880bf1b36364c6d08453060e17446c740bf81d202fc0f8822708b2114c199832908d611bc1838c65198511be2e885cb1b6911ae6f788e71b790cce22981f106660c1c40f85d10bde383a199c00f0e021bfc6618ddd1bb2174489e4329809a176c8d18cc31bba34a490f8ca721f2436c88d42279bfa089c175d1a31985089e007804d1a5a16dc0f887010dfe174490f85ad195a176493240e983e2117c22b8dfd1b9a23ac6d740bf83e230546108453181a23ac604404b803617f40008d15009a0ebc1ce83ab0652096419980bf01d2089c025846b17f6305461084531812174490f866b105a0c445f78c1917ce0a64175446b809a0ebc2a7839d0a8a0eac2a5845f08ae34b46fe8daf0ba2487c335882d062232b46fb82990e9e0bae174827f156d089e6cd845f180903a65ff845f1aad012e02683ab073a1a3418985fd04b20e940748bfb05d6012c606844b068a2fcc1908ad081d301341d5839d0d1a0c4c22f8d2d1b9a00a4113929901d21dfc22587d3238e3342199c01b0bfa0004026832904b22be2194c01b0bfa000468a804d073a0e941d58255059e0ca4187831119ee338c6738cef192e112c174834721e23442194c3a507560d1402685fd04aa0ebc1ce8cf719fe32ec6758ce719de232c3358321052216e455c42cf8002013400d85fd04aa2be2114c35323c5089e6cd82eb1bf903be6ee82eb1b2503a61d583a5068e366c6ab90f11bfd012e6128c05074a0eac5ff834721e1006e6818d1500361ba437f8d15000203a436e804d0e020ebc1ce854b059e08a42e385c509b60a4c0258d7b1b120ccc6008d71098611545bf404b809a012c11380ef1a5a349422a8af8844f089c57c40ef81de09ec6fb8db51c1a115496940ef957a2adc1758dbd08aa37f2025c04d180a2fec077804b184108a637f8701059e1b44074804d075e0e741d283ab0cc2)) (q (ReplayFast.packedGroup 6 0x4a8c7b980291ed2012486992af00d6130479c818501fa214448b8f8f0e8e09343af81191ac107b62c58589102e208a0d6d1bf1f5103366308f8e811b00a47c04055833e3c7201ac52f0e7500a60148e611f5247947de85df0b6e00d461f8eee806b00a47308fa9006a3e6c8f2803d00c207dc10f8d59089a095201ac055006a3ec202ac0551dde3ea404692c91f85023602a8eef005239842f1808d05a23ac492e8c591f7902367d480291cc2018422781ac806b01547778035005239847d4929b240e3ef47e1808d0fe61dfc86b87d310162c2c8f78f3908a64a147db408d84ea09ec13c8fc11d6211fc8ca40559f5200a4730806103ee087c02b80551d6200dc9038fc321a63ef404680cd1f6d06b68698fbc80ab015c0148e611f524b5c3bf87d3234a013e9038fc2805301547de804f1f3600a47d481ed01ca06b202ac04f1f36170c01480530bbe115c51c904b0bf63f047e1865f1f61013e0298fa9009e3ef402a91a523ea3f0c9648eee80ab00a43c690d72572313c75891bb1f81013e014805300aa089c777829f009e1d1c3a290d70fa6313c1128fc10b0e46ec9458eb0844f4a6c7d440559f5201540f6d29b1ddd01560f68fb708b601547d841ed9f5217ac01490d11e7221443778f8e835b0a7c3c38c4f1f8206b47de865b0cd23f0c7d8845103d906b62ef8457044e06b2630c6ef1f6d1e1e029877f0f0e1f4c3a491a523ea013c7e18fbd08a2198c7d840559f524a6c77791e5255630e4758827900aa198c7e14c59a3ca3ea20f6c1ed2272191a62ac193031a3c743d48f3898a31ad416f8348989b18448f34c49812211d48824479837a159c25984791259008e37a80230df5311625791708f071e0c0f04c41887610f423984cb0aa530ee015845523d120de005800702f9105e20b824b106d30de38c8a0c9867075c5814c3195fa157c51d4c2b8c9e43ca612c71d0a7635441b786bb0c96193c30186f48b730d8c2dc4289809a0a22347c56b0d1d216e1da885a87830f0471d42e78e420b9a610c44f198d307602991ec92db0d5490945db8bb643e2449c36f12d921ee2b488928e2b0fd438a4781801621ea2ffc3630f0112361d0848c8b931c7c2ff407b8b9201ea31ac635185518be1ec862e8b4302bc2d04c199fc2331219dc7d106750c7e1c4831e88230fb42084c17988e375a2dcc3ed0b712b8e10f8ae292933ab44a44c15876a47da608c3b52595303e2e29362981b0f84618448386c6120a152c3d9054930261f090688b2b14ec2ca4c05980e500a4afc04d12bd30061bd93d297ff0f6c6e14bfd86de4a72246c3af09190e4e38e839297e712845bfc5250ae52cde16f868a8f374c44682456f82562fe20ebc5590aaa28eca0b8aff0ade1e6c53f896503ae2c141f18b3713c204ac45d8bf917e62bc259bc79b14fe075c59b8b0483af2dfc580879b14fe25942b7855515fe505c2ac8a3b17fa278428d8bff0e4212940eb4bff93c229fc57883d52842301c82e8adb0f923d625fececd02562bc45fc83d517e72b0c1db8d8096ff2dfc5788bf3160a2fee1f5872105892fce2ac8a3b0aaa2bfc5bf8af1117627843cd8a7f166f25942b783e3166e4e8a5f7c4a5170b484406390c09703031c10b4b7f8f3629fc1ea8965094a2dde06390c118792d2e8d182c08f371e6c4b24b439a3e4e3259bc52515f11e6e2b794170ab228ec3cd8b0516862cdc5784b43a0a22b0c8338e8115992cde3cd8b050ade155457f94170ab228ec59b83d71686102468283b515862ff456d4b438f362c142b7855515fe1f243e888350f8e1e4435284a50ae6144457c85250a3227848f08b008f371c743cd4b3785960b345668ac3156b09a4613449387a6124c97587e30716303a3cdc559147615bc0608d650c7e2b3425280c909261f8c3a1925115e20f4c16584090f1f0e2c975456f8ade1e6c578456f8ade15c438b855515fe505c2ac8a3b11760f144f0896524a229fc59b8adb0f1e30d45fe8acd01322b0c1648ab4966f4c54573911102920d543bb876718de2be20ebc8bb13c2075c9288a7e83af0fac1628b0102962cdc57390f30c7e031c249883b03ad2cde1f582c516020f6c60184190ef21a9439f870f0c7e031c249479ba82e156451d879b20a22b0a3cdc56d23060fec38b855515fe227c2ac8a3b076e2d0c3cd8b4b06f62cdc580832d01d21a6434e864f0c960a9a5a5c3fb180e0e123cdc56d23061c5c5a18ae707a215bc2aa8aff282e156451d8b4b13c20d5c6038adb0f361fac4b2479b85aa0f443e487cb20ba4dac3cd8acd0ec229fa5a5c53b02562fe45618b4315ce2d2c56d8b6f9b6e22d45f84b4b86a63e2259bcaf115ce0f4456d8b3707092d0e35d8d5108ee10b431f8a7f1d362b3259bc35106de2b9c4b282d5059a0ad458387cb14fe4dac6b28acc965f1cbc9284b2b8e5e49b2517ca2f27992c5e9028faa91fb23f475b8eed05423b6a585c059234a3f0c8cd8fba960f0f5462d8c0285eb0d4c16a82f495ab0b2c55a4ac9897e4b9a55ec4cb09e12ae632f82c0956b349c0628770950b0dbc8ff4a818e3a16a20b9c173279129262b0937c86330c643738310947f158c9c34a2f8f92417441a8a2e900b1ca440249078e521bea478c9071d5e23c4753827b1d5128c61638402945f0c948ba937493ff02740e3427f9e423a8c13f8f2283bb) (q (ReplayFast.packedGroup 6 0x181480d47458886432c2cc8007087519ee21d86968c8f1c8c221930f0c8d181e303935b0cf51c4e28e81428cf719ec30387450e52161424c871310b91d1630383d722e2126442c873396ee2232389c8910dcb0f545bb400f87961034055840b015e003a33dc6070e5231a232dc3d307aa21fa323c64f1e5119068d68c19188e4412315c86511f6050c446461b8e5216fa303c5370ab623d2302c03d0c07018404145fd91aa2314065897b25fa23ca0a1c5bd028650822fdc14d182917be1e5840d09ee102a2f1c6250cdd177e16b8c808bb3157447a45cb91222cbc43c45c38e5e49a22dfc5650b0516f60a584ea8b7715a499444938192129424945b9a1fe1f222dbc39303d116d614189ac8b631da407d45ad84d20e5c16e8293210a010401045a1a072115c80c4593840a26722c6c067217d162e2b2846b03c911ee23d8eac8b1318ec84c458789ce3d0a294c0ab039d14360228d608a071c8443b42ef8e3e3ca2127c53d18d1080e1778cd9040501661278b1e801b003402c4049801a0122280c00d184913de00687a8801f003400744f5801a1d3a279c00d112d138e00684f488db00342364483801a19020fac00d03e912060068c4288ff0034303446f801a180a235c00d0bdd0576006815c889b00342e54425801a16f2210c00d0b71105e00685ac882300342d04393801a140a1a0c00d07250cde0068482866700342374329801a0d02191c00d08d50c860068420860f003420842eb801a0cca168c00d06510a9e0068322854300342c64171801a05c214fc00d060d048e006812285130034212424d801a0baa10cc00d0ff507c600682a68043003401041ef8512086200ac649193d003644f81f1001a00540f789690c2e25da11cc6690525089e2b288a30a7219b42bf4225a222417c8264221876a2c1a0d6c3a30a8e1c4a08cc5610a62201207ed04d029233c2077c1531da503360a58d7e811b13c42a940878aca007e257801e80ef12cc295850880eb08244ca40598246441a02bc719135d015633b861b0cf1013e39492fc8093034406780210bde2122019c6170057096c01d8254805300ac7de80291f363ea402485b5102600ac7de80291f3600cc22b8e611f5203bc7b48f81240e114c7db804f09ee3ce458587fd1ee5013e0158fbd00523e6c01984571cc248747d44033806639840148f9b00563ef419b80291f3600ac7de85b50c0a3ea4024c02b1f7a177c02440339f5201247d48f81009e00cc777404f80523e6c0158fbd0b6a015c825804e806701840468f691f0200ec0158fbd00523e6c2da92c91f86412c8f7805910163ce485092851f6e00cc02a8082806b069c410402b80563164730402b80563e3c0148f9b02323dcc03a80771e3a064c0298c3b006901de0158f8f02323dcc95380fc80eb0334015c1191ee6014c0148f9b005603bc7b4808700ea1e343c990a10e9225ac03b8fb7030606440c58f1d1e7203fc3c48fc50b7e0882043c0291f3600ac08c8f7308aa3ea47db91bf2536021c79c407582323dcc02980291f3600ac03a87db0e9625ac03b8fb7031606b479c40879f022144777407582323dcc03a8fc10cb63f0c3238f8080eb00a47cd802b0b764aa427140358dca3f12014c035008e021c73080751f7a00a49148f7280533e04112803500ea3ef48da8fb7010e3984113830f18ba142c79c80291ed24a9c5718f8e844f01d47de80871cc2093c07e4225810e39848f280751f79021e03a8fbd010e3ce49508fa8810f3ea401a80751f7a46d40438f69254e01bc0a281b91f6e3e3c0cb85c7008e434c9519235243e10f40098f731f8a130411c82e5115a414409c408780ea3ef47d492a3010d07de023923480eb04647b9803500ea135495780fd811a3da203ac07506a217f401a921f0ded01d601a921f1f8a16cc7c780ef1ed207bc957807509821354125823f1f6e3e047308f7308be014c962904b1012203c4088fc30fa61fc43a491f5183a3bbc75892c90f52315462e852881df02340fb4087811a3dca03ac5d5098d00d601a8f808093468c7b940359f5208940778f690baa01d477780fd1f7a3c746878d11259214347e182271f6200d47db8459243a3edc26084e50966105c7c78195219a43ba01ac5d5088e17e47b9850d0bb2016c02480350e76021c27284f704963ce43b18f8e844f175428690d900b601246ac84730496020c90e8035036a140425984cf09bd08960778f6900ea3bbc07e8fbd1e3a343c6888e61004e08947d4822708ba117c86c8fb11f6e11cc277873a844f3dcc7308fbd2326089c2f88fc2844f177c02980490542412c31585b11d623f04240828f22c908967d480750cf63bba077c0751dde00a47b9867b1f5101d603a8f69005207da03ac0c301fa3ef478e8075004e398411380ee80eb01d47308225044f09042c98fa8844b01d473080c301fa3ef4077cf73053e47d43e988091f5203f47de8f730bbe17546878d11088e01842f88fc30582089411386010bb616cc7e080ef1f89089e7c78f7301fa3ef478e8f390696061c190882913e23f1489481b4844b092ca0240758baa012407e8fbd1e3a343c6888225032206140c98f8f1e723edc1138f7323ea1e4c3a480751f6231047d484f325b5089e9598fa8844b1ccc0fbcf730233468c7d440fd9e3a089c7778f811f524794730802701ca) (ReplayFast.packedGroup 6 0x2d9c3f8c0c50596348a06dcbdf01b63a043f447df8e564caa06dc7df1d7a03643f88db913561fcc06d8559149d1fce2ac8a448fe3156451447df94362f845568b67003a1fa41e2871701164c541a8817b0fbd1fa62ac8a708fbf2c0455683c526322eac0a489ab16ce03141bf80d91da91f761bf8b008bb348bc84e81bd0dfa158c885881b0e4e475c9b98c490bb24db42a947db87e622e40f2815707251f160e7840b007e1ea2098c3c9039e497c09887a9190e305c91147a987de162c047919e8b5b0c842d64795878a4c123c9c6b71e51164e30b85930df11e3688780cb0c924c6a3c4d37f22211e1e29b88048ed31cb499545e5895e1792082c1050ed11dfe1eb83b7261a0b1c82a476d8e4a49423b4c06902f91d8e17582c28e7b032c06c8ef086bf0b5c1af90808e6709a41f690790faa31d47728237064117d63978c82871b17d41c6465b897207c2225c14512b90d76350835c871b42bc2258067071916f623786f30c22298c0f841438b7a15640a145d58a760dec5f88db70d42175437a86fb0652232430b864b0c6a22d22ddc6bd0d6607c228fc26f08d513ce1b4916886cf0ee40a9878a82870d9c0a1890489d70fa42b487691a2511869da80ad092e0574275433380fe353403e802085d30d6448541c9839204cc17484f70666019c2dd41e98ad205c40f4414390ea11840a188f50a3e23a224bc0ad01620082230c14308c2242427988651176237424b873289e7146c32d446182861184279873391f6146447444f391d21494432841b839a0e549d342e98ad212cc0de81e320c61e540b883a523e5050e0a188fb10ea0ba43b185bd0836118644683e30e66216220dc56909e61cf2174c2e90ec616f446e88650e32106c47484a10ae61fe43e2846110b10ba617487170eda4c7446e42e985d216f23bec3e327451db63b185bd0e320ba643a814311f61db439e852f065a24b460390b51e323ee445688d31eca1b841748f888edb04ac39e476989ee07923b1c1431212196e32d88fb17f6237232dc8fb092f1ae42b3871d270603a42d488c70cb618fc44680cb092e20ec0ed475f8d722a023a5c4bb02d6048491544918c9e03a20a1c87502860d9c47785571209050e0a1849103a61d2c45d85bd10b223741ea8733894a1cca248c74b117616f4446885911ba07349da938d072e02b408f815d235a123c25289090922213446345fd825607349da85fc8e9716f439ec55511e9181616683d51afa34122fed38d072e02b408f815d00420e5429d84eb9b0e0782247c3f307260782236c2cd0441050e0a1886483b30f1498c414390ea16f40a1848f08da237447a814b028a076444691ad092107660a5888d029a076446b885909d61c7448483d71eb21f443e384a50ae513ae20d847712120f5c7ac87cf0f8a118447444918e322422236c3c5081611b41e2803f039d11b60a2814b0bfa0534236922d111911b606184eb08da214c25284910ae513ae0a2801300ce0194275813f1cd62352275c41b09d517f638b860489d73e4c26a8f9e8287050c43a85fd0e2e13ac302d251111913ae2fe848f0b7a21d40a184ea863f0c7c19744eb8e2e13ac3f687b911ba1c6447a888d1212301c2b582ff0b52234c3ee88d68bfb16f4275873d0fee15cc252885883b3301c469414389d61fb43b6877d028621d40ec83cf11ba48bc085819b06a24b0a2e5c123039513ce1e283e909e516f61b3890489d300f49a044918fbe1242247c3670aaa24121b3c75f0e9617f4302876306ce23fc439876910360fac3bf436789d21d8c30285fd0b7a1d7c24788790b960f1442e80c712f6080446c814b06ce21a2247c4e90b7a123c3af477f8db64d72274c6050bfa13a428887690a2a4dcc47647698c0a17f43a5937311fd1d8e2ae84e8891f442c247881a8c0b13a42ae86048c5712bc8af460589d2156c477875f0bfa16f425788750bca4144641888d116e216446383e3018e0b24324826125d517f6396875e8b7b23a42518858891f18fc352848e89d3181427488db0a6e13a430285bd26b62382274c5bd11ea24242b192f4891f123c3f484e88bb315d4917909d037a1bf48858c49099916f63af85d90e5a16f42b28b2f25e221c22dec7630bb21cb42de8885111221ac60383c51176220498a885f110614740a683dd130e427c27545bd8e5a16f48af84990c560f1445d9377262a17f2315c4af0c5516f62ec872d0ed216f49ca88708b7b1d8c3bf814b07c61cb41e28585262a144429b85bd11aa1fb439e86ad0f7220e438589870c92234465988c48eff1cb49ca88628ed312641f18b7710b11d8e39685d90e9621cc4798b2f0a6e222c2c283e309322ddc42a45fd87ce17f22ecc75f0bb21cb429b92f10aca22342c2849910b20f8c399424f8e52093a3a5c5310e961d7e30288dc8e9f118c0f8474b8e5a1d1e2b085808c5721d42af88ee88f31bf423c938c80ef158403b4607886a1372302c60711de021c30285310c0a144429e862a8dcb010c40046058c0a1ca437284af0b091c4e273886c8dcb181c42788610c0e2394394824f0e8e221a302c6050c0e159440288ee8c0b181c302884b109e210c40285610e262152302c6070c0a311447246058306181c03884a30dca221c25788050c0a158428e888a8c0b106c30247498002154a3a3c3d509462dda302ce8f204a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c0138b3b01fa26ac5de805317c21c641eb8d050f924174086811f187a2ab208fc55717a6156453883f30aaa047c5ec410d977a2f8438c906716cd014e4d58027167603f402987e9021a2ab41ea86050e2e10b435d86b70d622eac61e88b320ba02843e48bd30fd60a7c1a9865517222c0419481290b1d043624193b51045014e3f4802716762d9c13083d3135603f43ab8aad0c0a031469387170eea1de482e87990f3e1f2415787eb0c7e35445d5835317222c0409483c90c2e074404c8ad5271612642f1402781fa4c9c3cd80fd13562ef439c8be1004e2d9c0298a71049e2ab42ec8bd3095e18ec2f787170cf2185c5804053956a003c2068bd3155a02641ff402797c20f5c47c8183049e2ab40628c730eea1de482e875b0eb21e7c3e487c314e20ee42af840317a612bc31d853d100a4d0c04c85e9114e437460680f3038e128c13380531066043401381428f871034828809921362f4a39cc7390f351d363a688228f372f7c3f48bdf0aae41445e9475781fa0fdc2b58d01235a1c7423b8711172205145d586a518291d3682887e88e83232c8a54739913203f2393c48f0a82046c91343338c260ccc9de446187964f8a08fc53b039a04ac9c68397023e1182209c381082517961e2858987024512266c7390f850c2632983f504d2131493d41318c2219c207ec9ab01b603f409884af06122ef41668b3b16020ff631d872921790c2650d830916ce28fc5f084af0bea1cbc2f28a71155a48443ba875b196616245c88b3b02220ef44ff4309895e0b2c1648bbd16762c04397863b217904c64d580db14360c242668bbd147e2f841eb83fd155a031c0988c3c8bdf28fc5f083d71afa102468283b916762ad453844cd9356036c50d830901fa28fc2f28be1155a031c098921086132d9c50d89ab07fa2ab4062830901b6476407e43fd81fa036c1fe84af0b7d0ff639480da86132f8463981318ef21d644288bca81fb286c06d89ab17a603f43938bbd02620b3420082cb07fa2cec5b38b01147e2f8442c8aad018e48443bc87770e7e1ecc949863f0e0a4bbc5d58149061223ac10f8d3b172104c650d89ab0e4e2ef45e98131155a0f5424f80c70e9a01c45e5431f863e0754352877920ba3ca43cf87c90c7e20a218fc3d506ae05240ea87790eee41743cf87b30f920c7a098cbd3109213341f980db0aca286c4d58727177a03f438b8bd3001e31a42df88b903ca2cec09885110932030c0a280a1172203dc1ac87570ece31bc5e544cd97a621245b38a1b135603f438b8bd301b613345f08bcb01924da44dc8850899b31a42b281bf0dfa0fdc92291ad0bde317c68f81310012006404a81cb099a04fa393c0fd0e2e1f7404545d9813e0ffe24f80c70ee1089663987790e7e4da207eca1b01b626ac2ec8bbd0e4e2ab407e82cd05962cec5b38b01147e2f849808813175605ec1da83ff02921ca45c883791e8903f62ec8bbd0e4e2ab41ea8a1b1356036c07e8a3f17c208943cd8b3a844b286c112881081fb2ab45b380fd003a2f8207ec0c50e820f5407e4727935617645de8bd301b61c9c42cc2cd05962cec5b3800f10911c9e5e987271093157c53847418b922eaa393c9ab01b6286c5e985d9177a1c9c5b3800f11722cec09880c301422e4424f83590e811c9e393880f17c11c9e2af8a7107a649148d685ef16760284682932d0f9d17665e988490bb22f8406d89ab0e4e0f9c2fa8a71013e2162393caad003a2d9a2eccaad01b626ac2ec8a7110ba28fc06d8727155a286c4d58b67018a0b2459d8b010786492406c8bab02f64fa242ec85d147e2d9a42ec09f2136031486287549093286c06d8b2f109229c242cc72f0b8602f4759485580e2128c07a48538dfe43b2428c0711b59050e0a190c28f87050c3e148038286200a39cc1430e71213e135846a8f8b0f2c3e2484d8b1a19da425c3c3263121262b2872d07824bc409e8f1f0222044c5c5458999660f9c1e1863b04d21624940914d0cf11a461f981bf0c760f1c134869124f631d477280b305d634dc0f94843864a210696c80f48ee31dc41924839a57644240e547fb87921f1206dc0db17bd11fe69783c905ae0d8c9a391610f0211fc3c7c39322f90b4e05a8da881b7036c4d587e905a62ef450d87fb17c21e3c3fd8be109261d845b344938596124c31f87528f1f15ac5de8a1b0e2e03042d493830c7e1aec5b38bab07a60b2c25280c906ae16e43c784029053210415747fb90422d9c25287fb16762ad4411c55717a51fee1eb8719059a34143e887c70ff615ca410c719065d205e30b90ea85a70b4c5ef480fa6d21f8498647fb8a4a2f2a3f9d2170bee08ac36342d385a6036a197c4a510990a8e07d82a301e90b4e1f487e9078a455458040db81b62f7a0edcd7d1eb106b61ab8c6281b7036c4d587f3155a2ef440786fd07aa286c0d68605167609a474c80c303b641743e48f590ff62e4420383c706a20d5c2718baa835b194c1fa86fd07aa1c5c0d6842d0d4a354461e8bab0eee41741ab81490f121ecc3e4832f17221fac16990751675203e55680db13561fcc5f08bbd0e32286c4078b3b0ff6204e214881197564c04580480f977a1c641ea8a1b076e0b342148d0517561f2482e8835064a4dd4061863f27362c023f9c7f317791fee1dc83b514e22e4482887f9980e4ff23f9caad1356) (ReplayFast.packedGroup 6 0x22c406d15b12c91f763248954841f00ec107442385be07c2107c0390846083a3ecc8610de51bde17187dc8b5b11bc37b450ba1b221f414944c78866137220ec235083a000c1d944b9800a00b4253c6250fb1107616f82370b590a5e967825a847312cc1368239010509b601e803909b908e602e8061265108261978ab281a7082412b408b80f2065499580d3032a01e420e80d30a6a14b40ca84c700f22fec1e1856d01160dd41bf86e70db609b404482750ada278411c84b108d218ec09e8af9013601c47198e391c6e38d440680be8473022433b86790be218ec75684a710c62be2069c079032a034c04541c9818e032454840d380f20e041bf8375032a0f0c98a856d0112034c308860b0db20a5c20a81c901b20e846b082390d250a5e1e181bf0ad20fa425c88ff0a11034e1c0837f01120dd41e1931517f609b435e888b0de212cc06984b10c7645648c840d38d7a19dc2f88cdf0a1615a4069869284db21a4258863b0ce219642cd826d052e0a4c059821a9213453414b49058b7611bc37a48ffa542141247dc18b1c5d23e6032805b04b50656395807882ff05fc7178e51032a396247ac2692112021401d8de091e7070486748ef919637e2476c557142921a633b80550cb1131e03c872b011601e4395931d06fe219c5fd932b11da18ec5fc8c2705a6131c13692a70b3221a2476c0d9011215b4344c4b10d2505d611a81752399025e01081fb012d16e62ab8b5e897312e43448d5d03e107260039199126d01e62dc80790392015c45290511352157449e41c98b7201e438b80570ace4e0c76286b90392260446d894e8c27184c99d48e9877a29822dcc5b9116e41442dc8f7091cb0b54088934c91c3185c1c1933a8b7301e438c85b9116641442dc80790e32216246cc3d511b9164e1bc85928b7301e438b85b920a2229453745b981d2192c31f82c5079e1ae476284910d8a159c9c185b91fd207c41908611283a229446845b991b216e425580c708552376165908a8b7312ac54b8a9f151e0ed41a980c9059616e420148d9974a2d7c5548b891aee0b2c46c48db819610aa46cc3b518b5235e259852d249d235606380c91515234e34f86110df5205e1bc881691a310dc2e8894880d712cc282806b2341231e1658f0a918b12cc29693b6911b12844d0461f8942261203cc079282a129444680790c3e22944598559170a28aa45bc55914c122ce2ac8a74914b14b425985670d72257438e870d20f6141244fc5090a0a0594902485f8a5a217c9e4461f911a12cc2968569037e01e444f83f320c621742828a6b0c3e217a44fc0790a5a12cc2b481bf000229ac30f855308ca317c1ca83a110be4f240b8843501664eec26e485f8a5a1af442f48978c16198c6474891a55e0a52446c07914dd222e2d285990d7a1a8c37848899f263e8422b8e54828f051c49c892102222622442d2af26820a6238ac3cb004207ec9f041c9893a269203cc8850392159c35c871d0e2a3b1482880d91de215b4258807909423eca443c3cb081522160e4856d081a02d425284b10e3a3eca441c09508cd2206102905690ff0b2c56647d78fae468c44941c98392414444a487983f60a5a2efc3630bbd21de1e581bd07663574134865890eb07ec2064873925a4cdc19642118422333468d48718aaa26a2435cab501b121a632c8670903f0f5c40f486588c6122217dc04d05f5218e8138c21202516de1f985b68b43168474648618b321a8a30fc61f0c69217e259846f0b7610cc26d420784d2081a42ed1a325924242129c36d04a5006600c84bb25cd081e1e5820684530ed4114415b82ca056a0fdc0ab03f5072682881c910b3155c5eb41c990ba072482888591022301c1f18557142a2e249888f5890bb41441e581cd27f921668288f708a930d4c1da85488393072482893f0909315545c74829a09a2dd2411c083251a016c0f1481387423f84167416b8ad20fcc83181e502d60e4a0e4c1c9102341449fe4595896616523f9c6531955056e0ad80208fd3056c08d81b48fbb0b3c1d941c9879614b420681c908151f56055840c8f87203c505405780ae266a3cdc53508c24eac0b08fe710f6019c010808f0819141e28392e90a111e6611782568ee3004c003813e8a070ca432785028eaf349c0628b2489b300e426c474d84560dac983473981420ffa082c10505791336194942c85031e641da83d304c20a049b541fb815e00820fcc1f903f61332387d17d08d51a163428107097d03f61b1927e804f03f4993802701fa26ac5de82cd05962cec5b38b0104d21c3c51f8be107ae1ce498b83ed25de0dac2f0822b155a18fc06187d5064a1c5c3bd883d0a7a185c6ed4739947e14f439486170706099c90186f90512302c53886c9095e157c5e9470f97be2ef401389ab059a1d3459d45ef914a194c1fa86170e3a304c38786b10641178e1f6935e8bb3185c1c192030df61fcc37c44838bee1b1a1fec4af07f9099e116807d2671047e30b8383256104361f9826907961184029848f07260574838906280a7046c205402781fa014c9928053004e2cec07e89ab177a047c556810d17c2099c538809d018e1dc42518bca84cf0f5459d9073172200545b3921120ba1f2468287eb0e2e0d441a9853d17562c0430b822b0287485c37d411f80a6093c07e410d81fa2264029c0fd264e)) (q (ReplayFast.packedGroup 6 0x2492215c7930c2e1ca446d89fb122a158c391849f1aee031c21587790d621cfc19092472525236e0e987f103a61ca449385630b92243c48c891d0936236a3c9ca21128e272a1ffca1d0f2628541ff8a0c96130e641378c8a87ff27b41ff82cd12492b8e29886ad004d0ffe4f0892501421ca457183ff139615941f9803325fa3aa460b81e4960f4f64a1c473b8e76110a4fec2d513f92b8e51f8a208f2728544fc879315c6279c507937112352b8e3c989ed124a0b1c130910114411e4e3c98a1491b7236c4bd86b9004d1e4e50689f9128e1e4a56ac0c921591e4e4f683d3058e24944e58a11014203142548ed08e471c8c3278792938b1ab4473498798524d221b3c35306cd0a6695b829892734b040f9473b8e761f923fccc4b1cf91f962f88b4a8c83026404f840d1379030638f80c1138a19022f0ca1b144237ac504417582ea1784167871711ee030400686418ad60fdc37e86408bc3155c53585e10ff22e222f0c557059e1f945548175174a00345e985e120ba1f243bb87b30a3629ac38b88f717fe13e41aa86a5021610b44438bb716be17fc5994175801a155c16787e517a61c5c47b856d08ee0ec487986bb15522e24329864f0c962b8c3bb8767127205d408a8bd10e2e16f41b68afc92730d645db47e591ee3af453545e1a84224e2167c7e50bc223dc2ab800d0ada036c28d8987174a2b544d28bb7094a15cc3ff874319d22bf41678761106234ea56ac56d001a036c2ab85e1130e2e940a6851b02f63dc479d8f3106ae1bb479649878fca3a7c47b47e5801a178447b855715aa261c5c480270a362e940a68bb704521f243f284ed0d4a2a0256aca6b11ee1db44c342038b82080a4c3c5e1001a05ec47b855717a62e2454d898715aa3dc254dc14d02962a6a56ac85b27e1261e3908f3a8bc32b544c385e095c75084a0486ae94cf50645be81788bc3155c00685e117a64fc47b8885b171117862f088f68227044c529811514cd044e0888113170d2b5691e88f6930f23dc006856d07631c741d849178a36084a47bc55717ae00342ab8bd30a364ff453588f7176e1c6448b8b89108a2e94109c8cd029a084a48bc719001a155c5e9851b103e1f443e389170ae523de53593fd180e1cac9288557171200345e983c5155223dc3bb87b309c6261a548c98f013a2c82527c359076a100a521c3570bfd28c682f85ff876e0f4c51845f3a1e637942f985fe944b0f0c6f947358ab22892398c14d02962a621d8c2d707e21aec6a88363085a192c327873086270f1c0df83ef06c60b5c9a38be50626357439a82fb054e0ec2520c77b107a44ca51cc921164526e61e98f588bdf1c7432985ef1aa2359a4a3c71d0ec2315a427c8d501b235523f3c14d0296251a398c5bd0a7e03f22f0c72525c108fe11f932e8a3f1c7417f4407874e0e6418a43b1909e290a179caf100670db411580330092178428f924284ef23cc09f42138d5a1f9a0bac51b24ad05b629f8fb881fb1be41a483470c2e182c68b400d8aae003450a4079866e0ec44dc400d8aae01e452780790fe64ff40ba8557147203f400683d707a22e9a006c55701fa2f5c51c855714d62c3c0b6808b059e101c3e887c70f9e1d643e587ad0f9220d403c87910e121a9431f800d0d1a2e944d28b3317120b5417a82cd094a0bcc2b981930e6209dc07d41758aae022c51c82cf152203f69fe85571472022c03c8a6b01fa12cc29693b727e2225459982e9171105b61ac8a4081fb1b041f681bd07920d8c27a82d71fd203f40ba911d03e205b421090fb04260084189826f05f52a465d28aa908522f5a43dc3d5035900362b483f30a5a441c43d806b026600341c993ac95171f2482e8d76949f1c5c9c78a39148b1c645eb4a4186ae2dc251cc55714722eda51ec3d5076e06b251cc07907ce1cac8548a6a93ff27fc5a04a29a17a2be2511c55f1379282e2b6859693ff1c6459349dd8ca244d24e9c3c522aa25924a1c22b04b124a649480a3128524ce49980a114811076026841c93832a8c38c8ab293730d8c10b499d8cca0b024c4c52514c9261e98a8ba48a43148476149858f1a27024bbc559145501e603c85570e56456c57e497581924e824b5cbcf0a4a288249fd30d135d24be0508a2291cb109c7cb45f38be6345a471c9b313ba045c4e948cf919e027c0508a3c919f233c49745cf91c624fc0518974859f0edc59941958392065204bc2cf012d0d9e1ed836683df173c0f7430b877a239217dc30b05f5140e2d185028e9b0fb43a645d58e3a17522c5c3ef0b15138e1ee84e291d30ed447449698116009a248c71d0921254602d8e10929309a42f044f587da13d2317c3f70c5d0cee1db833a8f170f543c54411851e1042271c14d130d07ce1f981f28137060c04d4217878e138a03cc21700f2245e2508bc6893b0d5c48b4217893a01e603c8f710e32216445293fc80f316e410b80790aae4fc400e8bd6842f16e44a493fd12ba05140658216929301e49f84939941644445cc48ff8e3a1b1203ccf7100f21c6442c88ff00f33dc42ab875f16be01e4599877f17ad24de5888b4f076e33a2490c3d3058e341248bc3b923c5242e9b88b2691ff1c5c762488b961202845a9487d96522d62434cfe90d3e07c2430c25504b600ec041441d84d21072253c005094e1e820cac98301962542045c079032a) (ReplayFast.packedGroup 6 0xf84362c649108912761678a128927009c409860909261dfc43487190e2e22cc36289690a5a1272434c77f116d0a5e14b86768eff2c3c4b4898d0e321c5c484849d81d218fc74d85551671124e457849d115e21a430480db11a6124c4b4877e91a729bc457cb0f102618244578555003a2f72457cb0f0e3a03a431f8555051a12845e44869931a22da409c0db155a036c4098b0f12ed204e06d85048d8b3fa438e86b9092203a4325886903e2187e30886f0841308244a745058aaa2aaa249c5670d722574259852d092601ac28290b721a622ba304c609168d13b64f48b5687631c7436283b0842323544bc40db8422036c6e98b4681b7084406d8b56820306fc23083cb00a641ac6b9881303a20ecc2768100871b027c04e8b188057096c015928c82ef095401581768423036c1088b7b071a0dfc56d438d8422036c8b48b7a86e701949d24213894a187a108c21312360844109891b06e6036c109891b1d220dec1a0871d0c221a7c4698ca5071a46b40d181a70b1e0c5c7e588b5136d122e04c8499091526de6338ae8926b030c0f4484585920984422491b928e084e10980db0ab2374c8398a608427156406d82130e2e0f0406d87c38ab2288c53042139ba6084c4db8a0f12361f0c48d905120ce279a109cdd313f624d4109898d961e5032109c2cf004e146c1978417042626341f783631429288e2aa8c07177524d6197893492eb12944ba4a159fca4e92275d22f09d6073a4fdcdd3178503ee03884ad01f50c4e350831293eb155c5c449ef8a7e1bea083c2d9024a041c26f49e98e322db24f2c559137927260ba8a20913b05d447648298ab2291a3bfc559148e1dfc53a4095a35a055c9228e910ad61bf40df85fd113a02542a984bf09db16741a040db81b613b45a3855920e62942276c0db105213b44e4898a93b71ad453149c993920d0491e883111c22b6a4e4c9c9139b1c645cb44ed89da036c8399414926f0dec29d86a118024c8437a86fb05b64752108c56b06f60d0434f8d73042120a6414898b1052036c1fd893700ae24fe2ea8870926f036c83980db126e17545374937926e0b1c4b9493787a64fd420487c9106a24fa414c4ed05960f4c4148719163a2e5c13087530c7e211625280c925d520a61fd918705960f4c06d88c70f921e7441089c907ee15ac3a992451a3e18fc061938d0aaa45ec58d48218ab2295a276c0db09da1fb62ea85dfa0e629ba276c0db104241cc459449d8b2a29ba249c6a1220d036e06d84930e32251c5104493924a27e4249832f1441036e24e80db13165054422887081b7127491e80db0e322e5c38c923d0ab2155453a884517b9036e91e80db13922d1a06dc1750ada177c06d84ed0c1318243dcc55516c5182660385b18ab22942276d23d13b61ffc3a188c712420ee41978b41160a0b4c53a449d893a0fec4c0899309da251c02b44ed89da251c4d744ed922e25a43bf8972893b13b424e8719128e2db224ec4ed168e05d45a785710ffe1d0c49b849d14a22b34169c20505a515c64558b5a89db0f4c16588290e2e1c642b8856d16ea2e5c3af85a901b61a9428d84ec8ae327344a3857089db0d5c0a684ed0fda1d0c3dc86088ae3146c38c82cb17620d5c0a685590ae2155453a8bdd179e30d40388c6f013216c24e6c719004e1d7c2ac8a75161e24262aa8bdc90530b2c0ba8909139a1ffc3a18828939b05d448489cd13b7129433f49cd804e1d7c4e4c32f172d242616589c912121ffc3a1904d118e248457383b9164608141698a5a9213146c4558b9f06ae4134109814d0f9a1d9c5e7819b068224240eb49c98596009c4b4875f13921ffc3a1904d14712726455832f179d270e0a28c6e9157149445549bba0be5082327c71d0d763544379864b0c9e11ba4dac71d0ca619da244d181091105660ac92748917122c24384330e9d26ce1cb810893633c64788818d1c5d2616023843a924f03fc89f42999d5a0a6248fc3a1074e0dac1a247af8fca432217ad1110f5e0bd248ec3e127011cce39981f08eb74e143b24489915a4d9424442818eb60a040e34915a6c245ea489ca31221d2426085858e836304740d848db8e5e4bf2453c0c9018e270a317c9b102a626d2202c4050f921e743d8862e8183172406047698c160c8448447238c220baa1ffc653085a1adc6474225943a08941ff876916561cbc39189f51392236c50b884b140a17a435286ad142614c445386f90c2e276a46dc723114e2892391c9131656212c397919d25fa0dfc39188db137d244e6dc8a2091b7127c5c243ff844a0ffc50e48a786fe276a3c9c56525e90ffe1ff85f50e5e456c4ed855f13650ffe1ff89e913ea236c48f43ff94462cbc1ff88a70f251c8e0bd80d9121e447c76943ff87fe1c8a46dc2c911b602f416488db1b1a26ea46dcb2f0f2a272400a8a168f2727943c98984914f24949b889f887ff074c511909d0f2a065404c83ff13de27ec493849f079e0b247684793893e244a391cb2f0f2a27321b2c36523390ffe39790a8844b28741ff82250e462832399c3ed04560db415393068e47285439189cb001e288a391c925018e35dc24f90c08c8343544ea461b9482300a2b1c3c70e6508961128a148857184431c8678844b283450e83ff13c227e4112842b124a272c30d849926d21f8c3ae8641114d089621589f9044a))) (q (q (ReplayFast.packedGroup 6 0x3eac0d1858f03e906c60d8848e83eb0efc1bd83f302ae068c1c9840703ea418a105c0b704aa0dec34f869b04161b8c53582d10e360a7a12ac0b716de29ba105c6a10d3e0fcc0df86dd0e360974026830c83eb1d8c2a0941e83df1b7412a82eb056504c604f8a90816f02dc0d6813105ca066c98f85ef026902de09882e5033601e40d6813105ca066c2f7808b016d06b60ba81ef0ada04c40d682e5033609a42f7863b1102165a0f7c1ad0e2e04c4172932b033506b6167813105ca066c134863b1102075a098c131113902de05b85e1139505f617582d706c613d4183829f091a4a5a098c131086204c40f64137826e2eea098c17d0e2e0b940cd81ad180e04c40f78719121107be172819b1966288a0d6c2e5033632cc0be871703d204c61fa8653085a32c435b829f0caa04c4266417d83ea082c2ac817d05ca066c2b68297035a301c2aa8bdd076207ba0d6c3d501c606b452d935714e90a5e10581f502fa0b940cd8297180e07bc1af81d6852f1564071842914b60d7c51d420b82fa288c0be88b683eb02dc0fa8c070a0907d605b897683df1554a068b39147a2ea2082c2cf001a246c24e40d1a25a4f9205bc2e50336041405b8cb30ec21a440684125976a1c645e740b7820a02dc172819b0ec232cc2ac8c0703bd03460ba8134816f041438b82e503360494172819b016e034420b810502fa251c0f4c55903bf29d438c8a6082fb0b94659819a824b0f0409241378e322f7209acc37144102de082871705ca066c1f98ad7016e04960ba8c370ec2272205bc1050e2e0b940cd83f315ae15b405b83790ec2165a05bc1050e2e0b940cd83f30ada02dc1e484210d5e1d8409281350c2e27ba09ac8a71241049638b8ad70ada1a7c34d82eb058612344ee8596816f041438b82e503360fcc56b856d248a078483180570ad202dc0198596816f20dc62380b7224230e2082c2e503360ae4092817d001a06fc19b83c704d21a841f98105019e034409a895f052204dc43781f4826f454409b8837008607942a084e0826b0344067813510de18f209ac3c704d236ec9e18134820b06fc19b810506f2130a082c00d037e0cdc350810482fb0b940cd8691024904d61e3826907e606fc08280cf01a20e4c31682d9009a3662082c26907e6078446981051219049618a817d06c60ae4172819b0d420fcc0df813503d20e4c16c84b7024a041c0ef84e10dda1bbc000843318820cc433c41e9886a04dc85384e1106e3db209ac2e503360fcc0f082e503360ae4350817d06c60de410581e9004e1d841f98d8b04de499c0f78297026a33749ff4297816e30e44ac8967122e24420f7c2e503360ae4350817d06c60de410581e924ce1cec1f98d8b04de1d840df829d0dda1bbc0f7813527fe22d417b41ef816e3e0c7788fbf03de3acc0708f6a841710d409b90a7085d05f6172819b05721a840eb831b03d2185c01981bf0416033c06883930c7a0b6425b8125020e077c2c784e1006a00ac0008c410e3605f414b420b85ca066c1f981e105ca066c15c86a103ae0c6c0f4861700660fcc83185410416205c08384df1b96207412d420b85ca066c1f982b90d4200cc08290630a82185c01a802b178a082c03482c305d64b7c58b42f78b421e02142d41b0ff2312c6d141ef85ee0c140f782848f03243c57a41e98d420fcc0df85690a5a041c000839303d2438a1d3c6d51d710ae615c8315859e23b2105c399074e0c543e1826f075e0fcc12d820b045a4f54010471b845e183c12d44c384d2234a217c3f3106e078215cc2e503360fcc0eb8617000229bc69782b92312020a15ccd2f06f20fcc0df8bc504ba096c117822d05720c3634d830d09850ae63c0878f0c7905f634886d30dbe05f41c982b925c60a7c339417d87e607848318c470e3605f405b839925c610bc9a1490f95be2bec48b89d888ff25842ae892a88430b5c1f981bf079211fc88e842091f71b8c18b48d387e6362c0f048a78be632fc1d382db18160b0a3e1c3a707322f92241c4830df11d2e0c388fa8e370414703831489870bf4261408180be0202159c22f053e234a082c3a7020907a623281e88417034406783f3037e097412d82b3041618b2357c3f30e9634bc1c9917d03d117ce2ce85990d8d14fe453890e88d31294492419ba5fe066c0f68431980e27920f6c5551431066e24984e50c12036c0ba84690e361c5c3e187190336130460386a10a7e09d431d84310d5e052c0f6817b0be622ca0f6cf3703da3cca357c19b02ea1a8431d843114fd14fe06d860909261c6c3e1819b180e1c6429f88b3092618241e986af20ba1f242b683b10ab226da29fc56d09ca27041d8817b153e05341ab8f2d06f229fa0cdc7190a3613942b6819b0296257429f8a750aba2f7229fc3b102f614fc79849b7948e290c52d495d83361c6428d925f0216201c1ab856d0aaa2f741d88ba8833705d428d856d13822aac1d88a9f029a0d5c0cd855d1455066e92f905102162a240cd8cbd0bfd248629f86f48e37146c0ba87c307a62634357855920ba1f2449081d712ba301c414863b0e36026449e82cb12e925764ae82d314dd26362828c0712ed25e60bd87311e7525761ef86af20ba1f242aa940d12422ce248dca051bd6285a469d29703e122be27b81b889274bfc24948698c2e1bea422c6750cee204e305829e8eff) (ReplayFast.packedGroup 6 0xab429d940c855b1c5c37c930f1336036446a8f0281fb075c30b83830e2e108c2808d5107e21aec07e863f0de621c417e821f055a2a3c5ad80c71aee20ec24a42ad8596141406282ad1a4d0bf61a58347034e0bf412c4423804e075c30b83830e2e108c28885190df21a9423c8b9e8847009c211853b10e21ee41658505044215545d4442381b2009c38b86f90d4a4c3c247849108462a7c0628f028923264c473894e891f2a3c4738b4e88470d4c0648ef486c303a432584910ace184432d836081fb35443258c2b06de1aec1f893570da203f4308842288f3239c5524431876a45e2217c4b11ef1041e32b8107099910862588fde8837056c9bd8020882f2ce42908b2287ff2e745dd852114190f061cb9422852f0f0447542718e2e456c0eb421da6ae26d414b82710c2e0ffa0bbcc1f02ee303c10e80072171078686592db00ce0782203c9cd16f510161cc8c8e87834d143da43bf86ba4e321bbc1ad16f50d8635c8535113e03a210bc361042d04a61bb812885334aec14c43bb87aa100a1bdcb1310f90d7e1ea83c0866f0f142754175830605d2112c8ed04490c6e2cc8502862b18245a241ad830606b20cdc2e503350c1e0c188f6859f060c16742b98a5a241200cc1c10031080e0188202856325cc9088b4084cb24cc52c426384c63afc13e889a84c73f446d38ffc81c74c9c07141f9915e06ea0a7c2b11721038e2ab80e3029e2eda071c55701c6053c59940e381c6053c1af81f9025624b40e5804310e505764d288bf16bd038e2ab814f17a6038c1ea826303f20edc0a7815d04ca10243e4905d180614045a488bf131d0576071826303f21304381814f00461c7421686a51712239c1df40e382ba2ab40ae826303f214ec38e80e31f710ac62898b8e84cb0b344be426384c605740a7860527e1098e01382b106f507e69fe814f84c6053c1af81f908f250320fcc265029e009c0fc899a84cb098c0a7815d0fea41741328aa31336349c2b382b916ad099601387f520ba09940a782631336349c183935716ad0c1e6018b9c84cb053c19b426382ba053c4cd8aa317de2f0a0fcc4a50ae607be28c8bb482a312b4a178026829f07e40a8814f004646141dd88bf03de1f240a8814f00462c745888b2d158608a42568b230ae608ac28c8893004d07be82e8151029e05740f741f982a2053c0ae87f520ba07be6bb8a8882a325cc0a7c1ef0c0a07bc011814f1316054401386b90e3a1fcc38689810c7e3a6a0a8c3b710e214041058992829f07bc1af8023060e009c4d78871065a1f5c34683d5076e215c4c5899304520b541a987c90f961f043c59143106a1eb41318265029e0544322879125ee1aa40fc430783de0ac601189af060e0b1c446898b062a26044d0836f056214646bc430787aa34143e487d120ba20d43e3831b041322342b941ef86f61294011815d152e07bc10488a50a09082601385050a022a9454f85190a9107be011815d06be0dec54b82cd076e0c1c01385350a0a2acc104812b0966441c49683d7151e1f5c2638699115a102454f87c905aa20d43e08a7f0f22097c1c186170d4a07bc37c4307859a0edc0ae8ab307ae2a941838408879b0e5c0e843c187c60f7c5ac43bf97ae2f442808ba48777057454443b18fe6009a1bdc15d129d0d7e45b855910520d7c302893c84df09bc517435f82ba25da19bc15d15450c6e3898902852f194c4da871d052e1714266420b86a6082a17bc36f27da0fb40ac802082bb057417b831b0a760e04198431b82ba0fdc2b582f706362d0c0ae8023079a0c6c17b835f26660cdc540435fa48a057219bc3f70dfa06fc28091630ea50cc61a0871d18990c6e3b0815d85ee0574013841b14d60bdc0ae802702c305840df84b30ad2217c3188463105d057618d8331066e008c17b88bb13ea04ac29d815d1ee205f42ab8ba486bb14ec095918b09ba1a744cf433790b20cc617b85fd063715645239327282a1294a0a88b30ab229841eb80170fa21f1c2b9851914c90c564cd817d13250c362e789a6860f1f4428c93f885ef0c5453782f70aaa34241838b6316720eec3b6830c862b15540118b8e861b2ce45dd8ba906a60b1c38e8404860f1d8417b409582ae025217bc90910e20bdc19787b885ef29bc0ab93fc85b34eac9d38395190d0ace0af836f0566049c8b781ca82bb0dbc9d94157a76a0b640ab878f02b90b661f9848f03ca046c029854113650ace835815f0e4d08363b080da82fb23348298228825f129449e411d897615da083c48d0c45008e01182e5020e036c4c640e38a322a92011c0b720e60b940838609016e0dec249855914de04bc350853b2826008c08e88b701c622fca0a411d8e420d7416c8a74820f02dc1598b6f1b6e083429d86a106f604bc08e859504ce06d4464810709be060425a817c85b337ac52d42b98e3a4e0a159ca6f20e602da094caf302520f2469781d1015a125c0ad807d036d0a5e329871d0ce909be8d18e2c84ab0b345164241925e289c543420b82a61e2a0d8c063229d067e11d82c0825b069c8d6411d816e41cc1f980b706f606c4105811d036a055c12a807f02ba0e4c137858f057a1d8c120869b062d047608e812d033e123a105c0b703eb14ec53741b1816e0fcc1bd81bf04aa06c40dd81b9025a057413782fb26a906c612a80b706f6082c1df81b1088a)) (q (ReplayFast.packedGroup 6 0x364778821101962a8a0efc0ef1336015c427419580ae414407140f7813202c4056893501ed053e02b800d0116038a09bc0570aaa2aac43d8ba8826b3dc4a06856f116d041e0a98a0881df3af40778107128d03be0838bfb06361c9402b802722b6065407780d902f63bc479d853f0296053439a410780ae36e4071405784e204d402b8407016e041c4648136820f09c402b8135080e02dc08389c101b6055c0f44135826a041c02b8a97025302dc2ea8504820f041c13881290aae0ae2094c107029e009c1388057080e15b405b85350ab2077c0948596829f13941388057020e101c05b87170ab2077c1e489370bbd041e08387ed016d041e15880570e2e041c01389690fe603a4304863f04ca2c72083c10700ae27d2083c2b100ae041c2f786091a4e1de439f80c51a922e0a083c4e500ae1c5c1748609085a194c9c193570cae1a943588543053e041c6b78611091247f40a781f516e90ba61588d270ef60314138805716f62c74132833b0c7e35445ba42b1856224fc05b426585920992158c057131506568ad831b07d6194c9ab840525f504d602b87171aca036a07dc497039d033692188f910c1015e06680fb00ae04da07dc71722b603ea092c0c71082371a07dc0570e2e4c9c84383c524a24c544f08aff14fe14845734057819a0ac402b8195026a0494038852501f6009c259852d05d215a411c8e5885d304d4092852500ae01c44e080c71cb23b9c136943881f70ac406680fb032a04d417481250a4a015c038835d138200cc1ec8355029a1d6c0ce43d9973a1c645d8435d829612b45c041958562065407d83d907962ad49f380ab06ba0fc425b82670e290fc62b680cd0b2d0f660ca80fb05ca1c5c1ec8027125a0cb445685d10d320bac1748617070609746b780a70ced0f66066853b01f60b9438b84e50bb20ba606682b114150ae65228bb6856303ec7878195819a06541fd81e8832b22dc07d8717032a009c15c800d0ab228ec296837f0c2e0ac215cc02701f629ac38b852f07ce16241c083990fae0ac430886170c160ae43268c8e85631bec37c92030d3a11341684195a64e0654a0a8559025e26f428d80fb14ca0ba4158835509c605343db876b18dd0ba638b8a2b25c2031c4bd8a5a8563296c0198a3a832b15641f840fb819a065427680fb019a06541748135060e414415842e985d20f64165871901f603342b682b120a22f5c255842e87b303ec0ca83d9216a50321ecc195116d03ee0ca80cd01f613b20bac353086103ee0ca80cd13fe0ac41ff83d907a60ba41648195019a04d41ac8a4f02ea1f3c3e689c10eb21d9c09a8125095a01c42928c6f01f603e40a2809901861e0a1ffc3d90e32033442c80cd032a0ac41ff89c10bfa04de2aa813687ff0ba40ca80cd1a4e03143bc873f1a9204921ecc3d90efe0ba21ecc195019a2f0a158c0cd03d2065692680cd032a0c1c38b931d13c10656174871707b20f14158819507fe4924928931d151e27e45ad80710a4a2d3c1aa911102923f8a1ffc2b1032a2b32158d05107b106561ec83c505d2033438b83ff2492494498e819513da2c8c1aa8a8905622cb40a487770a4a1d9c637419587b20f141ff82e90e2e49248aa83cf06fe494416484170d8a033406c84a5032a3bcc1aa8a9f174201c474e441787b21c5c98e9251019a105c51043ff87b21c5c9288ac305d20b241ff801514fd105e17482c9002a272a1ffc0cd16090fc60668a7487b31c5c8ad9086865318c4191906f0b790ba6066805705d20fa44e9941485d326044a780cd111a1e344d742e7896219da135c0cb1301014e0df83cb1fc2118402986f684cb349c06283df122907d61ed8153083103f602e8178819b033407e9327128d05de14982950bae09ac021847d0171033607e80cd0e2e2032066c0fd0e2e033490c80cd01fa0c6c38b935701df1aec1b483eb05ce4c5468b9058819b03f418d83eb0e2e033432991d30732456c64740cd81fa2fec013826502ee05ec17480d903ea033407741f5818a3b4c0a585590c5d05de07e831b04ca0b9438b8381144a0f6430b8177183e19c432581f50df21bec2e9832887b3099484342e984ca25da077c0d90a7e03bc4f8426581fa0fac1e2821da2aa075a098c13104c905d61da821c81fb03f44a38174852f009c5ab8a0d173a03241ec84a5029a0a5a156c2cb0bf505d6156899b055a03f438b82e9271e10b432993570cae009c0bd86a50d6205d417eca0d0f122e720bac2e50e2e272c54c81750e620d5414f8f2d1ade0e12174c2ad05d2354431f84a516ae0a3455142e981b20ab446a80fd154628345ce83ff02923b4c452817a855b03f438b82ad124a253c0ba82e913024e3c2169357004e1a9424842e986b2244c4b9905128290ab6174935701b20ab476e840105963b7c1b68acc85d303f438b82fd0bde4e3c21680270d4a0fc44738a0905d22c8a1f8c9cb153e2a240a682cd18290bf607e80d9055a0bf404588a51dba25149f982cd082d0bf607e82ad004e05ec7698ecb13f2052c54742ad8192031c547421d86b2236207ec56d0e2e075c09680fc8287110c98785a50fb104b61fa842d0ca6195c6b786b1053e12c410e40fd83ae1c5c1c1861703de03f491e88310706185c0a1812d04b5050e1a086130c2e0b940a141ef8d7242ca07ec0fd004e075c0f786170706) (q (ReplayFast.packedGroup 6 0x41a082c00d035a01ac54b806b001a06b408281298a4a2e0a082c12307c6041407b412380d600340d6808b172d041e0358377001903de006806b035a262a035c06b094a0542035c05701ee04d4006881f0f9220d49a486a50fa21f1c06d808b060e041c09481330cfe15cc0138511096615a48d0806b02e2048c303415181ee003409a881f0fa21f1c02b888d16fe268209ac08b001a0c1c06d8ab501ee0d640c18057168226bc166819b070d041e00680f7026a207c3e887c700ae041c5f98aa4826b041c09a4133801a015c07b81df103e1f443e38871115615545e44129819e45f2083c12901b6003402b80f7076a0d649e687c910b6009c083852d04dd041e02b808b001a03dc1ac83b5279a1f443e38183020e26ba094c0f700ae00341ac83b5279a1f2482e8d7710e1041602b93a281ef065407b808b001a0c1c0de8057281a00045da8525020a2ef4259852d094215cc3fa87f720ba1d9c4cd9211154615a49db90e3173a118c1aa89c310bd04160068bb501b603dc02b896d13362e74256812905e62a8a024c3ed0456012492980b102660f3207bc15102ba022c0ec8bb101ee219c55940f7801a022c02b911120ba1fd44558bce801b05b405b8a0302da11a402b81d7020a05cc0b68a0904521f2441a93490d4a08340be896913da0b343e887c70f9e1d6482e8027001a06f406d857303da1444000921113960fcc2b480f721c601ac23285ca83af05b4506819581b60f141f3821c82e706540eb810507ae05b4106805713da005c3e487d120ba20d43e3934908d205b4106810500ae1a942b981ed0a2207a4013921102e6272a0f4c16d041a015c4588a1083af05b40ec8a0c832b036c0b68ab5044901261b680490e1e4e22082c10502db05b40ca80db00ae038c08693f082db065413880570aae07d46f58ba503ea036c02b80e32602075a077c0ab01d309a41f6885305d609a41f68853212208dc20e83210525036e2ac826b01de08241f480e902da036c02b83c5066e009c0f4896d03b24554562420983d20824108805701d203bc06d881f0fa21f1c0b6857084e3015c4b480e281d303a42ac826b82da2942104c16d16ad03a60b6820901d227e2104c20902da015c071905116b907a60b681e8842305b44c0420993f205b602b816d065e5054108826b01de05b402b83371356146c986883d0f8e0822135c21102da03bc06d8057261a20fc3a1881f133508460b68057065e0844a0a426582be4892108c16d00ae0cbc106c895032a24920b6c08b02da03bc0a8820d1166022c1838057066e414484e80270132146c5a082c912e908360a8808b02da060c07780db00ae2f0c4dc819b8fa21f1c083416d8116288407780db0116015c071896902da0ed40a888c70fa21f1c4588bce82db015c07180ef011605747a78b0482bb022c5e14137811629d2082c08b144103be0778a8f00ae041419780ef026b022c559410581de253a074c05701d103be07785b100ae03bc00e808b116503be09a810501de260409b83e300ae27e44478b5a826f04140f440ef81de16e2082c057020a25a4071816d1a4e41743fa801d020f022c02b84a512d615ca082c057020a349c82e87f5116200740458bce820b04140a88107111a04a2083c05701c62492082c4e5026a022c02b815d1176212c395817b026e155c062810510d637d40838ed6826f057442581351176066c272898b026e2fe40858925124613e44c9413780ae0b3c09b8deb1231057609a9051041a057409b420d80ae0b3c1e583df27ce026444a8d270aae03140fa877920ba4c4c3cf87f511622ecc16588bf071e1d5c1c583b510660aa20fac55701162f5a0f4c08b16d905b60ae8150826b1ee40b6813503bf022c484416d82a226040aec0570039054604589ae826f015c167808b0aae285a09ac057065d04a602b877281df015c2b780e28117022c106805701de008c1e3812907ea194c18482690c76131425390df05f607445354129826a04a4077413580ae022c304871d0e7903be045820d01162a5c0ae80ef02a20ec40458057131617bc1ea8b1d140626ec00b40ef811603bc02b860902ba04d48c38137118e1f2482e8d27152d057604580ef16f5054602b80e3026b022c410808b026904de045898a826b41444fa40fb872e03ea045c1350306251c0ae808b01de04d4474855902a229c447f88a5026d057638e8057026a060c077815d0fe61d849ab8979004d057638e8057026a060c077894703d1054602b885b145504d609a8947026a015c0718341247a1d8441888e10116421a09ac08b13ca1c7402b80e30bde03647788135029f253c0648a8e826b015c38e80e30bde03647788101818e09aa045c101011503a685a80e28117022c09a8057029e038c0748a891396253c1668359070e1f444528aa50f8e0542074c05701c603a44f686051249053e09a90510bde4fc402b83b50aae0572074c3b506b2216c3c5844b004d022e172805702da159c35c808b029e038c38e80e9058a0e5445e840b0ee245b409f8103240a143a0b6c71d00ae204407180570ada502c0b641018202251a09ac1350ebe03bc09a81010ad6266c3b0871d0ea6147c2d4863f0d4a0a5a080c3f70ad60b9437e805701c60434080413581de04d40ef871d26ae10b435281f4826b03bc02b813501c507d617e8aa283d3) (ReplayFast.packedGroup 6 0x2ea0a1c12b09664e34297826d10e61fa40da8165092d04de0068b3c826b11f495d4129801a2b02076ce6d1fbe03b475d410d821a00343cb4125801a29f208dc7370bfd0436006899912e20b1c4bf4097a64e012a03dc1fb0521012e01180270a6a292401180270096025c086826908c241441e581cd0a6a046c35e8049084a4214149809901564adc03d84b1074d01ee0068023004e056c3f481b9004212c422387fd00de01f46ac807b14fa2b9457b894b169a049208dc023004e41441e58135110e046c0d48049039e07ec0948688826b008c01384610a6a1fa43ea853502b600847f381b90882111a04bc46107961b0429482f68097025c127804b01f70e0c619404b8046009c0258097084a4e9c1d093ab26660f2c29a93cf10f1025e01180270a6a2924011802700961b0435c83f9084a1af42309051079614d406c87d501f61b5436c8135012e102a09ac3cb037a004c1718d5d0cb212c433740fb801a008c013815b0fd206e4010807d256a03ea025c023004e1e6c06c8023004e013c0068023004e1e6c23087d502b63f9c29a82870796102c025806103720e0c1a887d701f701245658057001a03ea099c00d179904a60b280671fcd049e0068aee824700346d840fb805e2aba06dc00d16aa2a842f48bc0812f0f2c0de81270236012c2a786f68097049c08d8096805f00345c98baf151610c2011d07301b614f462280db00461ca49a98541077e2e242ad8b8e8047036c011937901b6226429e824f0e524d4c2c28541095e0efc41c804b01f6048c094802e825f0e0c30b8105242e480c2414129825204bc0998aab138a2ea2099c1330ab62aa2099c515138a23945d2412f965a2a942368b9e805f13940948993026a26844d489a5129e1ab40a9802f25b6109c7a641238096036c39493530a8214f42c284af077e20e4011812f15fe048c28a8f97084e2bf2091c55b178d03ee06d872926a6150429e8585095e0efc24c824f01f62e744cd8aa30246054c063820081f7036c39493530a8214f42c284af077e20e4272836f01f604ca097c36f0456185c90b81048097036c39493530a8214f42c284af077e20e401184e50e7604cc011853d0e520f2c1448267025e139439d840d01324d4c2a08585095e0efc41c8499049e22640258137138a29fa09ac9a1135204d44d24137974a156c5d4404b9566012c5d889af00de049209ac4270a2a4052099cbb717762ed40918427202904be1f6836f02c623d40dc4129935e2d041668128825b15943ed412997620884559404b80962f3a091cbb50a2a2eea06dc00d1726008c2f280da820f1c740964105870621a207dc4430bd6050a071d2ef0456238417540db801a008c06d8057135a038c5d78353138a2abc0868157167a2f54166849f1606008c0ab83830841038e00682b301c62aba07bc00d0c2e4ef45e6806f1a7d038e00683271aed036e006802300ae2f8c2d38095801a0ed49ab8baf11ce082c35287170859008e8398023168e02549928095049e036c8398023152e1fc45bd40dba0e6008c4c540b7801a0a0a04ac02300a601ae00685b480a700345c940238046093c0068b690046093c006806b004602dc165805317c6025459e826101b6032460486a50d5a2ebc1f7815f06de09941a4815906e603ea06dc00d00d6014c5f18095167a4dc45ea4095801a414485a8bd50ab62f6a029c00d00d6008c05b82cb07a60b9437e80951a1215ac1fb8bd50ea61c7431f871115aa014c1308b3c816f00342098bbe80d7008c1278049801a26b2011c02300922a3c394853d26a616145ad854101b2040425783bf1dce14545b14049801a2da4011c049016e008c394853d26a61614552854101b2032425783bf155201ac555402380461fc405bc049129e1ca429e93530b0a26842a080d9020212bc1df89a5135201ae41c84270a2a3bea024c00d00460ed44d68aaf0596031445f8d2704421de45d7879f0e7e01245f1806b002a2cf2035c00d26d224745ea825f184d0126006871721e618fc24a8bcc80474c9c011804920a2015c2578b2726a21c5c5ab90671335015e0068bbe8093008c4cd8b57176e012485a890a80932edc2ad8bba8047003401180491d9a18ac5f14023809222ec0118bd70ab62f72011c795004501260068bbf11322f0a011c00d1d9a2f8a006c05701b60034024802300d61a44535406b8ab203dc0068a2b00ae012401180db016e09c40068deb00d618ec772821714b501ae02b8049016e09c46f5802301b60034253856314b501262ac8049001a295a024c55900d601240068989137901ae2ac804904e214640068a648093156407b806b020a01240068057137a24f452d8917004e048c006852d06aa0f7402b87f50fee417441a876722221c1c51586a514ca270c9e440498ab20124094805701c60f0c94a810682530124138800d00ae29840be8a5a820b13cc0824107801a015c49e877d145504162ac810501ee003402b810713ca207c3e887c7024704bc2b94107801a2982082c55901b6015c07180f7001a28ec9808033145503de2ac804881171934399406b801a29ba024c137001b01ac00681ad0252041c00681ad01b6022c1838ab5230a04cc09183d7020a01ac02b80f7042615cc3fa87ff106a1d0c3c8801719d21a9455b8049162904ce006806b035a2122083c10510ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1a94117826b0c6a16b20efc5350c2e0e0c08286f9240610942ae82d10d3a09aa0edc2cb1ee904a6094812682d702f4754836103be08320aec09503b609bc02b8163009201ac029828904ce15a43af82d507e6308c02b835700d6014c1da83f302ba1c5c186816b026e07b4848416b809201ac02983b50e2e33a43e78759059a0ab20aec05706ae01240ae8137059a0ae415a415d986605740b5863f0c2e0b9a0b5cc330ad2185c0ae84b105b210ac02a85ba82bb05740b542d982660fcc3d2861700920a5c25892930abe42f421586770fc60a2c190817110ee1d74103868325c6215437883930b6e026494680de85ab015c024806b00a60ed4137835707a20aa416580c908060ae63e78759055b214409942898512056c38e85a91aca1a9415682a885130b541ab86ad12da455c2fd87170c7e0b2c16682a9186604dc1f98d6f0f4a09a416c828905070a5c2af828a812b1cac04a41db83b600bc04ad15b186500be0ed826f07b6052402b804900d60d741ab8053076a00bc888905d0f921fac1dd81370596165c1548617012a0a5c2af828b07960a0c085840a85071e2435284f905ea14449d74095956a0a2c099811100e235aa017c05700a60ed4017826711b20254154402fa71e0aa4165802e83b7074c38b872b070e09c415c82e3016e076c14143878e2e0d7602b806b00a60ed443d4281876a0274140435b8fca111a19dc33b06ba0d6c742432b9e5e061478a40f786562a6c5d1408b9866015c0718211016e014c1ac83ed04560db47ba82cd026e4bbc3d286130115038e07b80e3186503de02b838102c60f5409b82cd01ee30ca1c0c03318650c3631f86532286056a0f6c7170ad201ac029821f07e607b2144c3f30796081c49c832083db36fc60841df83da0a2405181de83db028404e81ec805b09d4016830c86ef19ec34b804720c1075e1ab8359050507361bb81d707c207321bbc3d707a606e21bac61701110dce305861102e10c5618a82cb04410d8604f80a1148d076617481d886bb0cec1ad84591d0d0d6e22e845b205d0cee741902508be409a19bc4d5124d0cce2c3900c865f0e54669431b8636218c610841e865b230c032432b95360524553432795d60d5c570431f832e3cc20c4c9b1031206140c98f30831339640c48e3c8637218c80b84511d0d0c2637092f0860f0f5c4c342cf896612ec09f427f8d42418210dc46b24ea008210acead1121045628b8359022a201a0aac8cf013a293206ec2511c7a0644788402d8b9e02745364003800600b406e872f009103761cd92fa8007000c46081c1037a070c01092bf1edd02ce257867880cb32545fa81851971000e1cd83e7081e001431282cf075a0e6c10a84a70f420a4c4a8835b000601940338cb30f4202cc0028625075a0e6c14981c1037a153414e92092386086c09c84e10b5e037404d88e281bb32746578bed02aa037210ac0050c4a0b3c0e081bd06ea424c0038f6f042a04e4016892b12a624444ab811118a609fa167c381059d0bfe39792fa859f0e6c8a242138562084c83382ce85e31ab43248c090722455a071c0e30d6a1d3216fc2d502220bc20afc2cb077202741408052819f0fb4115815f0aa2490c48f82df019e4d7c19982ea83eb171c2e6867881030914040412583ea054c09241c58306071494442fd902a231a17dcb2f0329003600692b485ef003455842f3801a3692174c00d15950b8e0068a9c85b3003485142cf801a27aa162c00d12010ae600689908567003454642b1801a27da154c00d16d10a5e0068bd4851700345394289801a268a143c00d0a4d0a0e0068b7284e300345cd426f801a2eba136c00d177109ae0068bda84cf00345ef4265801a2a5212fc00d1401094e0068b8c844300345bc421d801a2e5210bc00d140d084e0068a1e8423003450e420d801a2cc2105c00d13bd08260068ad883eb003457241ef801a297a0f6c00d14d107a60068a5483bf003449d41d9801a258a0ebc00d16a907360068bc0837300345b541b5801a2cfa062c35702920f5416580c5063d02e6525936914b1023e1ea8357029210a488883890655010602092ef07da1e9432687330c724cf2020c949011e01040de83cb035a01d40744041929208ac020828b04a6023c94140419292023c13481ad0526010405c41ad8c4a18e400280e88337232c3a84195a0e6050a0b9c2eb091a0b0a0b8c6ff0e0207c20b6c16d145a028451b416d813a027c55f41678e2e05f20b2c39524d5057631d928e82b700345f14159801a36520abc00d135a050e01180270a6a29240068017177d04ae01182d9004d005e01180270a6a292400b871d0046009c00b85671d22025c9c782ff06c204340f78351070600bc09240178046009c29a801727564e9c6e09333072a04ac0e7849701f64f3a095c0970046009c00b8dc1026e00345ea8be326e22da200bc0970046009c29a801702560cb40e6938d125a05941cb8043015a055c20d815b00c2050c3678fe6802f0034557800d1562461400b8717026e056416686170c220574091918e802f003400b4165801a2efc4528163001a2cf45f18bd5059a1ce20b1c00d155d057629a86c106de059c54283ed0dea314435140179aee41743e48017167905660068ab10e2e2ff409181370fd61f2482e8d77155d055e9da81b3039602b40ad41518122) (ReplayFast.packedGroup 6 0xaac3e042d382ca42c215cc64d0ca20bac237861e856b09d478141a98b0219942bf41a581f606940d781a9188a0ad2159c2b31f410ad63949323243a009c4b786cf0db219847d0807305673e7c1428f92855b0b047e542a581c60aa2144c3210529005622a8014850f115c00a428588a60052140c4a9002909f624d801484f7114400a4279889e005213ac51d002909be22f801484c7117400a402d8b9e00b2099d0c70265030e16b80c284370fbc10d425f84d22c2210ad2bb042909460eb864682af0fec0ab41a383460cda120c4fd0d0908a60b88480842f05c427d420f86b20d5c568420d8c82275a0a7c1cb007241b2080c101029d075e106871f25f903060eb80c0841b159c28f81068413148c00a41f39cb63ebc0738ee883db3cfc7f884e71fed07a606380c914ed077e46d8b0080e301c400a41dd894600520aac495002903b60aa83611619033e07680cf1c2d00b60168b34838f01549648676836b06d40ef41b3957e059e1668aea824f06cc09340c5818a0052099d1f923e20af2088c263157503ae2bc80eb1d6a09ec76340eb84f209f47e640cf81e203ac76040c5a00e4e7480040c386c6509a045c08b0415030610b835304bd02ce19d8014813b07d421e408f9112005203cc36b019d015618d8014804b0a1400a401d884e005600a8133004a007453287930481009603c8b83011e015400e8a65077a04440e38025165a02744d0402584ea00944258b9e804b007453283bd00aa023c08881c70aba2a94099835509f21e241ed814922221a946b587750eee206c01287ad0f662f3c18582df09c6170489187ef050d023e9938a1080f34c0c099405580aa04cc1b28af880ab1dbc82e8133264e2e7c50880550f2644445524055803a09045324015802a2ed2020c729095e4e5200ec015176a219c099872f003a456c53d401d803a0f14099872f082a0f945cf8795179e1cbc0ee8649051a4d3c013401d82660f1417f8b5a802b00745ad80150266476400a8133113217245cf871f018208944d080c51549005600a8bce803b00545e78a3f0265005603c905d0f92010455289a1003a2cb416683d70fd60d4402a801516b5015603c877b107a1de43ac8041154a2be430b81330e52268400e8b2d059a0f5c0638c2d178e12bc05986c900aa18dc31f865105d61ccc385920315c62e7a03cc041154a48444d040418266159403c808f00822992047c9a1003a2cb41eb87eb059a04cc1fd81951422293c1ab81ed170501e609989a1003a2cb416687c90f9e42943ac8087178e30b49b480c311722d6a020c1f3026500760998041003a1c5c5c18079154a2be410283790c2e34ec12e805f041e020c09693170a7a164a03cc13300f2023c5324079934201e45ad8c730ef21cfc0208b8315f20b4c9b48bc680f301045c183fb134201e45cf816714ca012c55a8a11178e052433341678266023e57c83fd02cd00764d08209154a007483b88bf16b629940208b83026601e45cf84291bd62844013853d0ac220140b3401d84122a940208b8300020fec0de804b142200745ad9079173e07a4047401d841200745524209934204cc1048bc7041a2994007880f16b508360b3820980822e0c4d090510d2241dc17e8b5a82fb0e1472841458c7602ca020c9a107f604cc020819514ca0514552872902f905160a289a107f601040ca8a65076a22fc5ad8209173e4c0457c420982660d9c114855d004e1f245e4853d115105f609988a3048105161fd8717134204cc020819504122992020c3b513420f5c0be8aa514220d6402088dd16b501060be820d154a28440a28a6513422ad45e38d77018e1de439f92930e0a2be43c48041173d08360a28a6502fa0ed44d083d7041a3d643e4905d24222a92106c9a1044a271c55a88bf13e505160be820d076a04cc5528a11028a09062ae8bc8841b04cc38b8209841a059a0bec17d0e2e28441ac820914ca059c099820d895e18ec5144209934204cc00787c525fa2d6c5cf802705960324178417d8266082453287c5173e05f40278026841304cc2b281f38abe15745e38787179105161eb8f590f9220d41ac885b10da05143c541ed8ff62e7a0a2c1450d4a01dc01341e9843e34ec57c41df92620d8452941b5871a20620bac4430b4a168c0ba4189848224a44a64175a19600440098ac8824f062411240dd84a21d2c06e4115928225844ab811512b5022e0938359041100be1fd8175011600ba0bac1d307f602dc06c80c702ea0c5476e417587aa05d406381d307f603641ac8edf05d20db408341759afa293a0b3c55f178d012e839804a82bb10ec3df843882b3185c3b4412fa35a018c9224123824608841dc81e882470ed41de81ee823f06e414081b4823b031c06482b2820f01240ae821118660df400bc1ed016e014c1c1826f00ae005c09183b50516041c15482cb02ea1f2441a87b10abe157414b826b0a760584198826725e6056c35682a52265041e05b8057002e0a2c091826f03da014c083815b023a157c2ae829704d614ec0b0826702ce04ba08ec15b07e6185c1c1826f023e09a43d2811d0e2e077c14d853b02b104761da830702fa0c343528267023a07ca0f6c0b700a6185c1c1826f02c645ac02b801702460ed414581db0552041c0ad8f75138a0b3413381370a6a077c38b855f060e28bc2ae830d052e)) (q (ReplayFast.packedGroup 6 0x192406491330fc20552067c26907da41e413b400387ce09a41e1915d1506131400193d9210a0a444af823e8183288410891d9044902fe7f98feb050a3fc2059c02f02c5024e0b5804880cf030413883550441010606c811d1db9007e57882cd1585003657882cd158630cc00f800d001e157451d400d95e20b345618c33003e00341f7801704d2278457f88c50a6e009c099808904ea01c4742401f90fe2bc2006c00d01ca019c00f822500e2394404982810081024e049801f0166157451b4041801a0394020801f044a01c472b40b381662bfa049c00d070a024c07280410d26007c11280bf00e231f472b925f272e0a0427b80f71c7902fe8a986ed0b7d024e0068092816700340598093812601ac1c240b381ca003400f822500e2019c0be853701ca0104349800d003e089403880670d4202cc0678e791b7609d4587802681671a8417285370982010400f8f7b01664e5c01340b38082003400f822500e2039413a8e8f0502059c05f404181ca003400f822501260104059838515e214dc7bd86a109820b9403882cd017e09d4013827f09662c3c46b837703ee0c0c9728177158502fe74a8e650b8207fc3c290d7104a202c34a85910cfa180474b86d91d2502ce0068093070a007c112807101ca2bfc07582cd0aba02fc57e80b311a22b0a05fc2e50dde1b6c37380291cbe396c2d980bf1016435c0ff8e4d060243641828153081628da075caff001a010400f822500e203940758fcb042a03ec298811881f7007c07580fb001a1264112802715ba2b1c0a680c9040103ae006809315fe0e1400f822500e20394088873b024a04d446890d91d5a03aa092ce7d003a2baa088c041001a2bfc07d801f044a01c407285310222085408cc0b315d5044603881b3016604d486c8ead022103ee006801f044a082457f409380ce003400f822500e2039472840418962007e03380e5001a007c105806b02f9007e07284af0d26007c96487290232213200fc04101ca04947e584af0d261ca407d801f00ce3e1407286930dfe1ca431280051f9600341c282db0d3604a433b805501260aec21f82f9146a04b4576855d146504b657f855d04a904a637786d90afa1a2a00fc0e5095e1a4c3948679010e4f6400f91a90082503a092c0e5095e1a4c033800d024a0e143948119028a16347c241258e5212bc27f863f028a179c0728693001a04642158027024a01c40ca812917ea04b2094c119004e09d403880e5095e1a4c0338129034e053456e41a79c7e1bbc723419584ea01c431f806701ca0b2c5fa812d158a05340ce876520ba20d4a109133159e0d0453c412d8576085a092c9d727f6275451f869113c6186c4df4067801a04944eb80e500ce04b400681950a62009c0388125003e15940bd87311c7903ee422872301f506560968c4500cd04b6006811700ce0d440728195025a1a840d390d9062e07dc48341a7844a01c434b802704ea3962096c195001a08940388327024a045c1a880e5132e04b20cac00d044a0c9c0388125022e019c1a880e50a6e265c5768153803a394a096caed0167082405941298232021c8ef4125801a045c03382cd0596100409289d1044a273c4ea8a3f02321a444f180271bd626fa092c40100ce039403887291cc5045e106820f041a2b741aa8ad281f7071c33b81f505d50396006808880cf0244179400d81ca019c006801721063212072c00d00ce31f2059c01d1cfd02161428e5280cf024407d8195095e30c2006c0fb032a005c0428741012212bc048800d0b0a021400680e503f2021400b800d01ca452c03386eb0165039601b8d58810b024407d8195001a039401b8085188a232a078cf031dee0a1478240e581e2024407d8195002e039446584af0d2503960f487af01ca3952078c09101f606540068e2301e2045c25788cb024a04a400a826f1dee434c77e41299df60a1c78690d31e050496955882d0b324324781826f1e09045e783801504de3be47808f09008648d408c942a81f74c94048d32700ff041c02b82cb054901f617585e2801b4c9c00640238046009a03cc09105e900c67d782871f290036018800d07064ce429a853b23f20bf472a40318a7a30ca006c53d006206bc0d38017001a14d4013400d80d604a40ec8079001a0494796407984d20fb447a908918a20e5c0428345069200dc01d85f7051100c629a807d219614f40358143035e069c0d5801703063c547978f850a6a14ec01380311f2601e47d5840103de09b408b8220806344a49578fa71ec20bb4018826502a6439a03cc06b035e06ac29d86df1e2a3e147d382ed0992094a00bc24f264e005c1658056802f0aa403c801707e64e9c17d853d188a01fc0f080bd02da3aaa03fc7290a7a161462283f3274e04b498b8269026601fc10a8897056501fe2b28539044e228c2bf8805056619ac86c93f680f3005c1f993a7025a4c5c03f8a3f0a7a1ca430b83830e360a6a00bc0fb264e005c094806b053a0a946e083f304d204cc993800d1f09005e9938079002d0bf6037861704ba4abc7d082871f2503ae0758aba85eb11d423342f1800e10f2174cf8d1cba062c79a42e786664022171c53726810b7e7288f89031a3cb2073cf63244239340738ed8841701c410542d980464c8c01342d7830602240388e14842f193410b42d58be24f72155c8350f3a) (ReplayFast.packedGroup 6 0xd12019c1a71f3d00be35a93068057012404a8c3300a6015c05b802f024600ac38e871705ee02cc03f84090f9241746bb8162805f015c05b8157042200bc02981628057014c019806b0422185c0e2810713b60db4327802b0df61be434e86a50d7e0104246807c8083036408e80db1dbe00bc033402b820e0db40e286170066084429680710056036408e8e23243a3b8a015c22b00560332019c107038a14ec08286a1028600cc30b83830df2313403f82a7065218cc0494033838a14ec1c18c4d038a14ec30b838324060b4403f8041068200cc29d86170706480c37c90bd0ce212c40b08c0a80cf060c03383590066099204fce3d031e0b7a037c06f05be062c18f4097825a40b2048d16b12c901de82291d08007025c0638002805b4be41608399048a492a001c0a3012a12bc9938225012e01c405684990006210c07a875520ba00b427980e2805b0f6c60d40038122028c04a84af264e089404b8071015a074c04c8003005a0d8419287770ece027c0988149196606d41aa878913fa4efc0ce86a5004e042c08985110966032403b409f904e05b2048c095095e4c9c112809700e202b424c8091108603d43aa905d221e2db2048c095013e02e41f280a3095e4c9c11280970932170c1b080ed01220b24599409f814602542579327044a025c03880ad09320f6c0a481d50ef21d6407a80b114ea027c5eb40b181e60254257855f16be025404b872f01d617a401381df0d4a14c405840f3814612643c68a508173028c04a84af012e02b407183250ef21cfc05c855f1749038e52e855f174d028e04a84af264e089404b80710e5e02b40e98499078a427491785f5233a105404c810b01b20d441e783e5018e388c4218199011237e40a4814b06e21dc49768bac812f028c0798095012e1ef425780bd0e5e02b424c80fb082a0e6407187bb057d03ee056849907ce038a04bc0f3012a12bc99382250e5e0f1491781af1916467420a810b267e0d441e792ed012e26aa079c0950e5e4cac05040a38132028c05080038786025439781d32496421432f800281c726bc3c689808197259c4aa87dd051903268cc92dc814702542578099213a028a058c37f2721028e4d2893d014625ca056c0ad147e041c9ab80ad83a603ec06c80a103ae191c76440a19302126406590c1221d025e13a93ee812301c474e408b84d2217415e40538066041a025d073012d00ce91e84f30066015c1c0804b026e0b1c154404b87020734048808b044a015c01981c7118a056c16281370552099c14b83b7015a10242af81d90f920a2c35586a7106a003460387090092012c1b680530c8602841ac811b0c4e200c40585db1f1502b60ad81c7006604dc1c082a904c2015c1db808b052e0734048822507de1c5c141800d180e0124025836d015a1fac05087c90f9e046c3ac8625055618fc337849900e20a8a045c381012200cc024804b011602c4038821281630244019804b0116071c02b804900d604348c281cd08121f2c058828b001a231406480e301e64b6c73740f386da0d2c8d18e6e8193047c0e380910066015c024806b021a46140e6804b011610243e7875913b61afc19180c901f2122c07940e3801a0db4071834b078208c4087cdf9021d038e006836d13b605bc46f8df90106074421a803b072e038c31b91fc823f0244019804b0116015c024806b021a46140e684090f9602c414581e9001902c609b815f0551012e08680490c2e012a045c033026e01240e68057012201ac05687eb0f9e1d643e4879d0f961c5c08681c7016228840dc811f04c20a2c04580710646032407c82af09323512058d0f7055102b602983590421022e006861706da276c37986f90d3a134c26b80e3072e0b740e880b1092e02b40b7808a81c700341f787a7068e0d24119816903e20a7c24b8864806700cc024408ba732086a019c09100ae071c462831307de038c045803303c23ddc16581db0629038e0e388c507de07847c2836d0112082c72a409181c6071c03588c50046048c0248091039a056c02b82a903ba192406481550fc61d0c3ae87a3081203e4606918300de087c99c411f823e08720edc359056107661eb90552691071e27981c580d6014c02b81d9042209ac083806b06b2071c14581c506da30ca0e3c359038e041c024800d06da076c0f4c03305510766135806b0092050c0ec40e381c601220e3c06b038e09ac0ecc55d0515071e02b80490286058c024802f042106ce7ee8dc51ff102ce059821081f703ec08341afa6060122006c00d186504ae153834e809702241058e4e801b021c433800d009604aa006c965186606bc1128867001a01c472741af835e01741878e11039506be2b2922303ca016c1ca8fc6835714dc37d41a79caa00547c941958e2e1d22092c98522ee16640928011219105f672982791cb505de78b8f1b04c638ba0b5c17702d609ec13c8e7a82ef400c73b8287201d05ae73982632009059e13d8f98828b3d5c13d8f4a803b00747ca41338dde23ea094c02523f604a2096ce8d04f64062094d0351d1209bc81841258b3610cc23340318062395a08cc119086e166421c800700e6432472a4119830601c40a340859cb6021472c41119f3a3e8413c8f9281f7075c07d8717185611dc9ab84430092036408e8ee281f748f438e93570092036408e8ef081d7))) (q (q (ReplayFast.packedGroup 6 0x119c0914125808e040c836813a81d31d1404a812501d6002400390c903d6166421b84cf01d10496092910882af432c221859905e1055674582632055052681c82631d19051e13a8f5282870db44e58a1b0c36282209fc05f247104f604984cb024504de8d1844704ad04c62788122825b095c12e836d259d022e8d1808a8257065c0c9818d04de402c79381a11ea904a604a84b3024502161b68836802b021400a828704de3e5a091c1950aa601ac01fc39d007d04861968224823f391472082791c91005600a8084823b029409340159f6a00547cc411b9caa09bc7cf411383ba09f44d2410d812a08e2085d21f037504267708ee7050a3ba2083cf931f4a3ddc7b08fa30c3218a2082c06700dd00ae0d5802a81f70b8c01540f3835200aa077c8db005503b63a3802a81d7057401540e986ee00aa071c2510055036e919802a81a71ea401540cf85de00aa066c5bf005503262c5802a810f021c015404f809e00aa05cc227005502de51f802a816b172401540b3917200aa058c7bd005502be8cf802a81574bb401540a3a44600aa04fc1e7005502562b0802a812715d401540818a5600aa03fc533005501f6298802a80f715940154075895e00aa037c585005501b62c1802a80d71604015405b8af600aa02bc53d0055014e2f591a323260b02026c5370055012e396802a807f00fc0258057009a00ac29e8537027a14c490e8147194d01360158057009600fc29e8537027a01341d784af044a23bc1488c9700a6044a02bc02b00ae14f4257822500e22fda02bc02b009600fc29e8537027a051c64b405386c230ba025c03f009a0eac18c802b0a7a14dc822802b23a214c42578373255a015a01fc02b075e073c205803f20e6301c0908531026a12bc1b9805300962df49cf8057a196023a029d073011233cc5fb82871a05012e1bc841111010126025802a807f00ac29b802b081615ec16c87710a62432c01581cf026a0e94205803f0af60b648b6877123a21054024808e809712bc11240498e020e941d5854b0dae1bbc1268349022e364a020c02b00021c5c77f400f8796102c01580570796012c035805b00821f7c13481bd00920e144158335046e01340b8800f0a6e014c37386ef267e01d2007c02b001e012c8b9802723f225ba024c02b001e016c025806b22e6015c1e58fc700821f7c134806d022e0fb411b804900de0eac1a481710c221c048fc8001004a1c5c10c86fa809300ac02087df0096015c0368117046e0fb4007805b00d645cc1e582690a6e014c99f8049075601340b883490c221b3403ac1ad0bad01261e5804b037a0124067406d80ae0f2c025806b1f8e016c020826900da014c8fc8d9300ea08ec2f6808e80eb0fb41e5806b04d201be479887480db00ac007805b009601ac8b980570796009c0208269037a47e417385f70476364c19f406ba0a2012c112802b0096221c3b887df00ae010411a838500be01a429b806a80b70f2c205802b0082012c02d800700da01a43b882cf0a5633d202dc87500ae010400984bb01fe016c11d86c100561584298850880b700ac2b085f70bf2143a02bc3cb00ae016c01587290c2e1094359807505a1016e0158057008208b4115820700960f2c007805b081600ac2b090b70125016e015853100af1034015804100b6003c115804b02f62ad4112822f045a081c1e5826903f601bc03d806b048e142c02b407b805608ac51f822f0102092403f406f845a09a403d84bd05c201bc8e8810880f708bc1908995048601d401582eb05a215ec339406f897a0b8434592c10dbe0adc6b786170dce4ec202dc02b156a28fc117822d0456081c02583cb04d206f436385f30e52185c2d586ff0d0e47e41d982b71ade1b243128083025215d40e7807904510106015804f20a200ac0078041009605ec013807d00f6016c112806f0056012c112800f008205ec3ef802700f6016c0a6814b0e622a4c1ac82de80df01bc13a8e4680fb012c3ef8041070a01ec02d807c81270b3c284407d879609a4828850b0056013c30b873b004901ee015805b00821f7c02583cb001e01ec2bd9051039e102c057853722da04fc03e83850db61b9c37780d304ae4b8c14782d080fb00ac2988027044a01f499a811680fb01f43f38f2c80fb01c4728407b805609a444380530a6e012c3b8853100b60f2c39d80550dae1b8c30b81590a1a4b8c03d4053805614dc1e58053008e02d4442405b80960224103805b00960f2c041840b0056004c103804b0699016e01583cb04d2003c0e79137057a0fd4015800f0796073c89b82c1012601f44ca824b00b501f60158ab90cba161202dc0930796073c057804b00fa0104041805b0c2e277403f40938096022203fc02b0e520a6a03ec02b008201f40258561110e00e4167850680fb00ac02583cb001e22847044041879601042054053805614dc14c404180920fb402583cb037a014c020802b00a6019c29b81bd07963134077840c80d701bc04f40678e5200aa029c02b0e5200ac0de804b0796019c067853700a6073ca1980ab0d3a03a2033c02b00a60fb4025854b0a8a019c29b830909b5019e38083ab06da13643b8916d02560d3c2cc86110db61b0402bd0af0049014e82881bd04d20fb41e5885300a60c8413483cb06da470c14940538b3210ea024c0af08190106067916d0756) (ReplayFast.packedGroup 6 0x45402686ed005e015c01080c10db605540a48705205201f49579341000e006c4f08257025a050c365823c8043013400686ef0dda00440178021008e0272017c4e90cf10086008800d0dde05dc008800d0dda1bbc33c804d2682006c0038011001a1bbc03e90cb0041006e008800d0dde01f402b80850035008601081851d0500a6018815f02f900860438e42803b0444008c07d00ae0134049803f0022487403a90cb000e05d40e181bd03820484822802080230034377805700220074047859f00fd00760068057009a02241bc801c8023003436d80290dce015c02680110112092c03a80731f4e3c5433e8f6101f63e4a008c01100ae3954195804880230034377807d00ae0134008808f005e024c41b817b087a10e40df859d08e604c2017c04d001a1bbc008808f026a072c02b836306da019478a4011801a01f402b808906da00d2006c00d00ea0042009c249160e0b02008c0130022015c30b89e08027004430b801300a201f4008942b0dd200bc04b80c522d200dc2008124806f039c4ad402f80220034028807d00ae01749468035011237e405283ef049218543078485005e1d3a00ec77123a1004e00886e9001a014400980db0909004e00680110dd2004c03e942b0dae1b8c028916900ae00dc09f806d069615048d486171026330408b8f848027014403e801128560314081818b1ca90046028801300aa111408f801100fa0144009805523f2096c02b8051002600c40ee89108027014403e921d022100460b5818b02fa395a006c00d00fa487400e80930072004c008800d00ae089403e804d02ea33b40c58bf4803b019c0668013002201f40068057044a0144026930f23f20d2c07b802702961f9c5558281003900e601f804080271114006401180fa0044a15800c80230034028807d009a004408f8093007e32e40ba4011801a01f490e400d811a003402b822500a201140478f8500223c540c38f2e8023015c044804d23a201dc01c80110026017c3b880a3029d01168b4805b001a015c11286d70cc6185c067808905d23eac01487051f0a37145e1400d80a201f402b804d011a026c04f80ff011e198c334861700c605e40069113008a041a031c08f0dae033c014805b1f56015c112804d00d2018c0d88fa511fa1c145b28b610186260a051cd3b0175027e7c28057044a023404d8f150322395204dc05b00fa015c9468089001202940df809b013e441430e8d6e813f00fc049805b00fa01340b881228137015c1ba408d82263e72043cf5504c63d42028c05100fa015c026808700fe026c0468075044a01cc06e408d807e024c052843d08721674239808c8137021c01f809300b6014403e804d01360fbc0f28159027611cc0c1409b810e024c03e8057009a026c064940e8137015c04380930152014403f804d026a072c23d8115255e45a403e809b013e028c0048007106e035a051c08700b601f402b804d087a200421c86f308e617cc34791ad025e4f7a04fd0630146027c059839f065e20dc63c8fcb022e3f72054c03d1045026e02692af04b9021e02b807d010e026c03d80a9019320dc0f181e507e609ca054c04d02c6021a04dc08700f602a4026809a81531ba4036409b813600f403d83ef03ca02bc957801b128609ca04dd3410872032406992008087010c02381ca810f045402692af22d2015c03380db010e1b8c36b940f21fa46d409986171f0a010c08b806d090e150459b8812810f019c04d8057022a02a4021803d008e021c9ec80df124902a6033804d0139026e03e8057014a0134a0792af00fa015c00d80d1251a0962028c04d255e01f402b859f00a206fc0bd839b07520c4465c8c9519c202a4676406581360122028c1c1037e0134957807d00ae014405280fd02f2503c21c806904b201d400d4051816a015c2cf854707460ea4026805106921b5c36985f702320a840368065009104660038235087a4d0421c859b0cb201d4337411580fa01340ab41039ea2390c13d8f4681f7132410140e780e23952061c07102a5021e061808681a302940bd834310021bca061c0c3030a06447a140c3810e39d40c38e42803701f400d408782de3c9a00dc05702c2034400d80870449006e026816102ce006c06881cb01f6112406182d506c6026c0a28e3081a3058422480c305aa059c07d833d02aa013402b8369004e0ce41b186e7003605a418e92af0086034c21e80d10b5e16642cd8659053a278408a807103e6039c71885dd0c02202c40490d70fa605041118e6881f7013402b816102ce006c22492af01f6010c37280d3004e063427989e10206077408a40fb809a015c0b08167003611240e58087044a265c08c8176810f019c06d8087090e029407d40c380ae019c06141038206395a061c1610cde057407d401ba55e068c00d83c9018506361b183168307154c0b8c68104821bca0b7ce3104c63c920b4c0b502cd05560aa903682cf01f40b0804d00ae20dc0bd8163810e10e20b0c44502210516038847e823f047c0a2828704c63d220afc03104c6059a0a8c1bd0396221c2a9804302a105260a4902c82bb03340524125824a3fba0add20d0ced04967f5827b1cdd040e78b81911f0d01fe01f8093255a011c26a847d08e63104091859d024a040c03f84be82b3171c0268075086d04ee0498439086e00242ce859b157a)) (q (ReplayFast.packedGroup 5 0x8401382751fe1008e015836d0be5007e00580890c2e019c0068007160e0d6c03a88ef056643640538d6f052a0072008c00700222a244a782cd15450046005808904d2003c1e58379040a22043d5810e800f002c03a822501b2004401780310202007c4a28a790796008c087800700c2019c30b8017014e142c21d86710c42166401b8658804700c4017801f14f204040058075044a008c0388011037a03645f5800d0c2e38a471582851c4e03a4712401f8202002c03a8225004601c406c800d01de45ac0138089003d00c60808023001601d4112802f00e2126407c800b044a00c401a4037801a075c07182b5004d00d60068ab303ae038c05a802702f62a7c0a6814680631d548528aa926d22a3a017c00b00ea089401180710932000c056835f005e00c41bd8c76806300441e58023015a00bc0e4800306be002c03a822500e2126461e87790eb242ac07a402f80460044056800306be002c03a822500e212640638c771086026401782cb059a1034588402f8006002c03a822500e212640638843013210343c6888a804702844a74017801a185c0784011820203640058075044a005c008807118da31ac71180e90c06487403091e5001204240f584ee8023005c06c8075001631b463580e91dc2008c75088cb11de434c00882871dd1008e635807518da03a477089a508e23bac334800d0211008603980810219007e13a8e28802f0364771401197d22fac03a80e92192432c8698e250b4638ac03c828509de38a2005c00d009e009c008803100ea005c91a800921fa02e400380d50cd243649558295001648dc0fb85c7009e50ac00f802103020dbc0dd4021836e1b640f6401f8c2e198c993802f003e067c7e5401f8c2e276c7e583ed02e5005e01893270c2e00dc01a80110062198c334804f004601d401c819b002e00e40278011004601d40cd8031285619a401089a4802f005c00f908305a500d60188617007200d40728037809e00c4a158f76806b00dc01c8035009e06940088031285619b44cd81b3006a0044018866909323f2c14a816500b202bc53c80ad019500e60278031285600ca01bc04f002200c4a15802300ea066c0194035834a45a2018c04f00ce00c401a86f90df64c3c0858024806b013c008802300ea0e0c6184031834a019c00880750df600c401e93368063013c90e82b2805f17b430682ac805305b40fe40219f263aac2388fa2803b01d40c480b0803700340374011820a003603e801b0022003437786ed003a00a4030815a803b0034377801d0037004400686ed0dde0134017801b022a39541318fa08037003437786ed002219e4008800d0dde) (q (ReplayFast.packedGroup 4 0x24048800b044a01c40298013000900263a0915d0179001684c81891c35000600680010022001c002866300a600ca002c00d0029000600081bd0022001c03a800b008620e4602843b001e166c002800909a2005c04a81290032440c0e74019873a0e5403a825f037a03cc2a988830585005e0088001001601d41128005008648d40134009808603ac0e58a67024d001603a8839007e024c95684cb02a100060088075000218948fd847b000a0024010861d02790006005807521b200440038225002e007c0118439087601342cd8027012a03ac05587170002006409c8b51017a00a447882d712a5009e013874504ea046c7da402380220034010d3d9008e001c0058075044a049c0bf80a50d862674076401f80ea002c33690fd03ee48d402680ab0239005e30b80070022002c03a90d9044a1e6412b8137001a046c7da812b1cb5004e0058089000e198c0094011800e002c5838089001a185c008802106b6005c027800700162c1c1ad801f053a01d4112802704ea052c01180831bf200ec0528ea51e7a03847ad402380ba051a010c00b0112185c033800d016e01d40538073007a008421d8d6f0b3a1a7401182b8803f002c03a8225017e00f40108083004e017413a88468023002c0448617001a001c583835b00ea089400f8011017e) (ReplayFast.packedGroup 2 0x19c00d800d000201ec033806a8003002c03a8225000e00040258e8100060014006800f00e212e40048089160e23bc016865f21320072004c3e7001209a41e1808b0a160092004c0bd03120022007c0910001002670f8e1d17ce0a1470d80e91c3100160008003000e3a0403a86690cc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31677 : (runProg 6 (evenMask 217) (s31677,get4 s31677 0) p31677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h35 h39 h46 h62 h72 h80 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7688 u35 35),(R u1 Z3 1)⟩,⟨(R Z906 u20 20),Z4986,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1624,(R Z5984 u88 88),Z1624,Z1624⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6656,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z188 u72 72),Z4203,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1116,Z5208,Z1116,Z1116⟩,⟨Z1969,Z6138,Z1969,Z1969⟩,⟨(R u113 Z2927 113),Z6847,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4701 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R (R (R Z5406 u20 20) u62 62) u126 126),Z1344,Z1344⟩,⟨Z2233,(R (R Z6326 u16 16) u80 80),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7137 u35 35),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z564,(R (R (R Z4824 u62 62) u72 72) u126 126),Z564,Z564⟩,⟨(R u124 Z1458 124),(R Z5611 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6474 u88 88),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3489,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,Z7762,(R u65 Z34 65)⟩,⟨(R Z957 u20 20),(R (R Z5056 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),Z6730,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z263,(R (R (R Z4308 u20 20) u62 62) u126 126),Z263,Z263⟩,⟨Z1155,Z5263,Z1155,Z1155⟩,⟨(R u39 Z2035 39),Z6192,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2988 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z491,(R Z4744 u72 72),Z491,Z491⟩,⟨Z1368,Z5445,Z1368,Z1368⟩,⟨Z2255,Z6360,Z2255,Z2255⟩,⟨(R u124 Z3297 124),(R Z7203 u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z594,(R (R (R (R Z4866 u62 62) u72 72) u100 100) u126 126),Z594,Z594⟩,⟨(R u93 Z1490 93),(R Z5671 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6524,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3542,(R (R (R Z7455 u16 16) u35 35) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3888,Z7814,(R u65 Z67 65)⟩,⟨Z1018,Z5090,Z1018,Z1018⟩,⟨Z1811,Z6064,Z1811,Z1811⟩,⟨(R u39 Z2801 39),Z6769,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z299 u72 72),Z4387,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1197 u88 88),(R Z5322 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,(R Z6246 u88 88),Z2136,Z2136⟩,⟨(R u124 Z3035 124),Z6984,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z510,(R (R Z4768 u20 20) u72 72),Z510,Z510⟩,⟨Z1404,(R (R Z5508 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z6396,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R Z7336 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4922,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5746,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3589,(R (R Z7481 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R (R Z5146 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1840 u35 35),Z6096,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u120 Z2871 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z356,Z4551,Z356,Z356⟩,⟨(R u93 Z1299 93),(R Z5354 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2187 u110 110),(R (R Z6294 u16 16) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3091 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z545,(R (R Z4792 u20 20) u72 72),Z545,Z545⟩,⟨Z1442,Z5558,Z1442,Z1442⟩,⟨(R u109 Z2409 109),Z6434,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,(R (R (R Z7402 u16 16) u35 35) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4950 u20 20) u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5862 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2586 49),Z6602,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3684,(R Z7637 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7698 u35 35),(R u65 Z20 65)⟩,⟨Z922,(R (R Z5000 u62 62) u126 126),Z922,Z922⟩,⟨(R Z1630 u16 16),Z5992,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6674,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z4227,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1128,(R (R Z5220 u62 62) u126 126),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6148,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2939 113),(R Z6851 u35 35),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R (R Z4731 u62 62) u126 126),Z455,Z455⟩,⟨Z1349,Z5420,Z1349,Z1349⟩,⟨Z2238,(R (R Z6334 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R Z3235 u47 47) u61 61),Z7146,(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩,⟨⟨Z569,(R Z4831 u72 72),Z569,Z569⟩,⟨(R u29 Z1469 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),(R Z6484 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3496,(R (R Z7437 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7772 u35 35),(R u1 Z38 1)⟩,⟨Z962,Z5067,Z962,Z962⟩,⟨Z1733,Z6034,Z1733,Z1733⟩,⟨(R (R Z2756 u56 56) u62 62),Z6741,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z273,Z4316,Z273,Z273⟩,⟨Z1169,(R (R Z5283 u62 62) u126 126),Z1169,Z1169⟩,⟨Z2043,Z6202,Z2043,Z2043⟩,⟨Z3012,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z497,(R Z4751 u72 72),Z497,Z497⟩,⟨Z1380,Z5463,Z1380,Z1380⟩,⟨(R Z2266 u60 60),(R Z6368 u35 35),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7277,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z605,(R (R (R Z4887 u62 62) u72 72) u126 126),Z605,Z605⟩,⟨(R u93 Z1494 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6538,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,(R (R (R Z7459 u16 16) u35 35) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3995 u72 72),Z7847,(R u65 Z71 65)⟩,⟨Z1025,Z5101,Z1025,Z1025⟩,⟨(R Z1815 u100 100),Z6072,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u39 Z2807 39),Z6773,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4416 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1204,(R (R Z5330 u20 20) u100 100),Z1204,Z1204⟩,⟨Z2156,(R Z6258 u35 35),Z2156,Z2156⟩,⟨(R u124 Z3079 124),(R Z7008 u35 35),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z518,(R Z4773 u72 72),Z518,Z518⟩,⟨Z1409,Z5523,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,Z7354,Z3357,Z3357⟩⟩,⟨⟨Z714,Z4928,Z714,Z714⟩,⟨(R u93 Z1532 93),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),(R Z6572 u35 35),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,(R (R Z7503 u35 35) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4119,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5160,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6108,Z1924,Z1924⟩,⟨(R u120 Z2878 120),Z6815,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z363,(R (R (R Z4583 u62 62) u100 100) u126 126),Z363,Z363⟩,⟨Z1321,(R (R Z5363 u20 20) u100 100),Z1321,Z1321⟩,⟨(R (R (R Z2210 u35 35) u41 41) u47 47),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R (R Z2210 u35 35) u41 41) u47 47),(R (R (R Z2210 u35 35) u41 41) u47 47)⟩,⟨(R u124 Z3095 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z550,(R Z4799 u72 72),Z550,Z550⟩,⟨(R u124 Z1446 124),(R (R Z5579 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2421 109),Z6444,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3436,(R (R Z7409 u16 16) u80 80),Z3436,Z3436⟩⟩,⟨⟨Z776,Z4957,Z776,Z776⟩,⟨(R u93 Z1582 93),Z5958,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3721,(R Z7641 u88 88),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,Z7711,(R u65 Z24 65)⟩,⟨Z927,(R (R (R Z5019 u62 62) u100 100) u126 126),Z927,Z927⟩,⟨(R Z1654 u88 88),Z6000,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6694,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4251,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z5234,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u39 (R (R Z1999 u35 35) u37 37) 39) u47 47),Z6162,(R (R u39 (R (R Z1999 u35 35) u37 37) 39) u47 47),(R (R u39 (R (R Z1999 u35 35) u37 37) 39) u47 47)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6862,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z471,(R (R Z4735 u20 20) u72 72),Z471,Z471⟩,⟨Z1354,(R (R Z5429 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2242,(R (R Z6344 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3260,(R (R Z7173 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z579,(R Z4844 u72 72),Z579,Z579⟩,⟨(R u29 Z1477 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),(R Z6498 u35 35),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3503,(R (R Z7443 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7777 u35 35),(R u1 Z43 1)⟩,⟨Z970,(R Z5075 u20 20),Z970,Z970⟩,⟨Z1737,Z6046,Z1737,Z1737⟩,⟨(R u120 Z2763 120),(R Z6755 u35 35),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z291,(R Z4330 u100 100),Z291,Z291⟩,⟨Z1173,Z5306,Z1173,Z1173⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6218,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u124 Z3026 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z502,(R Z4755 u72 72),Z502,Z502⟩,⟨Z1384,Z5476,Z1384,Z1384⟩,⟨(R u124 Z2274 124),Z6380,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3317,(R (R Z7300 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z612 u80 80),Z4904,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5707 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),Z6546,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R (R Z7466 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4016 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,(R (R Z5113 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1831,Z6080,Z1831,Z1831⟩,⟨(R u120 Z2820 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z343,Z4443,Z343,Z343⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5340 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2171,Z6268,Z2171,Z2171⟩,⟨(R u124 Z3083 124),Z7021,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z529,(R Z4783 u72 72),Z529,Z529⟩,⟨Z1413,Z5531,Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,(R Z7362 u35 35),Z3382,Z3382⟩⟩,⟨⟨(R Z722 u110 110),(R Z4938 u20 20),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1554 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R Z6580 u35 35),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3618,Z7547,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,⟨(R u93 Z1083 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z6116,Z1943,Z1943⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6828 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z372,(R (R Z4616 u62 62) u126 126),Z372,Z372⟩,⟨Z1328,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1328,Z1328⟩,⟨Z2219,(R (R Z6310 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3099 124),(R (R Z7081 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z556,(R Z4808 u72 72),Z556,Z556⟩,⟨Z1450,Z5589,Z1450,Z1450⟩,⟨(R u46 Z2449 46),(R Z6456 u88 88),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3452,(R (R Z7419 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4967,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5966,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),Z6624,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3729,(R (R Z7653 u35 35) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R Z7740 u35 35),(R u65 Z28 65)⟩,⟨Z932,(R (R Z5040 u62 62) u126 126),Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),Z6012,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z6721,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,(R Z4262 u20 20),Z247,Z247⟩,⟨Z1146,Z5247,Z1146,Z1146⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R u124 Z2975 124),Z6868,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z483,(R Z4739 u72 72),Z483,Z483⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2247,Z6352,Z2247,Z2247⟩,⟨Z3274,(R (R Z7195 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R Z586 u16 16),(R Z4854 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),Z5654,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6506,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R (R Z7447 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7786 u35 35),(R u65 Z63 65)⟩,⟨Z985,(R Z5081 u20 20),Z985,Z985⟩,⟨(R Z1760 u100 100),(R Z6054 u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2773 120),Z6762,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4364 u62 62) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1193,(R Z5315 u20 20),Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),Z6952,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z506,(R Z4761 u72 72),Z506,Z506⟩,⟨Z1394,(R (R Z5492 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2281,Z6388,Z2281,Z2281⟩,⟨Z3325,(R (R Z7305 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z616 u80 80),(R Z4911 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z5733,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),Z6556,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3579,(R (R Z7473 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1039,Z5129,Z1039,Z1039⟩,⟨Z1835,Z6088,Z1835,Z1835⟩,⟨(R Z2839 u103 103),(R (R Z6786 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4511,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R Z5347 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z6278,Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z541,(R (R Z4787 u20 20) u72 72),Z541,Z541⟩,⟨Z1425,Z5541,Z1425,Z1425⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6426,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3395,Z7376,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z4942 u20 20) u100 100),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1564 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R Z6588 u35 35),Z2575,Z2575⟩,⟨Z3639,Z7611,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4187,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1107,(R Z5197 u20 20),Z1107,Z1107⟩,⟨Z1957,Z6130,Z1957,Z1957⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6832,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4685 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1336,(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),Z1336,Z1336⟩,⟨Z2229,(R (R Z6318 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z3103 124),Z7129,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z560,(R Z4815 u72 72),Z560,Z560⟩,⟨(R u124 Z1454 124),Z5603,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2469,(R Z6464 u88 88),Z2469,Z2469⟩,⟨Z3464,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z900,(R (R Z4977 u62 62) u126 126),Z900,Z900⟩,⟨Z1604,Z5974,Z1604,Z1604⟩,⟨(R u113 Z2617 113),Z6638,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3761,(R (R Z7659 u35 35) u88 88),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,Z7689,(R u1 Z8 1)⟩,⟨(R Z907 u20 20),(R (R Z4989 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1627 u16 16),Z5986,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6658,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4207,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1118,Z5211,Z1118,Z1118⟩,⟨(R Z1971 u110 110),Z6140,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u113 Z2928 113),(R Z6848 u35 35),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4702 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R (R (R Z5410 u20 20) u62 62) u126 126),Z1345,Z1345⟩,⟨Z2235,(R (R Z6328 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3211,(R Z7138 u35 35),Z3211,Z3211⟩⟩,⟨⟨Z565,(R Z4825 u72 72),Z565,Z565⟩,⟨(R u124 Z1459 124),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6476 u88 88),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3491,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3845,Z7765,Z35⟩,⟨(R Z958 u20 20),Z5058,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6022,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R (R Z6733 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z267,Z4313,Z267,Z267⟩,⟨Z1158,(R (R Z5266 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u39 Z2037 39),Z6194,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2997 u126 126),(R Z6905 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z492,(R Z4745 u72 72),Z492,Z492⟩,⟨Z1369,(R (R Z5452 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2257,Z6362,Z2257,Z2257⟩,⟨(R u120 Z3298 120),(R Z7233 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z595,(R Z4871 u72 72),Z595,Z595⟩,⟨(R u93 Z1491 93),Z5674,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,(R (R (R Z7456 u16 16) u35 35) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u72 72),Z7816,(R u65 Z68 65)⟩,⟨Z1019,Z5093,Z1019,Z1019⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6066 u35 35),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2802,(R Z6770 u35 35),Z2802,Z2802⟩⟩,⟨⟨Z300,Z4388,Z300,Z300⟩,⟨(R Z1198 u88 88),(R (R (R Z5325 u20 20) u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,Z6252,Z2150,Z2150⟩,⟨Z3038,Z6994,Z3038,Z3038⟩⟩,⟨⟨Z511,(R Z4769 u72 72),Z511,Z511⟩,⟨Z1406,Z5512,Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z6402 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R Z7344 u35 35),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4923,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z6566,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,(R (R Z7484 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),(R Z5148 u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),Z6098,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2872 120),(R (R Z6792 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z357,(R Z4554 u100 100),Z357,Z357⟩,⟨Z1304,(R Z5357 u20 20),Z1304,Z1304⟩,⟨(R Z2188 u110 110),(R (R Z6296 u16 16) u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3092 124),(R (R (R Z7073 u16 16) u35 35) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z546,(R (R Z4794 u20 20) u72 72),Z546,Z546⟩,⟨(R u124 Z1443 124),(R (R Z5570 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2411 109),Z6436,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,(R (R Z7403 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z772 u80 80),(R Z4951 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),Z6604,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3688,(R Z7638 u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7699 u35 35),(R u65 Z21 65)⟩,⟨Z923,Z5003,Z923,Z923⟩,⟨(R Z1631 u16 16),(R Z5994 u35 35),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6676,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z4231,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1138,Z5224,Z1138,Z1138⟩,⟨(R Z1976 u110 110),Z6154,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2942,(R Z6854 u35 35),Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4732 u62 62) u126 126),Z459,Z459⟩,⟨Z1350,(R Z5421 u100 100),Z1350,Z1350⟩,⟨Z2239,(R (R Z6336 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R Z3237 u47 47) u61 61),Z7151,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z573,(R (R (R Z4836 u62 62) u72 72) u126 126),Z573,Z573⟩,⟨(R u29 Z1470 29),Z5632,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2492 49),(R Z6486 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3498,(R (R Z7438 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R Z7774 u35 35),(R u1 Z39 1)⟩,⟨Z967,(R (R Z5071 u62 62) u126 126),Z967,Z967⟩,⟨Z1734,Z6038,Z1734,Z1734⟩,⟨(R Z2757 u56 56),Z6742,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z281,Z4318,Z281,Z281⟩,⟨Z1170,(R (R Z5296 u62 62) u126 126),Z1170,Z1170⟩,⟨Z2045,Z6206,Z2045,Z2045⟩,⟨Z3016,(R (R (R Z6937 u16 16) u35 35) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z498,(R (R Z4752 u20 20) u72 72),Z498,Z498⟩,⟨Z1381,(R Z5464 u100 100),Z1381,Z1381⟩,⟨Z2269,Z6374,Z2269,Z2269⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7291,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z606,(R (R (R Z4892 u62 62) u72 72) u126 126),Z606,Z606⟩,⟨(R u93 Z1495 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6540,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3550,(R (R (R Z7460 u16 16) u35 35) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4011 u72 72) u100 100),Z87,Z87⟩,⟨Z1029,Z5103,Z1029,Z1029⟩,⟨(R Z1817 u103 103),Z6074,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2815 120),Z6778,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4417,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1209,(R Z5335 u20 20),Z1209,Z1209⟩,⟨Z2164,(R Z6260 u35 35),Z2164,Z2164⟩,⟨(R u124 Z3080 124),Z7015,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z519,(R (R Z4774 u72 72) u100 100),Z519,Z519⟩,⟨Z1410,Z5526,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,Z7356,Z3359,Z3359⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z4935 u62 62) u126 126),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1534 93),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R Z6574 u35 35),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3615,(R Z7505 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R (R Z6110 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u120 Z2880 120),Z6817,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z365,(R (R (R Z4584 u62 62) u100 100) u126 126),Z365,Z365⟩,⟨Z1322,(R Z5364 u20 20),Z1322,Z1322⟩,⟨(R (R (R Z2211 u35 35) u41 41) u47 47),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R (R Z2211 u35 35) u41 41) u47 47),(R (R (R Z2211 u35 35) u41 41) u47 47)⟩,⟨(R u124 Z3096 124),(R (R Z7077 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z551,(R Z4800 u72 72),Z551,Z551⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨(R u109 Z2424 109),Z6446,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3437,(R (R Z7410 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5960,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2604 113),Z6614,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3722,(R (R Z7643 u35 35) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7733 u35 35),(R u65 Z25 65)⟩,⟨Z929,Z5023,Z929,Z929⟩,⟨(R Z1655 u80 80),Z6002,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 Z2667 120),Z6696,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4254 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),Z5235,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6170,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6863,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z472,(R Z4736 u72 72),Z472,Z472⟩,⟨Z1355,Z5430,Z1355,Z1355⟩,⟨Z2243,(R (R Z6346 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3261,(R (R Z7191 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z580,(R (R (R Z4847 u62 62) u72 72) u126 126),Z580,Z580⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5645 u62 62) u126 126),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2497 49),(R Z6500 u35 35),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3505,(R (R (R Z7444 u16 16) u35 35) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7781 u35 35),(R u1 Z44 1)⟩,⟨Z971,(R Z5077 u20 20),Z971,Z971⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨(R u120 Z2764 120),Z6758,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z292,Z4334,Z292,Z292⟩,⟨Z1186,(R (R Z5312 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 Z2110 109),Z6220,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),(R (R Z6945 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z503,(R Z4756 u72 72),Z503,Z503⟩,⟨Z1385,(R (R Z5479 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2275,Z6382,Z2275,Z2275⟩,⟨Z3318,(R (R Z7302 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z613 u80 80),(R Z4905 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5708 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,(R (R Z7467 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4023 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z5118,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,Z6082,Z1832,Z1832⟩,⟨(R u120 Z2822 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4463 u62 62) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,(R Z5341 u20 20),Z1254,Z1254⟩,⟨Z2176,Z6270,Z2176,Z2176⟩,⟨(R u124 Z3084 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z531,(R (R Z4784 u20 20) u72 72),Z531,Z531⟩,⟨Z1414,Z5533,Z1414,Z1414⟩,⟨(R (R u109 Z2328 109) u110 110),Z6420,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3385,(R Z7363 u35 35),Z3385,Z3385⟩⟩,⟨⟨Z724,(R Z4939 u20 20),Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z6582 u35 35),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,Z7551,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4167,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1091,(R (R Z5185 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6829,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4651,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1329,(R (R Z5373 u20 20) u100 100),Z1329,Z1329⟩,⟨Z2220,(R (R Z6312 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3100 124),(R Z7107 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z557,(R (R (R Z4811 u62 62) u72 72) u126 126),Z557,Z557⟩,⟨Z1451,Z5593,Z1451,Z1451⟩,⟨(R (R Z2460 u16 16) u47 47),(R (R Z6458 u35 35) u88 88),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3460,(R (R Z7421 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4969 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5968,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),Z6626,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3756,(R (R Z7654 u35 35) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,Z7741,(R u65 Z29 65)⟩,⟨Z933,(R (R Z5045 u62 62) u126 126),Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6014,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),(R Z6722 u35 35),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z255,(R Z4266 u20 20),Z255,Z255⟩,⟨(R Z1147 u88 88),Z5249,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2031 39),Z6180,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2976 124),Z6877,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z486,(R Z4740 u72 72),Z486,Z486⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨Z2249,(R Z6354 u88 88),Z2249,Z2249⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R Z7196 u16 16) u80 80),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4857 u62 62) u72 72) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),Z5658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6508,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R (R Z7451 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R Z7790 u35 35),(R u65 Z64 65)⟩,⟨Z986,(R (R (R Z5086 u20 20) u62 62) u126 126),Z986,Z986⟩,⟨(R Z1761 u100 100),(R Z6056 u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2776 120),Z6763,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4382 u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1194,(R Z5316 u20 20),Z1194,Z1194⟩,⟨(R u109 Z2122 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),(R Z6971 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z507,(R Z4763 u72 72),Z507,Z507⟩,⟨Z1395,(R (R Z5497 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u124 Z2284 124),Z6390,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3328,(R (R Z7306 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z617 u80 80),Z4912,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6558,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3581,(R (R Z7475 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),(R (R Z5136 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,Z6090,Z1836,Z1836⟩,⟨(R u120 Z2867 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4527,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R (R Z5350 u20 20) u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u110 110),Z6280,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3088 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z542,(R (R Z4788 u20 20) u72 72),Z542,Z542⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z5549 u62 62) u100 100) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6428,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3397,Z7377,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4943 u20 20),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1565 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R Z6590 u35 35),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3641,Z7617,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4194,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1108,(R (R Z5198 u20 20) u100 100),Z1108,Z1108⟩,⟨Z1962,Z6132,Z1962,Z1962⟩,⟨Z2893,Z6833,Z2893,Z2893⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4687 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1341,(R (R Z5381 u20 20) u100 100),Z1341,Z1341⟩,⟨Z2230,(R (R Z6320 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 Z3104 124),Z7130,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z561,(R (R Z4816 u72 72) u100 100),Z561,Z561⟩,⟨(R u124 Z1455 124),(R (R Z5606 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2478,(R Z6468 u88 88),Z2478,Z2478⟩,⟨Z3465,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z901,Z4978,Z901,Z901⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨Z2626,Z6640,Z2626,Z2626⟩,⟨Z3762,(R Z7666 u88 88),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,Z7691,(R u1 Z18 1)⟩,⟨Z920,Z4993,Z920,Z920⟩,⟨Z1628,Z5988,Z1628,Z1628⟩,⟨(R (R Z2652 u20 20) u60 60),Z6660,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4215 u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1119,(R Z5212 u100 100),Z1119,Z1119⟩,⟨(R Z1972 u110 110),Z6142,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2933 113),(R Z6849 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4703 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R (R (R Z5417 u20 20) u62 62) u126 126),Z1347,Z1347⟩,⟨Z2236,(R (R Z6330 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3216,(R Z7139 u35 35),Z3216,Z3216⟩⟩,⟨⟨Z567,(R (R Z4828 u72 72) u100 100),Z567,Z567⟩,⟨Z1460,(R Z5616 u100 100),Z1460,Z1460⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z6478 u88 88),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3493,(R (R (R Z7435 u16 16) u35 35) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R Z7769 u35 35),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),Z5061,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,Z6024,Z1712,Z1712⟩,⟨Z2734,Z6738,Z2734,Z2734⟩⟩,⟨⟨Z268,Z4314,Z268,Z268⟩,⟨Z1161,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1161,Z1161⟩,⟨(R u39 Z2039 39),(R Z6198 u35 35),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2999,Z6925,Z2999,Z2999⟩⟩,⟨⟨Z495,(R (R (R Z4749 u62 62) u72 72) u126 126),Z495,Z495⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨Z2260,Z6364,Z2260,Z2260⟩,⟨(R u120 Z3299 120),(R Z7257 u35 35),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z599,(R (R (R Z4874 u62 62) u72 72) u126 126),Z599,Z599⟩,⟨(R u93 Z1492 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R Z6534 u35 35),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,(R (R (R Z7457 u16 16) u35 35) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3991 u72 72),Z7826,(R u65 Z69 65)⟩,⟨Z1023,Z5096,Z1023,Z1023⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6068 u35 35),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u39 Z2804 39),Z6771,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z308,Z4395,Z308,Z308⟩,⟨(R Z1199 u88 88),(R Z5328 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,Z6254,Z2151,Z2151⟩,⟨Z3044,Z6995,Z3044,Z3044⟩⟩,⟨⟨Z512,(R Z4770 u72 72),Z512,Z512⟩,⟨Z1407,Z5516,Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6406,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,Z7352,Z3351,Z3351⟩⟩,⟨⟨Z671,Z4924,Z671,Z671⟩,⟨(R u93 Z1529 93),(R Z5754 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),Z6568,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3595,(R (R Z7486 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4115 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1906 109),Z6102,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2874 120),Z6799,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z359,(R Z4555 u100 100),Z359,Z359⟩,⟨Z1307,(R Z5358 u20 20),Z1307,Z1307⟩,⟨Z2189,(R (R Z6298 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3093 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z547,(R (R (R (R Z4797 u20 20) u62 62) u72 72) u126 126),Z547,Z547⟩,⟨Z1444,Z5571,Z1444,Z1444⟩,⟨(R u109 Z2412 109),Z6438,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3432,(R (R Z7404 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R Z773 u80 80),Z4952,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z6606,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3716,(R Z7639 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R Z7703 u35 35),(R u65 Z22 65)⟩,⟨Z924,(R (R Z5010 u62 62) u126 126),Z924,Z924⟩,⟨(R Z1632 u16 16),(R Z5996 u35 35),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u120 Z2661 120),Z6680,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4247 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,Z5230,Z1139,Z1139⟩,⟨(R u39 Z1987 39),Z6156,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2946,(R Z6855 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z465,(R Z4733 u72 72),Z465,Z465⟩,⟨Z1351,Z5422,Z1351,Z1351⟩,⟨Z2240,(R (R Z6340 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3258,Z7152,Z3258,Z3258⟩⟩,⟨⟨Z574,(R Z4838 u72 72),Z574,Z574⟩,⟨(R u29 Z1473 29),Z5633,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),Z6494,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3500,(R (R Z7440 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7775 u35 35),(R u1 Z41 1)⟩,⟨Z968,(R Z5073 u20 20),Z968,Z968⟩,⟨Z1735,(R (R Z6042 u16 16) u80 80),Z1735,Z1735⟩,⟨(R (R Z2758 u56 56) u62 62),Z6747,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z282,Z4319,Z282,Z282⟩,⟨Z1171,(R (R Z5301 u62 62) u126 126),Z1171,Z1171⟩,⟨Z2048,Z6208,Z2048,Z2048⟩,⟨Z3018,(R (R Z6938 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z499,(R Z4753 u72 72),Z499,Z499⟩,⟨Z1382,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1382,Z1382⟩,⟨(R u124 Z2271 124),Z6376,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3309 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z607,(R (R (R Z4896 u62 62) u72 72) u126 126),Z607,Z607⟩,⟨(R u93 Z1496 93),Z5697,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),Z6542,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R (R Z7461 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4012 u72 72) u100 100),Z88,Z88⟩,⟨Z1030,Z5106,Z1030,Z1030⟩,⟨Z1829,Z6076,Z1829,Z1829⟩,⟨(R u120 Z2817 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z321,Z4418,Z321,Z321⟩,⟨Z1215,(R (R (R Z5338 u20 20) u62 62) u126 126),Z1215,Z1215⟩,⟨Z2166,Z6262,Z2166,Z2166⟩,⟨(R u124 Z3081 124),Z7016,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z522,(R Z4775 u72 72),Z522,Z522⟩,⟨Z1411,Z5527,Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R Z6414 u35 35),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,Z7360,Z3373,Z3373⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4936,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1552 u126 126),(R (R (R Z5781 u62 62) u100 100) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2554 113),(R Z6576 u35 35),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3616,(R Z7534 u35 35),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5164,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R (R Z6112 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u120 Z2883 120),(R Z6818 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z366,(R Z4587 u100 100),Z366,Z366⟩,⟨Z1323,(R Z5366 u20 20),Z1323,Z1323⟩,⟨(R (R Z2212 u41 41) u47 47),(R (R Z6306 u16 16) u80 80),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 Z3097 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z554,(R (R Z4803 u72 72) u100 100),Z554,Z554⟩,⟨(R u124 Z1448 124),(R (R Z5586 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2435,(R Z6452 u88 88),Z2435,Z2435⟩,⟨Z3439,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4964 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5962,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3724,(R Z7651 u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R Z7734 u35 35),(R u65 Z26 65)⟩,⟨Z930,(R (R Z5027 u62 62) u126 126),Z930,Z930⟩,⟨(R (R Z1656 u80 80) u88 88),Z6004,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u124 Z2669 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4258 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),Z5242,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u39 (R Z2002 u35 35) 39) u47 47),(R (R Z6174 u16 16) u80 80),(R (R u39 (R Z2002 u35 35) 39) u47 47),(R (R u39 (R Z2002 u35 35) 39) u47 47)⟩,⟨(R Z2970 u60 60),Z6866,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z475,(R Z4737 u72 72),Z475,Z475⟩,⟨Z1356,Z5431,Z1356,Z1356⟩,⟨Z2244,(R (R Z6348 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3263,(R (R (R Z7193 u16 16) u35 35) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z581,(R (R Z4849 u72 72) u100 100),Z581,Z581⟩,⟨(R u93 Z1484 93),Z5646,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2503 49),Z6502,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3506,(R (R Z7445 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7782 u35 35),(R u1 Z45 1)⟩,⟨Z979,(R (R Z5078 u20 20) u100 100),Z979,Z979⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨Z2770,Z6759,Z2770,Z2770⟩⟩,⟨⟨Z293,Z4336,Z293,Z293⟩,⟨Z1190,(R Z5313 u20 20),Z1190,Z1190⟩,⟨(R u109 Z2115 109),Z6224,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3029 124),(R Z6950 u35 35),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z504,(R Z4757 u72 72),Z504,Z504⟩,⟨Z1388,Z5480,Z1388,Z1388⟩,⟨(R u124 Z2278 124),Z6384,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3319,(R (R Z7303 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z614 u80 80),Z4909,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3577,(R (R Z7468 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4027 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),Z5122,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,Z6084,Z1833,Z1833⟩,⟨Z2828,(R (R (R Z6784 u16 16) u35 35) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4487,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,⟨(R u124 Z3085 124),Z7057,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z536,(R (R Z4785 u20 20) u72 72),Z536,Z536⟩,⟨Z1416,Z5537,Z1416,Z1416⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6422,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3392,(R Z7364 u35 35),Z3392,Z3392⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4940 u20 20),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R Z6584 u35 35),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,Z7596,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4183 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1095,(R (R Z5192 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1954,(R Z6122 u88 88),Z1954,Z1954⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6830 u35 35),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4667 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1330,(R (R Z5376 u20 20) u100 100),Z1330,Z1330⟩,⟨Z2223,(R (R (R Z6314 u16 16) u35 35) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3101 124),Z7121,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z558,(R Z4812 u72 72),Z558,Z558⟩,⟨(R u124 Z1452 124),(R (R Z5596 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2466,(R (R Z6460 u35 35) u88 88),Z2466,Z2466⟩,⟨Z3462,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4970,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),Z6630,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3758,(R (R Z7655 u35 35) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,Z7747,(R u65 Z30 65)⟩,⟨Z934,(R (R Z5049 u62 62) u126 126),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6016,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,(R Z4270 u20 20),Z261,Z261⟩,⟨Z1148,Z5253,Z1148,Z1148⟩,⟨(R u39 Z2032 39),Z6182,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2986 124),Z6880,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z488,(R (R Z4741 u72 72) u100 100),Z488,Z488⟩,⟨Z1360,(R (R Z5441 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2251,(R Z6356 u88 88),Z2251,Z2251⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4859 u72 72) u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6512,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,(R (R (R Z7453 u16 16) u35 35) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R Z7793 u35 35),(R u65 Z65 65)⟩,⟨Z988,Z5088,Z988,Z988⟩,⟨(R Z1762 u100 100),Z6058,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2785 u126 126),(R (R Z6764 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z297 u72 72),Z4385,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1195 u88 88),(R (R Z5317 u20 20) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z6238,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3033 124),(R (R Z6973 u35 35) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z508,(R (R (R Z4766 u62 62) u72 72) u126 126),Z508,Z508⟩,⟨Z1396,(R (R Z5501 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u124 Z2287 124),Z6392,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3333,Z7313,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4919 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6560,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3582,(R (R Z7477 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4047 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),Z5137,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,Z6092,Z1837,Z1837⟩,⟨(R u120 Z2868 120),(R (R Z6789 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4547 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),(R Z5352 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u110 110),Z6282,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3089 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z543,(R (R (R Z4789 u20 20) u72 72) u100 100),Z543,Z543⟩,⟨Z1440,Z5552,Z1440,Z1440⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6430,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3399,Z7382,Z3399,Z3399⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z4945 u20 20),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u29 Z1566 29),(R (R Z5852 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),(R Z6592 u35 35),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3656,(R (R Z7634 u35 35) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z175,Z4196,Z175,Z175⟩,⟨Z1111,(R Z5203 u20 20),Z1111,Z1111⟩,⟨Z1963,(R Z6134 u35 35),Z1963,Z1963⟩,⟨(R u49 Z2895 49),(R Z6839 u35 35),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4688 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R (R (R Z5388 u20 20) u62 62) u126 126),Z1342,Z1342⟩,⟨Z2231,(R (R Z6322 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7131,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z562,(R Z4817 u72 72),Z562,Z562⟩,⟨Z1456,(R Z5608 u100 100),Z1456,Z1456⟩,⟨(R Z2482 u110 110),(R Z6470 u88 88),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3467,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z904 u20 20),Z4979,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1615,Z5978,Z1615,Z1615⟩,⟨Z2628,Z6644,Z2628,Z2628⟩,⟨Z3763,(R Z7668 u88 88),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R Z7697 u35 35),(R u65 Z19 65)⟩,⟨Z921,Z4997,Z921,Z921⟩,⟨(R Z1629 u16 16),Z5990,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6668,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z191 u100 100),Z4219,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1121,Z5213,Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z6146,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2934 113),(R Z6850 u35 35),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4704 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z5418,Z1348,Z1348⟩,⟨Z2237,(R (R Z6332 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R Z3234 u47 47) u61 61),Z7145,(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩,⟨⟨Z568,(R Z4829 u72 72),Z568,Z568⟩,⟨(R u29 Z1468 29),Z5618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R Z6482 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,(R (R Z7436 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,(R Z7770 u35 35),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z5064,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨Z2753,(R Z6739 u35 35),Z2753,Z2753⟩⟩,⟨⟨Z270,Z4315,Z270,Z270⟩,⟨Z1167,Z5279,Z1167,Z1167⟩,⟨Z2041,(R Z6200 u35 35),Z2041,Z2041⟩,⟨Z3011,(R (R Z6932 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z496,(R Z4750 u72 72),Z496,Z496⟩,⟨Z1374,(R (R Z5462 u62 62) u126 126),Z1374,Z1374⟩,⟨(R Z2263 u60 60),(R Z6366 u35 35),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3300,(R Z7259 u35 35),Z3300,Z3300⟩⟩,⟨⟨Z600,(R Z4875 u72 72),Z600,Z600⟩,⟨(R u93 Z1493 93),Z5679,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R Z6536 u35 35),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,(R (R (R Z7458 u16 16) u35 35) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3993 u72 72),Z7829,(R u65 Z70 65)⟩,⟨Z1024,(R (R Z5100 u62 62) u126 126),Z1024,Z1024⟩,⟨(R (R Z1814 u100 100) u103 103),Z6070,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2805,Z6772,Z2805,Z2805⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4415 u62 62) u126 126),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1203,(R Z5329 u20 20),Z1203,Z1203⟩,⟨(R u46 Z2153 46),Z6256,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3051,(R Z7004 u35 35),Z3051,Z3051⟩⟩,⟨⟨Z513,(R Z4772 u72 72),Z513,Z513⟩,⟨Z1408,(R (R Z5519 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6408,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R Z7353 u35 35),Z3352,Z3352⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4927 u100 100),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R Z6570 u35 35),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,(R Z7501 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4116 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),Z5158,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),Z6106,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2877 120),Z6805,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z360,(R Z4556 u100 100),Z360,Z360⟩,⟨Z1315,(R (R (R Z5361 u20 20) u62 62) u126 126),Z1315,Z1315⟩,⟨Z2199,(R (R Z6300 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z3094 124),(R (R Z7075 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z548,(R (R Z4798 u20 20) u72 72),Z548,Z548⟩,⟨Z1445,(R (R Z5575 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2420 109),Z6442,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R (R Z7406 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z774 u80 80),Z4955,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z5956,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R Z7640 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,Z7706,(R u65 Z23 65)⟩,⟨Z926,Z5011,Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),Z5998,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u124 Z2663 124),Z6692,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4248 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R (R Z5233 u62 62) u126 126),Z1140,Z1140⟩,⟨(R (R u39 (R (R Z1998 u35 35) u37 37) 39) u47 47),Z6158,(R (R u39 (R (R Z1998 u35 35) u37 37) 39) u47 47),(R (R u39 (R (R Z1998 u35 35) u37 37) 39) u47 47)⟩,⟨Z2956,Z6856,Z2956,Z2956⟩⟩,⟨⟨Z466,(R Z4734 u72 72),Z466,Z466⟩,⟨Z1353,Z5426,Z1353,Z1353⟩,⟨Z2241,(R (R Z6342 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3259,Z7157,Z3259,Z3259⟩⟩,⟨⟨Z575,(R Z4840 u72 72),Z575,Z575⟩,⟨(R u29 Z1474 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2495 49),Z6496,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,(R (R Z7442 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7776 u35 35),(R u1 Z42 1)⟩,⟨Z969,(R Z5074 u20 20),Z969,Z969⟩,⟨Z1736,(R (R Z6044 u16 16) u80 80),Z1736,Z1736⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6749 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z290,Z4328,Z290,Z290⟩,⟨Z1172,(R (R Z5305 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u120 Z2070 120),Z6210,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3023 u60 60),(R (R Z6941 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z501,(R Z4754 u72 72),Z501,Z501⟩,⟨Z1383,(R Z5472 u100 100),Z1383,Z1383⟩,⟨Z2272,Z6378,Z2272,Z2272⟩,⟨(R u120 Z3310 120),(R (R (R Z7298 u16 16) u35 35) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z611,(R (R (R Z4903 u62 62) u72 72) u126 126),Z611,Z611⟩,⟨(R u93 Z1497 93),(R (R Z5700 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6544,Z2522,Z2522⟩,⟨Z3566,(R (R Z7462 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4015 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z5109,Z1031,Z1031⟩,⟨Z1830,Z6078,Z1830,Z1830⟩,⟨(R u120 Z2818 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z340,Z4419,Z340,Z340⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5339 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2170,Z6266,Z2170,Z2170⟩,⟨(R u124 Z3082 124),Z7017,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z524,(R (R (R Z4782 u62 62) u72 72) u126 126),Z524,Z524⟩,⟨Z1412,(R (R Z5530 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6416 u35 35),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,Z7361,Z3375,Z3375⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4937 u20 20),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1553,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z6578 u35 35),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3617,(R Z7538 u35 35),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨(R u93 Z1082 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z6114,Z1940,Z1940⟩,⟨(R u120 Z2887 120),(R (R Z6820 u35 35) u88 88),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z369,(R (R Z4615 u62 62) u126 126),Z369,Z369⟩,⟨Z1327,(R Z5368 u20 20),Z1327,Z1327⟩,⟨Z2217,(R (R Z6308 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3098 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z555,(R Z4804 u72 72),Z555,Z555⟩,⟨(R u124 Z1449 124),(R Z5588 u100 100),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u46 Z2447 46),(R Z6454 u88 88),(R u46 Z2447 46),(R u46 Z2447 46)⟩,⟨Z3451,(R (R Z7416 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4965,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5964,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),Z6620,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3726,(R (R Z7652 u35 35) u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7735 u35 35),(R u65 Z27 65)⟩,⟨Z931,Z5028,Z931,Z931⟩,⟨(R (R Z1657 u80 80) u88 88),Z6008,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6720,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z244,(R Z4259 u20 20),Z244,Z244⟩,⟨(R Z1145 u88 88),(R (R Z5245 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 (R (R Z2003 u35 35) u37 37) 39) u47 47),(R (R Z6176 u16 16) u80 80),(R (R u39 (R (R Z2003 u35 35) u37 37) 39) u47 47),(R (R u39 (R (R Z2003 u35 35) u37 37) 39) u47 47)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6867,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z478,(R Z4738 u72 72),Z478,Z478⟩,⟨Z1357,(R Z5433 u100 100),Z1357,Z1357⟩,⟨Z2246,Z6350,Z2246,Z2246⟩,⟨Z3264,(R (R Z7194 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z585,(R Z4850 u72 72),Z585,Z585⟩,⟨(R u93 Z1485 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6504,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,(R (R Z7446 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7785 u35 35),(R u65 Z62 65)⟩,⟨Z980,(R Z5079 u20 20),Z980,Z980⟩,⟨(R Z1759 u100 100),Z6052,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 Z2772 120),Z6761,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4363 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1192,(R Z5314 u20 20),Z1192,Z1192⟩,⟨(R u109 Z2116 109),Z6228,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),Z6951,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z505,(R (R Z4758 u72 72) u100 100),Z505,Z505⟩,⟨Z1391,Z5489,Z1391,Z1391⟩,⟨(R u124 Z2280 124),Z6386,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3320,(R (R Z7304 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z615,Z4910,Z615,Z615⟩,⟨(R u29 Z1502 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z6554,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3578,(R (R Z7472 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4041 u62 62) u72 72) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),(R (R Z5125 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,Z6086,Z1834,Z1834⟩,⟨Z2831,(R (R Z6785 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4507 u62 62) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R Z5345 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,Z6276,Z2178,Z2178⟩,⟨(R u124 Z3086 124),Z7067,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z539,(R (R Z4786 u20 20) u72 72),Z539,Z539⟩,⟨Z1419,(R (R Z5540 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6424,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3394,Z7371,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z4941 u20 20),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1557 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R Z6586 u35 35),Z2574,Z2574⟩,⟨Z3633,(R Z7604 u35 35),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4184 u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1101,(R Z5194 u20 20),Z1101,Z1101⟩,⟨Z1956,Z6126,Z1956,Z1956⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6831,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4668 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1335,(R (R Z5377 u20 20) u100 100),Z1335,Z1335⟩,⟨Z2224,(R (R (R Z6316 u16 16) u35 35) u80 80),Z2224,Z2224⟩,⟨(R u124 Z3102 124),(R Z7128 u35 35),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z559,(R Z4814 u72 72),Z559,Z559⟩,⟨Z1453,(R Z5598 u100 100),Z1453,Z1453⟩,⟨Z2467,(R Z6462 u88 88),Z2467,Z2467⟩,⟨Z3463,(R (R (R (R Z7425 u16 16) u35 35) u80 80) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z883,Z4974,Z883,Z883⟩,⟨(R u93 Z1595 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2616 113),Z6636,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3760,(R (R Z7658 u35 35) u88 88),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3842,Z7753,(R u65 Z32 65)⟩,⟨Z936,Z5050,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6018,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),Z6725,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z262,(R (R (R Z4306 u20 20) u62 62) u126 126),Z262,Z262⟩,⟨Z1154,(R (R Z5256 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u39 Z2034 39),Z6190,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2987 124),Z6882,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z489,(R Z4742 u72 72),Z489,Z489⟩,⟨Z1362,Z5442,Z1362,Z1362⟩,⟨Z2253,Z6358,Z2253,Z2253⟩,⟨(R u124 Z3296 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z593,(R (R Z4862 u72 72) u100 100),Z593,Z593⟩,⟨(R u93 Z1489 93),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6520,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R (R (R Z7454 u16 16) u35 35) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7802,(R u65 Z66 65)⟩,⟨Z1017,Z5089,Z1017,Z1017⟩,⟨Z1763,Z6062,Z1763,Z1763⟩,⟨Z2787,Z6768,Z2787,Z2787⟩⟩,⟨⟨Z298,Z4386,Z298,Z298⟩,⟨(R Z1196 u88 88),(R Z5318 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2133,Z6242,Z2133,Z2133⟩,⟨(R u124 Z3034 124),(R Z6975 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z509,(R Z4767 u72 72),Z509,Z509⟩,⟨Z1401,Z5502,Z1401,Z1401⟩,⟨(R Z2290 u100 100),Z6394,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3335,(R (R Z7334 u35 35) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4921 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z6562,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3585,(R (R Z7478 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5143,Z1042,Z1042⟩,⟨Z1838,Z6094,Z1838,Z1838⟩,⟨(R u120 Z2869 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z354,(R (R Z4548 u62 62) u126 126),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z5353 u20 20) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u110 110),Z6288,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3090 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z544,(R (R Z4790 u20 20) u72 72),Z544,Z544⟩,⟨Z1441,(R (R Z5557 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6432,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3413,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z768,(R Z4947 u20 20),Z768,Z768⟩,⟨(R u29 Z1567 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R Z6596 u35 35),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3680,(R Z7635 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z181,Z4199,Z181,Z181⟩,⟨Z1114,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1114,Z1114⟩,⟨Z1966,(R Z6136 u35 35),Z1966,Z1966⟩,⟨(R u113 Z2921 113),Z6841,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4691,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R (R Z5401 u20 20) u62 62) u126 126),Z1343,Z1343⟩,⟨Z2232,(R (R Z6324 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7136,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z563,(R Z4821 u72 72),Z563,Z563⟩,⟨(R u124 Z1457 124),(R Z5610 u100 100),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6472 u88 88),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3488,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z905 u20 20),Z4985,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1617,Z5980,Z1617,Z1617⟩,⟨(R (R Z2649 u56 56) u60 60),Z6648,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3764,(R Z7672 u88 88),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31677 ok31677)
