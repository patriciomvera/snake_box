import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s29662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 8781541992974418231352) (lf 57349)) (node (lf 303139) (lf 7895981166252251250712) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 7822320306140008218676) (lf 4094074909) (lf 4094074909)) (node (lf 6510288921) (lf 828739301008605196) (lf 6510288921) (lf 6510288921))) (node (node (lf 92919001325703) (lf 3195205) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 98966515908636) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 85221681618958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 7674728318260832927758) (lf 1843297) (lf 1843297))) (node (node (lf 5436219401) (lf 774708756306296856) (lf 5436219401) (lf 5436219401)) (node (lf 26941189365801) (lf 8265060166213724373022) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928551661581) (lf 891803996086911014) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 114360215797796) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026205551489900690) (lf 11677491246) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 7896017206044386557996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 882780298319101960) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706416484532) (lf 7305739405685070168100) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 9002902928456405270596) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 7822284261949826400280) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 864791189248278582) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627905540248) (lf 8707745985290935238668) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 1008892084881047580) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1107970729612066824) (lf 57729259986953) (lf 57729259986953)) (node (lf 106994141370981130044981282) (lf 82473304375316) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 7084333443002902364200) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 1044953871208480856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 15838576688) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560971784) (lf 1008911880586788928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543157) (lf 918828887218683948) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834291348) (lf 7674737322161552801800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974953) (lf 7969822193439333613606) (lf 974953) (lf 974953)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 9003056051943247773766) (lf 11074117765)) (node (lf 127005875314855) (lf 123155503644696) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953567420) (lf 8265042170506912530496) (lf 12953567420) (lf 12953567420)) (node (lf 1827019) (lf 7969669057857863204878) (lf 1827019) (lf 1827019))) (node (node (lf 112711552966797) (lf 3473755) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 6641602572536254922782) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013063) (lf 936826796073680910) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 7231952420594004721684) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670533) (lf 864777994370547742) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 7896026211044618059816) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 7969633025762309292040) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 135253084520516) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 117653516173379) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 7084369475098456277038) (lf 101716973658265) (lf 101716973658265)) (node (lf 122610110881991) (lf 8707502790911056789516) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007731) (lf 972885277557686320) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 7084324429206577840156) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 116561655005256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 7969741115451901263886) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 7527082316872943042590) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 13959913552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 10066722838) (lf 16443547845) (lf 16443547845))) (node (node (lf 87421443301523) (lf 11275624488) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 11274928168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 127552476479496) (lf 14295916691) (lf 14295916691)) (node (lf 15973843176) (lf 135255500439656) (lf 15973843176) (lf 15973843176))) (node (node (lf 990895282651873428) (lf 7895909108658213191704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564861) (lf 112161863598126) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 127552744914956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 1107999865461932080) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 9076734934150581715000) (lf 1204357)) (node (lf 1400995) (lf 7527055291976643887128) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 7822338320538517733428) (lf 12953559197) (lf 12953559197)) (node (lf 119311441764553) (lf 972854491231944716) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110511187370117) (lf 3211591) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402121) (lf 100066027552796) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 698140414741495816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 7674737325460087685134) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1225023082331226120) (lf 864780748853870616) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 3288719401) (lf 1008893184392675358) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082829) (lf 114359611818032) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 135250937036836) (lf 15503777959) (lf 15503777959))) (node (node (lf 1253401) (lf 954862087988478004) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 7527091331768779194412) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237781) (lf 1044909887320358920) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 8707755005684329529380) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 9002947964452679057476) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 7822320290746845429784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 918834384776822838) (lf 12819292335) (lf 12819292335)) (node (lf 1007709) (lf 8707754992490189996044) (lf 1007709) (lf 1007709))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 1062926485121359884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163))) (node (node (lf 86321931657363) (lf 954852741669879836) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 7822203205952626606120) (lf 29140480991253) (lf 29140480991253)) (node (lf 43435743043599) (lf 6789032397843495747592) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 108863999754296) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 13087801408) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953443865) (lf 1008900880974069804) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426915254295) (lf 8560226073697495678984) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815033) (lf 8707836071577133973542) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221798021) (lf 3440943) (lf 9003056061838852423768) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 7895918118056491204636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 101164599672846) (lf 1663131) (lf 1663131))) (node (node (lf 918828892453707914) (lf 3408225) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130303739076749) (lf 774706002561171486) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 738675560972320788) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 8560117993903508357140) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822122132367603810436) (lf 89620801503262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 864783492666884136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 6051198663690790535176) (lf 5436448841) (lf 5436448841)) (node (lf 1958123) (lf 129755660517446) (lf 1958123) (lf 1958123))) (node (node (lf 1286299) (lf 1597518) (lf 1286299) (lf 1286299)) (node (lf 864792845495992472) (lf 100067235512366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415255) (lf 666609713886167052) (lf 135804250415255) (lf 135804250415255)) (node (lf 16510730462) (lf 1098986069003108400) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 8264916049926136627228) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 13690847308) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338135) (lf 936826793187737614) (lf 6510338135) (lf 6510338135))) (node (node (lf 95668115988618) (lf 3285391) (lf 95668115988618) (lf 95668115988618)) (node (lf 96218744414351) (lf 7527091324072197799966) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 16509747227) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 114359276273686) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615985504407) (lf 864785697394393132) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407757334) (lf 117659019165736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 6125057697579801018376) (lf 1744981) (lf 1744981)) (node (lf 15839592656) (lf 135256305746036) (lf 15839592656) (lf 15839592656))) (node (node (lf 10551816850382935736334) (lf 711652309242986520) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 8265096203806836424750) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 6125057699778824273932) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 1098997064119550000) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 9002983986652628320312) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 7084360455804573614104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864795044384964764) (lf 1008905279020580916) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 119311441666201) (lf 1098955282677366796) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900803497552822404) (lf 3457353) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128105521160329) (lf 105563585773596) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 85221278351368) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714764496) (lf 7969930266636251168782) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10134659219) (lf 954852741401444376) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 117658348077086) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 891820488761327684) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 127554489745446) (lf 15638257865) (lf 15638257865))) (node (node (lf 31337759301641) (lf 12215148598) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558569) (lf 7822284272944942678060) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 1107960283043069960) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 9076843009546522525732) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9002983993249698086980) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 112160387203096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564847) (lf 12214452278) (lf 1564847) (lf 1564847)) (node (lf 1007691) (lf 8781623033578455236620) (lf 1007691) (lf 1007691))) (node (node (lf 5167620109) (lf 3424599) (lf 5167620109) (lf 5167620109)) (node (lf 26941055131685) (lf 6715371534432717832222) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 10403037198) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892547) (lf 118757188632596) (lf 1892547) (lf 1892547))) (node (node (lf 117108525670547) (lf 13087506460) (lf 117108525670547) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 7084360464600666636328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465414) (lf 8559919828922833928200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726093) (lf 129754720993336) (lf 15906726093) (lf 15906726093))) (node (node (lf 119307280490633) (lf 109964249645128) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 8265105209906579554348) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 6051171644292049518604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958521) (lf 891813885987192880) (lf 958521) (lf 958521)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 9076897081329353392216) (lf 2617319431)) (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 8265096213702441074752) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 118756785979406) (lf 6510321741) (lf 6510321741))) (node (node (lf 3154239499) (lf 3514795) (lf 3154239499) (lf 3154239499)) (node (lf 1062952877763674252) (lf 7084333437505344225310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455598217) (lf 738675561106538518) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 8560172037099036901396) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230220957885309060) (lf 10940039198) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 7822320299542938452008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 90169080578056) (lf 14027432137) (lf 14027432137)) (node (lf 1958063) (lf 127557308317776) (lf 1958063) (lf 1958063))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 7822284274044454305838) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 90169349013516) (lf 135804116066455) (lf 135804116066455)) (node (lf 135255903944894) (lf 1044943972181000240) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 7527055294175667142684) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 14227767374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054815) (lf 1098956382188994574) (lf 6376054815) (lf 6376054815))) (node (node (lf 3288457229) (lf 3449251) (lf 3288457229) (lf 3288457229)) (node (lf 131404458746023) (lf 7379562407478526738462) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302214667) (lf 90170355744804) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 972859988790083606) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782161559) (lf 819750800632234030) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 7527055302971760164908) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610133) (lf 8560027915313891016712) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 8560036937906308562980) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 6641584554839210524696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 53332287332425) (lf 8707601870102859120652) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457291) (lf 7969876246530466807864) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 9076897063737167347768) (lf 1335435)) (node (lf 95119098552453) (lf 98966247473176) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 8265105214304626065460) (lf 4362592287) (lf 4362592287)) (node (lf 123709622395033) (lf 7674674273965792755724) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 900812294652502148) (lf 3359055) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1044936279962468488) (lf 918820091125661724) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874311) (lf 972862740790706184) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709823844560) (lf 8707836058382994440206) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 14161207443) (lf 756694358065217564) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 7527046293573482151976) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629901) (lf 936857584546742342) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638012073) (lf 13288128560) (lf 15638012073) (lf 15638012073))) (node (node (lf 48932092846101) (lf 105558351306816) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655849) (lf 900814488709169196) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 7305793433487435923464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974965) (lf 972868784883105830) (lf 974965) (lf 974965)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 9002947965552190685254) (lf 10000343173)) (node (lf 100617059377319) (lf 8265096191712208519192) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568176) (lf 123157516910646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810643) (lf 82472901722126) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093899) (lf 3211609) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 756691604051656734) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 78073580355598) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 6125057704176870785044) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190661) (lf 878297595452440606) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 7084369471799921393704) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644899552838074382) (lf 6789041405042750504968) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 114362363281476) (lf 15906676909) (lf 15906676909))) (node (node (lf 972861642219094152) (lf 112155421147203) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 810743595673223214) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 7231763265011608305676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 860249) (lf 1062950674377408560) (lf 860249) (lf 860249)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 8264898035527627112476) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 918844280381472840) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 738668407435853838) (lf 6241755165) (lf 6241755165))) (node (node (lf 5301985295) (lf 3211625) (lf 5301985295) (lf 5301985295)) (node (lf 26941189316623) (lf 7895990176750040891422) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668971721) (lf 1007664) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 8560226080294565445652) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447000599) (lf 878297596123529256) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 7822338313941447966760) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (node (lf 16040960209) (lf 134154915053656) (lf 16040960209) (lf 16040960209))) (node (node (lf 10478164998020038606860) (lf 15033983072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 7896107279136445759534) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 107761535320076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 1107994367903711280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2751668233) (lf 3473729) (lf 2751668233) (lf 2751668233)) (node (lf 57728185999369) (lf 7379508363183486566428) (lf 57728185999369) (lf 57728185999369)) (node (lf 47834058006599) (lf 8265105231896812109908) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321375) (lf 7969822180245194080270) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436219407) (lf 3383707) (lf 5436219407) (lf 5436219407)) (node (lf 1071952929991475342) (lf 105563719991326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1053954476615417994) (lf 972867689868099620) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171532423) (lf 918829986596020270) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 95669054717996) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 7969741112153366380552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 972867685371478052) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999886538786652302) (lf 8264898033328603856920) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 8265006135112823734324) (lf 4362575925) (lf 4362575925)) (node (lf 48933972287513) (lf 7231871351402665394188) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457297) (lf 7674737348549831868472) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 7969930289725995352120) (lf 77978150488493595035746308)) (node (lf 319523) (lf 94568200896536) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 8265042163909842763828) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 882782497342357516) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187370119) (lf 3293509) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 7527091322972686172188) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575462789314) (lf 10402881584) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510321753) (lf 7969876223440722624526) (lf 6510321753) (lf 6510321753))) (node (node (lf 1225005487863463944) (lf 878297595049787416) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737416622125) (lf 112160789856286) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 936839992360697894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 118758262374436) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026202252887867526) (lf 819754099167117364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 8264952087519248678956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 891787497708060680) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 7969822192339821985828) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3522847) (lf 9076689904751377694788) (lf 1089541)) (node (lf 6641602578041397330052) (lf 8265006119719660945432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 8265006136212335362102) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 9002893890470824935436) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3375445) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 10469621788) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 10403020812) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 90169885884436) (lf 1892581) (lf 1892581))) (node (node (lf 46732801155093) (lf 864780749122306076) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 7379481348182792060968) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806791) (lf 5239505895649074839560) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 16375513136) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122774184073) (lf 1008913531800387648) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 7822338316140471222316) (lf 31339638497305) (lf 31339638497305)) (node (lf 1761367) (lf 7969885227341442498568) (lf 1761367) (lf 1761367)) (node (lf 974937) (lf 8560118003799113007142) (lf 974937) (lf 974937)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8560262142076933308496) (lf 13221601413)) (node (lf 100617059360903) (lf 6346391615862070296604) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953567416) (lf 109964048269376) (lf 12953567416) (lf 12953567416)) (node (lf 1826971) (lf 90169483231246) (lf 1826971) (lf 1826971))) (node (node (lf 774704907278172292) (lf 3539291) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125901) (lf 7084324430306089467934) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 972862741193359374) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 7305739396888977145876) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136348821) (lf 900806791725080606) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 8264961092519480180776) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412361) (lf 8559928836122088685576) (lf 53331750412361) (lf 53331750412361)) (node (lf 1648378493627318350) (lf 114362497499206) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 237595) (lf 123151745400899) (lf 237595) (lf 237595)) (node (lf 106115288604825) (lf 7527091332868290822190) (lf 106115288604825) (lf 106115288604825)) (node (lf 122610110881943) (lf 8781289767206029213708) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007723) (lf 1044942872669356080) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 7379472334386467536924) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 117661166649416) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 828740400520232974) (lf 14832803997) (lf 14832803997))) (node (node (lf 783713206178758790) (lf 3309933) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91276186993368266130636814) (lf 810734799580200990) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 15570526312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 101165136543766) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615582834835) (lf 783720904101576748) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 8265096200508301541416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 129751499767816) (lf 16309215443) (lf 16309215443)) (node (lf 130857723298000) (lf 134156257230956) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 990895282651873420) (lf 8264843990133075312664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 963865983540903982) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 129751768203276) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 1044953867785797680) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 8560262128882793775160) (lf 1335429)) (node (lf 1466531) (lf 7895990173451506008088) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 8265060178308352278580) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764505) (lf 1044912086343614476) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 110512261111941) (lf 3227975) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168319113) (lf 7527136358968959959068) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 10402988040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025179345) (lf 7969885230639977381902) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1225023082331209736) (lf 918841536568459288) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4362477615) (lf 10603839518) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 118757658394672) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 11140464678) (lf 1908841) (lf 1908841))) (node (node (lf 13745439023113) (lf 12080930868) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813353) (lf 100067101294636) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771141) (lf 1062924286098276360) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 8707836070477622345764) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 8560262135479863541828) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 7896107267041817853976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 112162400469046) (lf 12819292319) (lf 12819292319)) (node (lf 1007711) (lf 8707800028486463782924) (lf 1007711) (lf 1007711))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 123155772080156) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 1098963530625744908) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131))) (node (node (lf 99516071190675) (lf 963856087936163868) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 8264925063722461151272) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271330887) (lf 7231754255613330292744) (lf 61029271330887) (lf 61029271330887)) (node (lf 1639370194860933196) (lf 114361557975096) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 119307280507017) (lf 918844280247222339) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543145) (lf 11543363628) (lf 4362543145) (lf 4362543145)) (node (lf 47834326425623) (lf 8560262102494514708488) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986683961) (lf 8781623047872106397734) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1105927) (lf 3457327) (lf 9076843038133824847960) (lf 1105927)) (node (lf 8486285992611741450374) (lf 8264852999531353325596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 1008911876090347584) (lf 614467) (lf 614467)) (node (lf 999920077649821850) (lf 107761669537806) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 7895981169550786134046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 85222083657748) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 9002839851673342902292) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230220957885309074) (lf 86866653634590) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 7822284270745919422504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 6124985639985762959368) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 130855172161606) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 1008922875703066708) (lf 1302683) (lf 1302683)) (node (lf 833265998702641304) (lf 7379562416274619760686) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116164807) (lf 82472767504396) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510730430) (lf 1107993268392067120) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 94568469331996) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338127) (lf 972855590743572494) (lf 6510338127) (lf 6510338127))) (node (node (lf 95668115988614) (lf 3342703) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384971431) (lf 819741998834958366) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 16510050422) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 118757322850326) (lf 7047274567) (lf 7047274567))) (node (node (lf 118208171548823) (lf 900814488306286627) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 123156577386536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135158341) (lf 738665108900970504) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 747687701318516772) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960965571011592206) (lf 7822131139562495524888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 116559910174766) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 7231862344203410636812) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 1099005860212703280) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 9076770962947600744504) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 7379508360984463310872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 12080234548) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 1107962482066325516) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 900812293645844612) (lf 3539273) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 828755251310133384) (lf 7527172387765978988572) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 882790748243132424) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709958095064) (lf 8560226076996030562318) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 12013707411) (lf 10939990040) (lf 12013707411) (lf 12013707411)) (node (lf 4362477609) (lf 123155906297886) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323533) (lf 936856485035114564) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257833) (lf 135251071254566) (lf 15638257833) (lf 15638257833))) (node (node (lf 48929945346057) (lf 12214362166) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 8265006130714777223212) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 7305739390291907379208) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 828753594659766310) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 963853888912998424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564831) (lf 8265096208204882935862) (lf 1564831) (lf 1564831)) (node (lf 614427) (lf 9002983962463372509196) (lf 614427) (lf 614427))) (node (node (lf 5167751181) (lf 3473751) (lf 5167751181) (lf 5167751181)) (node (lf 33538393350181) (lf 7084306415907579953182) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 738675560569667598) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 129752305074196) (lf 1892515) (lf 1892515))) (node (node (lf 86321931657349) (lf 878294296917508126) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 7379508369780556333096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100948774286038799349235726) (lf 78074452492296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726061) (lf 134152767569976) (lf 15906726061) (lf 15906726061))) (node (node (lf 119309428007061) (lf 13423108168) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974313) (lf 117659287601196) (lf 101717107974313) (lf 101717107974313)) (node (lf 103366625961301253300994070) (lf 6124958620587021942796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 936849882931986480) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 9076897090125446414440) (lf 4764803079)) (node (lf 26940786663461) (lf 7084306414808068325404) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 127552879132686) (lf 6510321693) (lf 6510321693))) (node (node (lf 5301723147) (lf 3539297) (lf 5301723147) (lf 5301723147)) (node (lf 8707709974640019669132) (lf 7379481342685233922078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 936833944711200790) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 7674737328758622568468) (lf 15906709733) (lf 15906709733))) (node (node (lf 1237015) (lf 10603749406) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 7896107275837910876200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 91268592222216) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 134154378182736) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478020865789331144716) (lf 14362001475) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 8265006131814288850990) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 91268860657676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 794689) (lf 1062958370958917680) (lf 794689) (lf 794689)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 7895990175650529263644) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 1008923970718318670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6375989279) (lf 1107963581577953294) (lf 6375989279) (lf 6375989279))) (node (node (lf 5435940877) (lf 3187075) (lf 5435940877) (lf 5435940877)) (node (lf 131403384938639) (lf 7527136360068471586846) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 828752501791981604) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 7674674279463350894614) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615985488019) (lf 878301994572759086) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 7822203208151649861676) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 9002749773083725561864) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 9002758795676143108132) (lf 16309182643) (lf 16309182643))) (node (node (lf 105014031999119) (lf 6715371531134182948888) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 7084369478396991160372) (lf 1400987) (lf 1400987)) (node (lf 6510288981) (lf 9002749775282748817420) (lf 6510288981) (lf 6510288981)) (node (lf 3375377) (lf 8560172056890246201400) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 7674737355146901635140) (lf 1597579)) (node (lf 125905692598437) (lf 7084369463003828371480) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905638600) (lf 7305793435686459179020) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 1044936279962452104) (lf 7822338307344378200092) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453641) (lf 1044920334828765192) (lf 44535120453641) (lf 44535120453641)) (node (lf 843877) (lf 8781623034677966864398) (lf 843877) (lf 843877))) (node (node (lf 7748434236364146507923) (lf 878294296783290396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8264916056523206393896) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1071965573368102982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 13959299120) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48932092846089) (lf 107215269249088) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655833) (lf 7822320301741961707564) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913385) (lf 1044926379994775590) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 8560262136579375169606) (lf 11074084997)) (node (lf 96218610196615) (lf 116558433779736) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115624304824) (lf 7527172407557188288576) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810635) (lf 675618012652552206) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 8264898036627138740254) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 882790748645785614) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 738671705970737172) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235077) (lf 819744752982736926) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447589) (lf 7379517376979811090472) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 7231763262812585050120) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 118760409858116) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667668) (lf 13691543628) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107875993) (lf 7896017207143898185774) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441748167) (lf 7305550241306580729868) (lf 119311441748167) (lf 119311441748167)) (node (lf 860217) (lf 1098979471933243440) (lf 860217) (lf 860217)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061863) (lf 92369446043676) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943860034904130) (lf 112163608428616) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305045) (lf 6789140487533087719438) (lf 15101305045) (lf 15101305045))) (node (node (lf 43433863536651) (lf 3309929) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026184060967) (lf 8264925058224903012382) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013001) (lf 13154607172) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 9002947938064399990804) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832446984211) (lf 810740302842593320) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 8265060171711282511912) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 108860778528776) (lf 5704933395) (lf 5704933395)) (node (lf 16040927441) (lf 135254426697816) (lf 16040927441) (lf 16040927441))) (node (node (lf 85837127663780156267462668) (lf 6346382606463792283672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 109962840309806) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061472918) (lf 108861046964236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 972891874627551280) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899151881) (lf 3506497) (lf 4899151881) (lf 4899151881)) (node (lf 89464347826477860678582308) (lf 7527082315773431414812) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 47833655336967) (lf 117661971955796) (lf 47833655336967) (lf 47833655336967)) (node (lf 1827031) (lf 8560117990604973473806) (lf 1827031) (lf 1827031))) (node (node (lf 3288440841) (lf 734172511369134104) (lf 3288440841) (lf 3288440841)) (node (lf 1071961176664260750) (lf 900806792127774750) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679437) (lf 1044925283906158628) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 11006246948) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782210711) (lf 95668451000366) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 6715425585324827770924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 8560036922513145774088) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 1044925280483147812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 999903581552459926) (lf 92369177608216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 105565196386356) (lf 4362575917) (lf 4362575917)) (node (lf 5973385241) (lf 7305658327697637818380) (lf 5973385241) (lf 5973385241)) (node (lf 3490065) (lf 7969885253729721565240) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1106053) (lf 3375385) (lf 8560226100085774745656) (lf 1106053)) (node (lf 1351843) (lf 6715398552731947221016) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 109963242962996) (lf 12953559221) (lf 12953559221)) (node (lf 103971162662587912732344344) (lf 891789696731316236) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 110512261111943) (lf 3342661) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335497) (lf 819740899323330588) (lf 101716168335497) (lf 101716168335497)) (node (lf 963880284776317062) (lf 698136016694919176) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6510321745) (lf 8560172033800502018062) (lf 6510321745) (lf 6510321745))) (node (node (lf 1225023080049508360) (lf 810737553325326360) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3288719405) (lf 954849988058923038) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 107762541953072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 127554355527716) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900678) (lf 864790095440904244) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237829) (lf 936823494652854280) (lf 121510599237829) (lf 121510599237829)) (node (lf 1103514964915290292) (lf 8560118002699601379364) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 7969930296323065118788) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 105563317338136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 105565330604086) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 7674737324360576057356) (lf 761939) (lf 761939))) (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 8265096193911231774748) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 85221546786828) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 91269397528596) (lf 1925349) (lf 1925349))) (node (node (lf 46732801187861) (lf 900805692213452828) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7527055300772736909352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523106831) (lf 76974940848136) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 16509747248) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462613) (lf 12886237248) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639465) (lf 8265060173910305767468) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254343) (lf 8560181037701221892104) (lf 65426915254343) (lf 65426915254343)) (node (lf 974905) (lf 7969876236634862157862) (lf 974905) (lf 974905)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 9003056057440805912656) (lf 11074183301)) (node (lf 127005875364007) (lf 7526983236581629083676) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953551032) (lf 918839882334961728) (lf 12953551032) (lf 12953551032)) (node (lf 1728715) (lf 91268994875406) (lf 1728715) (lf 1728715))) (node (node (lf 918820095354028164) (lf 3318163) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103915460010125) (lf 7379472335485979164702) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 1044920335231418382) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 7674674278363839266836) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136283269) (lf 918821190502998046) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 100066832859176) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465225) (lf 8781289765007005958152) (lf 5436465225) (lf 5436465225)) (node (lf 1648378493627318318) (lf 118760544075846) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 253979) (lf 1335374) (lf 253979) (lf 253979)) (node (lf 7084382990303170461848) (lf 819750794927980590) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804250415303) (lf 9002650696090946486284) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577847519) (lf 1062957271447273520) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 774704903049543708) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 123158724870216) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 882783596853985294) (lf 14832738461) (lf 14832738461))) (node (node (lf 86871016292486) (lf 3162479) (lf 86871016292486) (lf 86871016292486)) (node (lf 91277957943850287122169894) (lf 8264952079822667284510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 15838961772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 107762206408726) (lf 15369543845) (lf 15369543845))) (node (node (lf 118207768879251) (lf 878297596391964716) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 116559507521576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 134149546344456) (lf 14430134419) (lf 14430134419)) (node (lf 15973843152) (lf 135255768875116) (lf 15973843152) (lf 15973843152))) (node (node (lf 8117414155484147122316) (lf 85772107743256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 1008901980485697582) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 134149814779916) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 1062968266563715120) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 8707836081472738623544) (lf 1597573)) (node (lf 1351717) (lf 95667712540696) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 112162266251316) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509769) (lf 1062926485121531916) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110512261243017) (lf 3293511) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 7822284264148849655836) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 738675560167014408) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 8560181040999756775438) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1543675923) (lf 83568118751256) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 116558836432926) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510062301381) (lf 127553751547952) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047028777) (lf 101166210285606) (lf 7047028777) (lf 7047028777))) (node (node (lf 31337759301653) (lf 12080144436) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 7527136367765052981292) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307415701) (lf 1071931485487235080) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880279) (lf 8781623046772594769956) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 8707836088069808390212) (lf 2483134469)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 963870381587415094) (lf 1564855) (lf 1564855)) (node (lf 778267) (lf 8560262104693537964044) (lf 778267) (lf 778267))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 6346436652957855711262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 698139315632504846) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 108861583835156) (lf 1925351) (lf 1925351))) (node (node (lf 117108257235091) (lf 10940022812) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 95668786282536) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232104501263) (lf 7305541231908302716936) (lf 52232104501263) (lf 52232104501263)) (node (lf 1639370194860933164) (lf 118759604551736) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 119309428007063) (lf 109962102161480) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543129) (lf 7896161321232462676012) (lf 4362543129) (lf 4362543129)) (node (lf 52232641372183) (lf 9003056017858387312648) (lf 52232641372183) (lf 52232641372183)) (node (lf 958569) (lf 9002983976757023670310) (lf 958569) (lf 958569)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 8781713147352444665944) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 86871887822876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 12885540928) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707908) (lf 3473761) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062952877763674276) (lf 8264916051025648255006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013061) (lf 882790749048438804) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 7305793440084505690132) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822230218758660702340) (lf 107212987547678) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 8265006128515753967656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 6789068426640514777096) (lf 6510223433) (lf 6510223433)) (node (lf 1958119) (lf 134153707094086) (lf 1958119) (lf 1958119))) (node (node (lf 1269907) (lf 14228414548) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 7527136368864564609070) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804116164759) (lf 675616913140924428) (lf 135804116164759) (lf 135804116164759)) (node (lf 16510599358) (lf 936857579513495600) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 6641611578635998052380) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 117661435084876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338079) (lf 1044913185855242254) (lf 6510338079) (lf 6510338079))) (node (node (lf 783713206178758790) (lf 3482023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971407) (lf 8264961087021922041886) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 16509788278) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 127553416003606) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615582834823) (lf 11544059948) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 6641611587432091074604) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 6789140484234552836104) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 6789149506826970382372) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399830) (lf 7895918115857467949080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 8265105211006091182126) (lf 1564827) (lf 1564827)) (node (lf 48934106505241) (lf 7305649320498383061004) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 7305793459875714990136) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 9003056044246666379320) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 810731501045317656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 8265096207105371308084) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493337) (lf 7231952416195958210572) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7379454317793297612932) (lf 3391821) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962468516) (lf 7822320292945868685340) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 891797947497889800) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709958095056) (lf 9002947934765865107470) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14161191059) (lf 10201096216) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681343016) (lf 6420241649148895789096) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121509793800333) (lf 972885282054144068) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241481) (lf 12348489776) (lf 15638241481) (lf 15638241481))) (node (node (lf 31337759285257) (lf 900825483422752832) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 105564659515436) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 7674674271766769500168) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 882796790993518630) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 7969930297422576746566) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 10201186328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 104576584825608356753915930) (lf 9003074034455920082956) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217805837) (lf 3490135) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 7379454321087469649950) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 747682759824424974) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990891) (lf 134150351650836) (lf 1990891) (lf 1990891))) (node (node (lf 99516339658901) (lf 783715955963707422) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 8264952085320225423400) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465358) (lf 6124958618387998687240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 135252279214136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007049) (lf 13422362691) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 123156845821996) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151126) (lf 639588116121894924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 972878680487821360) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174565) (lf 7527028272577902870556) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 134149948997646) (lf 6241820749) (lf 6241820749))) (node (node (lf 3154370575) (lf 3162467) (lf 3154370575) (lf 3154370575)) (node (lf 1062952877763625100) (lf 783713201815928862) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 11007123492) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 7969885233938512265236) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650343447) (lf 774711505823563816) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 109962437656616) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 9127198728) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 135253889826896) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 105564793733166) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 9395634188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 1071965570347876400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 8264925057125391384604) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 14362001486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321431) (lf 7305739393590442262542) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288457225) (lf 3219847) (lf 3288457225) (lf 3288457225)) (node (lf 855780147877691534) (lf 864777995108745246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980235) (lf 882795697320525860) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 7969930271034297679894) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 864786796906020910) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 7895990184446622285868) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 747672308155727880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 828752495148138532) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 7084306412609045069848) (lf 122606218043535) (lf 122606218043535)) (node (lf 855787295240175770) (lf 8264961099116549947444) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287332377) (lf 747674507178983436) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408145) (lf 9002893914660080746552) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 7969885260326791331908) (lf 1335443)) (node (lf 125905424130181) (lf 8264961083723387158552) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228309023) (lf 123157382692916) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905638552) (lf 7969876222341210996748) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1006739467) (lf 3440975) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 1071941932593037320) (lf 57730333745223) (lf 57730333745223)) (node (lf 827427) (lf 9002983963562884136974) (lf 827427) (lf 827427))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 94569274638376) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1044949473161969744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 14496235568) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560988180) (lf 954870336271843392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 7896107278036934131756) (lf 35737953542185) (lf 35737953542185)) (node (lf 9002984002601856041108) (lf 7969876220142187741192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913369) (lf 1098969576328527910) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 8707836089169320017990) (lf 13221568645)) (node (lf 127005338443943) (lf 8265105198911463276568) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 900825483825446976) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810587) (lf 7305586271203111387150) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 92369580261406) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 891797947900542990) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 7305649324896429572116) (lf 1990819) (lf 1990819))) (node (node (lf 117110136316053) (lf 878301993499017246) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 7527091329569755938856) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523156041) (lf 7305550239107557474312) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 127556503011396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 972878684850667656) (lf 13690830915) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703145) (lf 8264952088618760306734) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804250415315) (lf 7969633027961332547596) (lf 135804250415315) (lf 135804250415315)) (node (lf 729145) (lf 891820483057057840) (lf 729145) (lf 729145)))) (node (node (node (lf 4764917767) (lf 3506485) (lf 4764917767) (lf 4764917767)) (node (lf 26940786663433) (lf 6420241642551826022428) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 1008916274136858696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 747675606690611214) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863667727) (lf 3342697) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 13154345028) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 90170020102166) (lf 15906676933) (lf 15906676933))) (node (node (lf 47832447049751) (lf 900812295390167080) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 112161460944936) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 114358336749576) (lf 14430150867) (lf 14430150867)) (node (lf 15906709713) (lf 130857453863016) (lf 15906709713) (lf 15906709713))) (node (node (lf 846763051944411276) (lf 7379400274593406222360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 918829986730311726) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 114358605185036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 1062963868517138480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899282953) (lf 3547567) (lf 4899282953) (lf 4899282953)) (node (lf 89464347826477860678565896) (lf 810733700068573212) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967038111) (lf 9002839848374808018958) (lf 14967038111) (lf 14967038111))) (node (node (lf 5435924489) (lf 702645109250031640) (lf 5435924489) (lf 5435924489)) (node (lf 1071961176664227982) (lf 109961766567966) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 1098968479434702884) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 101166076067876) (lf 15638257831) (lf 15638257831))) (node (node (lf 6715326495144419672198) (lf 107214061289518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 7379508371979579588652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 9002758780282980319240) (lf 134704738771155) (lf 134704738771155)) (node (lf 134706416615636) (lf 1098968476816900132) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459918) (lf 7527046284777389129752) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575901) (lf 7527172400960118521908) (lf 4362575901) (lf 4362575901)) (node (lf 6510288969) (lf 7969741114352389636108) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 8560181064089500958776) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1138821) (lf 3408153) (lf 9002947957855609290808) (lf 1138821)) (node (lf 1368227) (lf 7379481339386699038744) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 918833285265195060) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509781) (lf 936825693676109836) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 92919001325701) (lf 3162439) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160359) (lf 8264961085922410414108) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035937878814244998) (lf 698139315229851656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510288977) (lf 9002893891570336563214) (lf 6510288977) (lf 6510288977))) (node (node (lf 1225023082331226124) (lf 819744752580083736) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 35737416622121) (lf 963857187447881758) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082885) (lf 108862053597232) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026205551422750854) (lf 98961281540148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 134705007239381) (lf 972852292208689160) (lf 134705007239381) (lf 134705007239381)) (node (lf 134705476960436) (lf 7969885242734605287460) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 8560226106682844512324) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 900803493592891416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581247) (lf 109963377180726) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 7969885229540465754124) (lf 761931) (lf 761931))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 936833944040112140) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 9932505108) (lf 1990885) (lf 1990885))) (node (node (lf 83418980840614172431630340) (lf 85767142006812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 783718699374067752) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 630578717843881992) (lf 61028197556295) (lf 61028197556295)) (node (lf 1071986469458493610) (lf 107764488110136) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307280507029) (lf 12885450816) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 112161729380396) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 7969930263337716285448) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 7969930279830390702118) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 9076897076931306881104) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 711654508266242076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 9529851918) (lf 1728667) (lf 1728667))) (node (node (lf 918828891447050372) (lf 3375457) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 7969822183543728963604) (lf 7047258149) (lf 7047258149))) (node (node (lf 6641530511650192507012) (lf 918841536971112478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 7527136365566029725736) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223439) (lf 81372987424776) (lf 6510223439) (lf 6510223439)) (node (lf 13503516619794991923246) (lf 127556637229126) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221203) (lf 639043) (lf 221203) (lf 221203)) (node (lf 864792845495992488) (lf 8264961095818015064110) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 81373255860236) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577847487) (lf 1071964470836232240) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061861) (lf 7895981168451274506268) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 1008918473160114252) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826911) (lf 891790796242944014) (lf 1826911) (lf 1826911))) (node (node (lf 95667109314694) (lf 3244399) (lf 95667109314694) (lf 95667109314694)) (node (lf 91277957943850287122169870) (lf 98966650126366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 16375832692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 108861718052886) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87421443301511) (lf 810742501865848876) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104703966975552176150) (lf 8265105207707556298792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 135249057988616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15973810384) (lf 135255903092846) (lf 15973810384) (lf 15973810384))) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 11677581358) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 135249326424076) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 1071975465952673840) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 8781623057767711047736) (lf 1138823)) (node (lf 29140078370853) (lf 6715425574329711493144) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 954862082686828596) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509721) (lf 1071933684510490636) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 756688309476966532) (lf 3342663) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447385737) (lf 8265006121918684200988) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 747682759421771784) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 9002902898769591320590) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 82814444134824463330082835) (lf 107212584894488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703017) (lf 8265105202209998159902) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323589) (lf 130852286480432) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 108862791794726) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945346069) (lf 864791194952532022) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655861) (lf 864785691690139692) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 1098953083654111240) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 9002983975657512042532) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 30239724216359) (lf 7896125281440327368728) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 1008906378532208694) (lf 12819226783) (lf 12819226783)) (node (lf 680011) (lf 8707836057283482812428) (lf 680011) (lf 680011))) (node (node (lf 3020136461) (lf 3408215) (lf 3020136461) (lf 3020136461)) (node (lf 1417261) (lf 6420223629252828135454) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 698140415144149006) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 114359142055956) (lf 1990887) (lf 1990887))) (node (node (lf 99516339626131) (lf 10469531676) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 6715425583125804515368) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197523471) (lf 7969624018563054534664) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429720636300764741676) (lf 127555697705016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094446217) (lf 109956397858883) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 8265096202707324796972) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 78074720927756) (lf 65426780905495) (lf 65426780905495)) (node (lf 958553) (lf 882806686598234160) (lf 958553) (lf 958553)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 9003074076237361938520) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 6346436651858344083484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 7896161332227578953792) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 114358739402766) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 94568603549726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035269) (lf 936833944576983060) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 7674728321559367811092) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957683957892) (lf 1008893184392585246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 105564391079976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 82472499068936) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 135253218738246) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 14227767363) (lf 1269899) (lf 1269899)) (node (lf 864792845361676440) (lf 864786791201767470) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804653068487) (lf 7231799293808627335180) (lf 135804653068487) (lf 135804653068487)) (node (lf 15973728446) (lf 972886377069330480) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 7084333436405832597532) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 123158993305676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054863) (lf 1062927584633159694) (lf 6376054863) (lf 6376054863))) (node (node (lf 1006739465) (lf 3252619) (lf 1006739465) (lf 1006739465)) (node (lf 105015105872015) (lf 100066161770526) (lf 105015105872015) (lf 105015105872015)) (node (lf 7181295691) (lf 747687708499165220) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 135249997512726) (lf 7449927751) (lf 7449927751))) (node (node (lf 118207768879239) (lf 11543273516) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 7084333445201925619756) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 7969732104954111623176) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 7969741127546529169444) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399822) (lf 86871619387416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 117659421818926) (lf 1466539) (lf 1466539)) (node (lf 5973401625) (lf 7969732107153134878732) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 7674728341350577111096) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 9076843020541638803512) (lf 1204363)) (node (lf 99517413531813) (lf 8264952076524132401176) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 116560312827956) (lf 4362592303) (lf 4362592303)) (node (lf 119311307448473) (lf 7305739392490930634764) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 900812294652502150) (lf 3457357) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1044928033423917192) (lf 109961632350236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852103) (lf 936833943771676680) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709958062288) (lf 8560262105793049591822) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 12013723795) (lf 711654507528044572) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7084324435803647606824) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1044942876092203076) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241449) (lf 13153894448) (lf 15638241449) (lf 15638241449))) (node (node (lf 48929945329673) (lf 918839888039215168) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 7527172396562072010796) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 8560117987306438590472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 936839987327270950) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 8560226107782356140102) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 7896161310237346398232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 117659958689846) (lf 4362543153) (lf 4362543153)) (node (lf 1827037) (lf 81373390077966) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049483) (lf 3539287) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 7527028273677414498334) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 85221681004558) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 135249863294996) (lf 1925315) (lf 1925315))) (node (node (lf 117108525703317) (lf 783713201077731358) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740181) (lf 98967321215016) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929432590) (lf 639585917098639368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 108864805060676) (lf 15906676941) (lf 15906676941))) (node (node (lf 828746454143238280) (lf 13423370312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719529) (lf 7084360467899201519662) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511405016791359471638) (lf 6789041407241773760524) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852466233) (lf 1044936275599491120) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 7822176177757792567324) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 123158187999296) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 135249460641806) (lf 6241820701) (lf 6241820701))) (node (node (lf 5301854223) (lf 3178857) (lf 5301854223) (lf 5301854223)) (node (lf 1433647) (lf 7822203200455068467230) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1269808) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 8560181044298291658772) (lf 15638241477) (lf 15638241477))) (node (node (lf 47830836387863) (lf 878296496611885096) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796967) (lf 918826688195428392) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 101164197019656) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040960233) (lf 127557845188696) (lf 16040960233) (lf 16040960233))) (node (node (lf 10478164998020038606868) (lf 15033172035) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 900815588220796974) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 101164465455116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 1098987168514752560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 95667980976156) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 15033172046) (lf 1630279) (lf 1630279)) (node (lf 1843423) (lf 7674674275065304383502) (lf 1843423) (lf 1843423))) (node (node (lf 5435940873) (lf 3416479) (lf 5435940873) (lf 5435940873)) (node (lf 1071961176664260774) (lf 8265006123018195828766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772246155) (lf 891802896575283236) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 8781623039076013375510) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985488007) (lf 864786790463569966) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762089264516544363790356) (lf 6789149491433807593480) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 891802890870849572) (lf 7852433461) (lf 7852433461))) (node (node (lf 855771350710796430) (lf 7379454317788934766616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 6789149493632830849036) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 9076680890955053170744) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597587) (lf 3473695) (lf 8560181070686570725444) (lf 1597587)) (node (lf 99517413499013) (lf 100065759117336) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7527136373262611120182) (lf 4228243487) (lf 4228243487)) (node (lf 977398781112287384) (lf 8560172032700990390284) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 80396297311661228071944203) (lf 3457359) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 112160655638556) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 1098963530357309448) (lf 48933166964745) (lf 48933166964745)) (node (lf 876647) (lf 9003056021156922195982) (lf 876647) (lf 876647))) (node (node (lf 29139004497941) (lf 774704902311346204) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 6641611585233067819048) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 1071971070926241872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 15570108464) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560988168) (lf 963877535526600768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 109962706092076) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 8560172030501967134728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 7305739406784581795878) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 9002983994349209714758) (lf 10000375941)) (node (lf 100616656707719) (lf 117657945423896) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 7896107289032050409536) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827027) (lf 7674521152677973508110) (lf 1827027) (lf 1827027))) (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 6420241643651337650206) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 936833944174329870) (lf 110514274869385) (lf 110514274869385)) (node (lf 8929278100447367282850) (lf 972858889278455828) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626117) (lf 864780749256523806) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 819747496393097256) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412365) (lf 7674485120582419595272) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 134153572876356) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850651272) (lf 13691805772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703129) (lf 98967723868206) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748119) (lf 8559928838321111941132) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 936856480001851440) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128487) (lf 6715389547731715719196) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 13422411848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304989) (lf 7305658328797149446158) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911371) (lf 3195245) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810471) (lf 7379508364282998194206) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 13288824902) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 91269531746326) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546404981246148614) (lf 107213658636328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 1008898681950814248) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 118756383326216) (lf 16309199059) (lf 16309199059)) (node (lf 130857723298000) (lf 134155988795496) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 990878240020267148) (lf 7526974227183351070744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 8265060175009817395246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 118756651761676) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 1098992666072973360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869319544422404) (lf 3178821) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168335525) (lf 8264952078723155656732) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1826975) (lf 7305793436785970806798) (lf 1826975) (lf 1826975))) (node (node (lf 5436219405) (lf 756694357796782104) (lf 5436219405) (lf 5436219405)) (node (lf 8781505959233624260750) (lf 918821190637289502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 91269867372582) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527))) (node (node (lf 7895918115861830975622) (lf 11678277678) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 7527082324569524437036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530389) (lf 828737101985349640) (lf 119311307530389) (lf 119311307530389)) (node (lf 134706416615604) (lf 7231952429390097743908) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8191210140077751713934) (lf 7822194189957278826520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 900818886755680308) (lf 4094074925) (lf 4094074925)) (node (lf 53332287234073) (lf 8707610877302113878028) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522835) (lf 8707755016679445807160) (lf 3522835) (lf 3522835)))))))
set_option maxRecDepth 524288 in
private def p29662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46de44685c3046546d646b870ea36710cc8d8c67f03f546be2c68148a35b42dc44445c3918a20da2dfc5c30b7e192a8d5d12711ad46a616d8232a257111c366856d08bd176e22884bf225517662ec863f0bb5432603990c8a34f182c8d2c55d0bad468e3b586e10d7d46862b7845ea33f1b842c5912ca0eb113c83a519186be4642379c6f30b5e11fa3f6c8c50fd946760d5806301290e0e382806709110e061c083e90705466e01b915aa3331b5438d5191840646428cbc5c709114656004800502f9464e002817ea3231bb402d823489071144241518f8522137c04b435380da121a1a7c35307c60d3a8c6c65b0cea1a4285ac0732169462e0b5867d0bad462609b86630b35461e2e28482a30b10b43e64185830a3aa40cb8f2c830b06540cd8eb0830306140088180a3070e748be4f05a3064614782826d1e5d461613882791df9460e6b08d5704de35428c0cd471aca0cbc6a8517f840a0104111517d875e0eac508517b8222051a3c3c65b0c261a423c0c7870d4e1e028bcc017017241f28bbc69309b61a528bac3e10f9d210e4768842a2e71ddc6295171853e0b9a8b7c6e5045545b61bc8375052945ae2c1864aa2d3028406151678ed61dfa8b2c76b0dc21dfa0fec3e707c219e40fe424f885610bc127516388520dea46ec87111b9084e100802d0576084a8b0c71f0e7d457e05080e6a2bb0284071515b8142031a8a8c425088142360e5908d0c9504c60989150a2b3081c8abc707049d455607382a301420b4a8a9c4070d33109c22046978d3218dc34b486591e221928a8c66320ad078e0e481e2a29f0284062514d839e0724062514b814203928a4c209054600828a3d0670786051a8a2c4230875450e00986bea0331bd423ec44908f9404e80c87b50f66404a80cd0190f7e41428a0c44900be11fa89fc31b07e944160d59104a27b1e7c3ce900aa27704642df8566a2730a1438180650495209e413913791ea1faa42ac8ef10a944d638782332267213c46b485191e62142898c0ff1bc9221e44388f30fd144be008801701c9229e47888a6a25b113c26a912b807a11ca22ec44708b944a6412912791e6221a892d125224e3c441298f04a24f09ac12f8ef8a24b3bec78f82591e15448e1008212a243018c048511f888e1b14252845ca23b1db4325511ba23603fc0788e4ea23736bc07c8ddca23304440a440cd8cfe10cc3e740c98192001c06651178a96041a83bc42b20ed445633084630a39444e33d87950f9944463e5837305f9443e0e2841d02aa07b2886c1c5083e03740f741fb839607ea885c6772213109c3e751078ce207140ab81eb088b16d40a8c7df1039052e0a5800902a1110e102803b0dc60d041458228813311141f08442812f02640028096a20b018c04b5103808e11ba3edc565003e00442eb85d50e0a121a3ecc0030fb61f62880c72309f143fe0528509018d122e038848a901323c4404448b88a21744382848aa1fb10c43e850fb8dae11b287cc20706e20a1c12650ed80a603ec8768f18a1ef1b1c10950ed81f6013c77080fb01fa3c6c07d8051009643b286cc45121b143b62288f0b0e1243b22c8c42d0f9516062c085910c9543d619183f4a1e70c6c1be50f18222060a877c4b921ad43b686e90d709163c7c26085d11e3a1e9c79250eb889e08140248020a1d3157432550e7897a436a472c8f311c9331e663864aa1cb438446c50e38dca01242384883918a220a870c8f5104d437e3b58796a1bb130c86dc6fb21ad43662e384c1091120be022834702991f763ee882e8157073c055448588a2121286bc451090d435638090d38e120bda864c451219143468518cb690330864010414182822062867c533219b1f8440f50cb849e1c0c38387d0a1931c2424350c7840e093a862c11102f9430e2a78690a0bf197c82f50c1881e078244cc899028323e4463413b828204c4010412d825a04ec01050bf85420bea0f0c66303c142f63308598a177114424550b1839242c285cc55d0b3d42be0e490ae91d323e444c480191d22002470c8ef11c1217e3b5877c8fcb1f9442f50b791ea220285ac709049942ce46388ad91f222b244fc7fb11911f863f0889e908323dc42048b591a222d23efc7df116142c633290af8812078a856c883118a20b2855c407212d22e644088f5117141863329060a153216c4788812a14f05ac0de50a5910223d446c50a38396073c07250a185420bda84fc3bf20c942761e98364a13702f40f150998412082c1fa509785420b4284ac3e505ed424e0308093000e039283cc41520f142463f087f9020d204643a87fb91ee20423f1c7e30ff5423e10b840b0595423608c81fa90b323dc42c508b88a6115432550898bc615642bc50878ab216d2842c3352101420e18d90818542102c1fa507f881a04d482b47e78fce22b42da507d83c6077c206814ca0f70b9c1ee8364a0f30c641b25077839605a40fd50758dc211ca46ac825109f23cc41840eb81aa391a074c0e9001e03aa3ebc7e5109d1a863eb88d50d41212e476884a908b23e4422507382220082838c1cb03f941be2ae859aa0db0184072506b90e641a647c8818904323444105067877a4196202843aa0c7102c16650618392030482fc40f03c541760e180af03b2416e0839059902223dc3fa41e1839204dc0f050578392078282ac4f30a35) (ReplayFast.packedGroup 6 0x48bc8f045898dd6236446b90b7224e447c2a0847c8aff16242bf51f980ba47e2932c3b90875498e18d8348a3c70aa435f51ada35a478a392c59508e9028e39280a30559498612d88c4a4bf13f488f525d885a0fd2616cb0702aa30b28dbc05b236d496e01b808ea4b3196c2cc51a380ae468a899d133244d495e21992558cfe41c2929c3550305478601791e0a4a31b3422f524f82b211fa926c6c511f1492e16c8232a49300f4923c6d708e1491637c871aa487102482b5241884a07da91fc359242d48f62b7922ca4770a240328092a26b44d47c28f6d04be3dd291cc66503bd48de8d6847ea46b1664322851c813b19e40fc402b821a00ac04e87d8a467165483a523180ce1212865c067219548be8529224a26744cc912522da44a1b1401988d9216e117a915c5e70c0228aa914c6eb08f9489e02b82d90dda08ca912c6c50e1d48863808488a42f4064906c5c32379478627f911ea27b44f480c51b98dba11c28d1d2250dea0b6489e51838cf241c28b5c65f081a078a8abc65f03bd44f64478839046544d689a8f7b04b63dc289ac26304ea3daa888c703049543de3848488a1971bec244415f831e057a84dd08b22d541f62169110a0f3072483e505d8806417247cc6ed226923de360920c91e71bbc8ab48f1840e432a476c44f2441234602891b88d3b016c34e48cf889e468a1afc05f06bd231602f91e0918710d48c148c18f3644f245fc20121ed075e0e181d683d307140f441ef838a07ba45ec665213508461008210842b080410a41d9838607620edc1c303b5074e0e181d283ab070c0ea445b888e116a230c44708c122ee1c4907883e307140f841ed838a07b20f5c1c503d508de10182368463080c118447f889211fa119c20304651206224848090fb12a490b410f90fa043a411c87d1045205e43e8816901b21f440647fd90fa1ff2438c8d1119d202e468880a8fdf21c43f7488d918a223204fc8ed013d225e4768896912323b4448483d91da20f23fcc8ed0ff1216e478885a907723c441d47f191ee1fc23eac8f70fa9225647b88948fff23e43ff486191f22182001c8f3000518d6461863490df22fc31a486d918218d23ffc8bb0c691fc645e863487bf21bc1ef47d590da0f7a087c7ff021d027e3f8809e80071f5400152258dea017c292847ca3af07248eb52238e02120a8f1c05923c54636303918ca37b017c8de438388a20e0a1a9c45106a5093e103824ea2df08148b742138d96084a89dc4552275406602f9018a203114c880510d8ce64432881c44f220543ee22790faa1b301c486c505f8392417a08dc1cd02350ab610482ac8497081c1254249840e092227cc45309f107760e481dc83bf07240ef41e583920792115c205045508a61028228844b08141124227840a089a123c207048d11be227846e88eb113c23a448988a21222192c20b0649159e22a85668447081411141f9839607e20ffc1cb03fd07de0e581f688e3113c238446d889e11b28f8c70523e143e603790f8a22710b488950e3889e438a910c51108e1487e1e58405079948762ae85d285ab058401042cf859e0f9416a521b897e435a90cc0672175468625491a0a42f00cc8d05215828e005c061513584be44d2909c06723971c0486b5139899211442e28382a1071b748e542f18852420a126c28500ca081c89c870305d60bc41265211864e0532907c065050a470241cc8711071483613a870ea36f098c8db520b8c72174a126c24d06db0db41fa520580c2481289ac20305b644d2904d1330e1d481e01e84d5233922c631a88b10b6948160479203800e039a900d1ab0e1d45e63329178a383081c8e051878e0a461a8ffc8c9114b23dc45251a1888e1b148d04811902210e28fcc44923f147f6383837321bd45ae88e864b0232159a2c9c59322d5474e10182e10465117e223845e846b080c11a51b784061bb48e951578406478c17091b686f301bc103837922ad47ee012819700fd47e62d3847ea353080c8d451f78c6a22c645888f1117d47d636286e90e1d47ce2028440a3831c1c8e048dd91ba1fba8f3c1af23cd172e2e785caa32f01c48cb457f8afe192a8f8c45100e2174424451ef8cc2166a47ac6fb090f1144033848691bf23d446f48ef807a024a473c8ef11cd463e0da918ea3db0ae43648501239d47ae00b80eca3d306c48f3c039012923ae3a3883910e223aa8ddc6d72375479633b8694a37716348dd486b91f221ac1ef51b9840609748dc47458e3a20e443888eb0e89478e377852f08f947861ac91bca3bf06c48eec0390121476e22886fb0996121a85ac207216916860d180948b3b167431c85a0a3b319e434a4473889e11ca8ebc66303bd214601b80929063214441851d587ca0bd28e1c6fd0512200e26b91c282bf00cc2b7810d08be057c43f88f310051a7634e869b23a70d6411a51cb889e010c8e551d1867a0cdc1fa51cf8e3a1cba8cbc6fb08a2131c8cb51cd8d621acc01046f385ae039a1afc44906be1bcc8de85c38b8622328e5c51708e1145628a850b0c95172e2e5864aa39319ec3e751c78c821a528e2c207049912f637d84bd23871b5c38d51c186e609328dfc4470052117a878c1a521e146ee22791baa26f1fec40d4881a26e2202895c029225546ee02391baa37b080c37a8234a1f31bf487c51bb89a611ca8dcc2d90465)) (q (ReplayFast.packedGroup 6 0x73c8e650eda1da084a9f3ca6301622e5a9f2c4c123954f868518cac998b428c66250ed905a1fb48764d01997a4f8468053e3839e072c9f0c2f301d933ce471888308b9214e870885299a307340e58189032a062c6798cd106e205f29efc6fd04954f7632183ed0f9d33be677825304d2323a677ccef04ba32329edc26b27b34a2c45f53d782ae07aa971c70900e64b8a11dc23b047a42ea9eac0b503b14f4e11c83bb05314f4639887370d7d21de4328876a79f1c8c32553cd8412081c17a53cb8cc602a432553c98ca64ca29e3c17502f200829e2c55d0c1216629d1c34727454f0e22784530a354f06215867d02f607ea9dfc42b02d207da0fcc67d02d607e29dec53327771f8445953b98cfa05ac0fd53b78ca64eb2469c1070ffb1ff446953b58dc248cc23993b3817a07929d8c6450c82175a9d7c60b27314eb620180af03b14eae8138da9092a40da9d4c23905f11c8639084f8a74f15642f28578a74b4b5432553a38dc608aa17ec3bb047e0a4a17cc2fd07d60be29d0c13723ad4dee206937aa73f1d449cb539d8cbe1a529cdc0210d7213e29c0c79527014e6609b8598a72f10c43e753958cbe41fa9c9c11d22ad4e4618c80d726a94e3e33a860f0d214e363bb8c60a717108c17b5389877202629c3c7070491046e2b2811aa70b0f0c04c53598cbe102482b84270cee4d6421f538380d6091a9c0c17106fd4dfe30a934aa6fb19ec884537b826a07723ebc2e70fae14d29bcc11526ef1dbc2b3537586e201bc862537388121a629b7d36f05cd4dc636f8224a6df2084426536d8aa619748f248a18cb622829b5c23905ed4da6213843ea6cf19d434a53658f160d929b1c24322c54d863c7879326bf1ce439986be88770edc21d535d877e0262455c6dd08e51f963f288aaa6b7197c82f9057007e02dc0948020a6b306cc3495357845a0d8a9aac41d0ce205743c581f106ca4d4e432881ca6a3183c34b534f8dc211c29a6c70304914d2e33b9310a6931d4421882f700d60bea9a3c2571f354d1633b8692902f205c4555343880e11029a0c13506994cfe10b834aa67b101c990533b8aba175299cc22f06c54cde33a860f0d254cd62768534a66701ac01053319096219a985c28b26154cbe8668534a65b19e483b532b8e0a120a994c11f03ad4c9e1f782cca64b0fac16653238286415a990c42308814c7e2be864aa63b197c921531b8b324c6631f8692a62f05641b25315863221aa450c67511414c369868502a6271854988c65b0d254c3e98681da9143181c34947d78fae2282986c89710294c2e01d8094a6131c1424353078dc60892982c4f90c95201e3fd8806a6071084832c3b120c94c060228222a5ff08e417a52fd8db2089297dc65f215d4aae32f81e2a4cb01c4242511788424992865c0b301aa0c140f79117110f1fe440f44f180a2127c37a807f110e11fa1efc6d125550d7601d82268567099c95542b182b6132c0b8809482b7132c865409f840211243f587e921c2213c8939123237a11f423f82b305620d741ad815b07be1f64278809ea5eb01ac97a507380d241ca97cc6f5046548be035922ea5ef163c41751eb80d247ac0c352f585e6039a876d0ed00fd4bce173884b07bd4bc601f80c6a5df10cc33f87cca5db19dc3e652eb80da472a8d0c02523f622048d052518ae64942974c6e5099a23b2888c06b22214b9e01284ab251d170637285c0a587011496152118da24842972c28304514b8e372804924f94b86037837123894b7e02286e3068e08a296ec8af0b614b6e021846ea5b31b1c95552d78dca012423a52d5814a4402969c02900fd170602484728b7717042dd864a824f049c10a52d1897223b2967c8d924494b1636292c4a59b163488152018dd2148c90052cb8da2117489184fb055e456a964c6d7099e23b2963c04924fd48ce023923291db010c47652c588be1174436c6550ab21416282889710d949fe141927ea3531bc48d452c3851a1b64960c33f04514aee19692baa57f01c486d52bd8da21172261c6fb09854aee3678214a57313cc393480186360dfa093c801024d4a062b79280a56f1b5c269871a898f1bf436c871a8987130c1a9433b8df6131c38d42c586760b1295ac065011d4ace0328094a563480c04852af89321c3a890c1ab22414806900847ca51b4a3422e52ad80c2028493352ab805a0ad489152a980660cac10a519d89be00ec147919ca54f016c1ac8234a54b171c91852a38dc608a2950c6370bad4a7e2059096a53b018c0d48094a5370a3c01d806524fd4a6636c8226a517438494552978e12486a94ac63f0d214a4e01a86d1251e0cac948c8850fba0852947c56f08bd4a3685b928b91b21c3a944c26b09524a02162c2c504454a1e376926ca50b169c24b847ea50700ec16752818da2448c856845ea4ff1bf436c927da38a092c11482f1044d49ee3728228a4f30fac1685277807a1344049527580c606a4047527380ce132c049482b80ce476a400c801105549c601e84d701252d061c3838106b22d02937c135081a199482b526d806a1b1c38788d9216e438422e912309f60abc8cd5211806a117c10a8569242144ce3769132a4d71bb41328232a4d3218c1b25253909e499c8de801724a544f637a805f05b6148c89e52678dea017c42786f3046548be1798703218d44461799110a3c3) (ReplayFast.packedGroup 6 0x325464d86eb0196507c2898cf7192603240209225055e323446c90e1197d032e64d8c950dd6081c2468cfb19ca07340e481cf09c6325c22786dd0086145c01084750196012c035858d055e0b246428c87191a14940188d1a997f00d43689122995f32bca054cbb8392073c16480c2996701ac8a54cad802a450a591c45d215a448a0e0c1c10fbb50d467245898da24aa20e0c07719ca502c0e0848d210634342c484a1095a4fec6888caf000a4fdc8698cba8b130704a058ce5091a420c6868d17094e3474a1580050b1119261028041004107060e08ce28b1303d466241c1a81601dc67281c9039e070422887dd0c92008c0148027004a5064a1f8589019632d41648f008c931f74a05864919662c8ca0581c10fba19246598451195a50640218cbe995b502c0e087dd0c9232cc67281cd039e32fc8758cb51e02347c6848d030d8e32b265fd0a31a0a32ee07a8cba996b1b749684cb399ca50fc002914c8c931f740e0940b19ca1924002806d2856330a324c7dd0c922c8e5918c83214632fa641c75919c92c8e67287591a11192664186c50fba0704a05807719f60fcc1f682f70c9233fc6848d0f00a232bc01f804119960a5c8d08d0b0982434ca1b8b22995f50ac6724649a14603d465a8649195b014447c4c838fba0704228940b00e6506401f8cd701ea4f8465684512832010438480730d8a33ec07a8649198e1ba446c88db245a43843f6856f190601fc8518cae995b1144a0c8041007e01cc9f18cad1966330e6848cbf81ea32fa659ccfb19ca072428993e501920abc659804d01ea46846854cb399664a046614cad999603d46564cc7a3ea1922657c04d21b232fa324c6490c8618f432393fc99073344640c12304291f763ee8005020203dc86847dd9902502c6578ce50392073c08080c30fba42b46414cafa29a502a640c1c108a2502c03b8ce50392073c0118029004e0094a0c85890dba145c8418475019612ec1648cf9286633222c4ccf5199a1b7ca1682c904560cfc14c41c1a81601dc6728c81038216240118029004e0094657853b198e145c66d4cc78392073c06582c919ea332436e908308ea16342734caf99ca07240e7943f01960b247808cf519921b7423a93eb0b2a33f467c458999f633940e481cf195e0404062942b0186331c15782c9110a16247804cc789f650e4a1f4caf99ca33ec002803f19aa331c27d8caf216e50e4080943e99ab010401f800519f60abc65790e1117e3352657ccf1039a072c3f5888900fe03d40c48cdf0dd611fc2d190a302fe32b40c58cae99e3073c0e5805300a201346804cc7839203220e0c1c11a0d320e27d85130a2e342488f8d048fbb33ec67282af059222fc67841c180a633940e481cf287a33ec67281c9039e0704062942b018613ec28b8d09055e0b24682911f19e222142c4c7dd117d07063758c83015a33ec0e081c9008601049f68d0519e2162406482af117e20944169127110611f423f845d09da19bc2a092c48b13010c68286eb19f633942898d090b124892640d40b19ca32046838d0f00a633dc0118cc699ef07240e794210189331e3758c83015a33ec67281c10392010c02093ed1a0a33c49008d090a26032415788bf104a20b4893888308fa11fc29585272589320667286490c8618f432380f5020233dc6408cc71a3e50eca154d1b917e44a423e4c818dd633ec67281c9190250fc8a680c90046010c02082af19ea1b1c9ec4c818dd6014c0568cfb0382072c01491f50d8a236446b90b7224e117423e847f09f614ac293914d258a00148a58c8099ef33ec67281c91a363464289942b283e032401180411a220abc67b91f521ca22faa1fc5130a2e344aa1ec0230052009c6828cf10a2e0b24065543b800a428aa1cc6c508b9234637a88d09a1b34342568d04a86f0b8465b4cfb99ca0944a1a9439286e33ec686827119e133ee13b826919f550e6a1a942304a2502c6488c9b285a09ac6465437a81650b6020942ca86b0fb432187570f9d33be6778cff19e2095c64854338b2a33f63d98cfc91ef011c47b54318f2a0e12a17c1a3011d50b636f82c9044d50ae289914ca85312fc04954278c861f42a11d423284b00dca055407839a073ca0354238392073ca05914d28431cec0614881910247ea093c6cf065e049a19dc28d06754fd637093f4a83f010c288914ca83b0fcc1f381c9039e031406480410599506e24a847ca83307340e7820700e60082a0bc0370189505630c860f090547368e690d6a827001407654118d82099438751af80c2428a47bc1cd039246ba46ec8dd11ed503e2808b70a81b064c2d384f0a817501466b8ca301e203ec65880611915501666b8ca301e250221efc0350da250141ef5409a14632c2a03c6a90d5600829f4c6dd007a13449f45405a15a1172a01d2d90d8e4a2aa00c499094a344258cc0b116314ffe25f92eaa7fb428c66353f5899a4fd29d1c04527454fde24691cb27fa12d425684a127ed4ff664a849319254fee9fd84ad0966344a9fdcc97094a324a9fcc58b0f5a327a869c3f307da073c0e580ed21a60d4a86cc04d009e330c86c8caea7ef34549f28d10a7eb162c23653f386e20a6a9f8c05f11f14b6613592d8a7df014c23f53ed8d8a1b1c682804919e14fae36e84cd27d3143c238419b84c2066c03f495592aa02bc48c51cd839a))) (q (q (ReplayFast.packedGroup 6 0x82846c1fb211a060a9fec31d00414fee38a8768a6df443420f936e86b70b8c1ad81e8a7f319940f253f7815a0792940c79325014fb6097802090f70c4c1888b1a8fc71f8c43d53bd85ee4ef417d53e589e613d415653e388621e4c3c791e2a5e3415c97881e2a3c742648f183f4a7c330bc06b8aeca7b3106420a8aeca7af0c2c1888b76978f105c5e353d58e321d829e5c06b23814ef603591c4a76b078c82b803f22b54ebe3a880cca73708bc72253998e321da29c0d11b1baa3c6c0798e46978f10545e3537581fa37529b2c431217d42160748431054242149a4914aa6b719fc219907125fe426400d80a70d7e0c7e18f83f4a6831a9c3518796a67f2384414533387ea426415286bea65303a47239323a6462f9406b8adaa64f0884167532381aa036458452ff83f641c403480e6a5f3102c2188751054242849a482cd066a1f04a139080a5cb41ac21c52d1802e060a962c31306162caa95ec76f0d7d4abe0308c96a43335541238f0a89c313a490c84e0848f019412350858542102c015908505954aa61ee82e4a523118c28d528f814e0ab2944c0d70ce607ba942c67f08661f420a1c14303c94a063c786bea4d703642a0810899e3198c67852518472023414c524d8c2e4e62925c67103dd1d4e3a992b8a49321cc21c523d88560fd265ec217197a0d2291bc15326c948ae06c82e6a0ab118c82a4d1f881a347a913c15d0ce207b2908c74b0ec148261739201908a21ca8f0c135081a07928e6c40d20ad4686046821705351d2e3a5874f0d7d432e20f90ca9a0333fc6804cc78846331a1b4c49306d1461e3769410a30b07249e550ed88a64e6a0cdc051033500b601690eca2f312a48d0516f806a4a228b1c6eb255d453625291e0a26712948994ccf800e45e2127c6e1199d01ce039824ea287014ca0d513d885a4e0217ec08105f944b62ae93aea25719c49eb511f881a4d0287bc401265143ae205933ea1cb00cc94750d98bfa48aa0e3c0572495043e0e3810e99fb100c67e4c8d80ce3232869c0352579434602f92f8a15b12ac895509580664942809c1a526e9347e33193229a3b1b6497242c580820b1268dc25f244d346622891869a2710948c14d118a5e1bbc16e871d0e8d1e6e809879b0f521e9c80848bd839222f2687c40903c11f0e36f87c28e4b1b843924d0d88a25062685c4d72491341e03990f69a0701248b74d018cfe033497790770dfe1e5a67fc425277133f632c93d499f3196440893d499ef19e430a869299eb438c84182ca99e3415c0f180a10275339611f8061052d338611c916299ab19dc8c24cd38cba154c3474cd187f60c4421c4ccf88da19949da4ccd8cae4eb2653c659194d332e207935a847b08f435f831f210108f611e874f2141111622281ec910f07bc4438108999319c40ab81ec998f425421e4cc588524bfa31ac4ed0caa18d2661c16908560dea65ec3ef07c6085c1664cbb85ee0bec0509332996b102c993834a995f109c6214ca781620762650c4310ea21f2a64fc6730f9a1f242098741265e07ba64ec3dd082a10e41ab82e2992f10cc0fb47c380820b2411547c184fe47021b4c0290d8a1bac1b4807f0fd61fa485b912708be178c9f743698dd600a436285fb0bde48dc22f436786d20f5c1b3424f8e1242ec33e824f03f51a863e087c30d4132563378559277a16ca647c05124d53236262885099131b7c1638226990f42dc87092108e4b011c3924c8589ae23d2641c0350da2117a591c0630222068c0c148f39cb2397412b8d368c933a743d68e968c8707340e7864887db001486b435fa41208ca0e0c6f90fa100ae0e08c8d0056325c648835f01f23212015cce506be0fcc1f6802b0eb20bea015cce50eba23cc1038643038232341af8c8500563264648940b19f6339464d8c83193a0b743748b23192a1144a0c8cb5007e324c64384a924792c8e0e681cf08ee1274297897d17ae008402184e491e70704646835f190a00ac64c8cfb19ca323c02b8b23192a322464d849d11e61d6464e4c898eba3392591cc8f2816324465a87591926327441c875d193520e636284a911f1190ea058ce5000a50aa1afd40b19ca428c002942b03823234851806d192a00ac64c8069191201ac64786f50c86191c2ea804b192233ec64b8497227a4a141af8c9d111e328441c86ff237a0d5486f87af193d26c61e1829281971b4401a8cc28057032c0158067099250948e649ad8122024c0da82948fbb001486d40cb8382322a015c1c119161f740658ce5284a32bc015940521062c8c66f8ce1135a1494a0449ad839a073c4d689b100412c8ea008d190926344a015ccaf0fba032c0308cc50056346407c8cbc805701846588cfb01961f746578cc500ca018c025942519ca07240e7802b281603e484180c3018a32ec68982af09f63c043628b228057112467d8ce5092612646898d0319a61b7489690830406489c2c68ca7106600ac6674cc587da01941f9806105ea072c6838d09196e12642928bd701aa2bea657d425195d1f763ee8ce2964700d45914cc3a4a20cbc94840cb891a1f740e08ce501963234a058c91192a326c647805f1986507c3ac8c93249a3272661c1c1191a1f7464d940b19ca138c36e80430a2e4fe423a4c8da8463392065cce501960194a02803719ed032e24687dd038233ec67281c92816) (ReplayFast.packedGroup 6 0x28761cc83af143951ce33e817903fd51c605881d48157190405b80aaa8d351a440e546f8ab21112a36c4931b4151ae18d837aa8d320240cf52af80c64abaa32c309045e35d2a31c2c107e951860fd806920e1517e047925b00720772a2dc2db1ecd51663be834aa8ab00dc04854458e0e01ac125543ba32a018c04754218ace192aa0dc29d05cd4d6e3a087cea433018c0c1462b8736288a11ec23d18ae4d6c1df83bd076229045b580792432108c3155219847a486462b5411806e0b2a90cc40b088118ae5f8862b0612486265ac22119694fde9a693870f954f8e0048182a7b3091417b53bd8cfe50829d6c06523890dae9a9836aa6b708f404c8c56a6ab38246c380ef1cd54ae600780c4a27b0c5c08e8350a23f465493a5081885e4202843c3131e291d5621787510eaa4ef2842c5e5210d41ee0aa836499af1d041734ccd82a607ea576c07b0c0606820a1c663028529a62a28108847b29a4189840b15da0a844ea89d916d6085c16687290e721ccc015843104792bb6a328a6994d2335ca084a69a6b64ca2478c8f107520e4c5a148f1943a0e444fc483d8cfe10cc4784821872630e2315d45918710d8e33f80cd25de07ec83887410f12054c067907a85fb0eb452042f187aa10e2175c16b03750afe39892b8820704f41a740c18206030415f831b0392103421483f505e204d41da8349223e1b8c4ec93e306fa08e4175941a857f030408183b5063604d420681c917e210b489e82bf06160fd45da829d07f60bf4589932318ee51149b7881b0e8221043e783630c6e4fda1b1c34907ea083414e82bc84f7035c84840c1818251ac61c40c182062f1c61c8bf1072a0c2ca2a8b1301822ed41fd829f19a218ac43940c1978e30e41ca8bf10616515458980d506c60f0409a840d018209ea1b1cbf128b251b4439843907aa0b8c4268821275909ee61c839517e22f1c1a4820d042e51645b5883d08720f541e982e3109220ec432827b0f420d8a41ec39510e621e4a15883d0f4209ea060c135081a03046378bf128aa2c4c06a830b072a0c5c1f48a6926aa21cc63f8c77087219ec339854109da0f543e787410fad18ae83480d505ab0b5431581ee94d341a45f894552875272e89b8ca68eab10c43aa82f70e0e4a1228dc0b120b5040e53483b50206272c65087930f1e4ebc4ea89d915562ed45898c77015e0c4420c928901ae206c40f87fb0ff233f4666810718de15149e8851b18c929a6a30945b0782421443d8387275e4f64534887320d251a4576545ba8c20f041c38bc7258a517c534887328b633645e38c3915562fc45da8b1307fa0a7ca31545fa8c20f041c392c5178e30e45558bf128be0ff4589843910e651b683493aca8772c4c9d6d10d18ed0bf621681cb02d203341fa8c97036f1d24947410385fa5194a30831b15562fc45da913d07fa105c0578c7f20ee2c4c06a924b0ce2206c40f90690ff61fe443993ad03a6040c21c8625023a01dc3d287bd088a054c0db42fd88165194a30831b15562fc489e83fd082e31fca1d8b1301aa492c40d90690ff621cc653843918de0eac39d8b6b042e391c16782fd22b9518661c946128d75044a34c415176a4ebc1ca8cd11626519e63b887320d24a22a08c2a1275e1d44a26934928224d92a30d46528c230e2a32c30b17e151861ca8bc728c2516ca1a546381aa0b52a2dc0cd0e824802534c43919a20ff45345201976a516c9008cd0a8c350d4a2fcbc7019a4bbc3a0878908162aac5f88c7707fa036421c887310ea2114a1587fb05ce2dac653829d042e31bc39d82cca8bb0ff4653545b97e22ed463b829f245551665b5822f17e1515e31c85d4a8ab10cc33f937aa8a7018403481b8a5f306b40fd50858ea24be4a2993650e524212a29c42f05421d449a4928523824282a28c4192511513e2a2905ca7fb082c9fe544d854210c43a88ca1277a1c1c850544b87d20d2266bccd705e10d6e15283f485ab0714834884506b621aa0b3c16705a94fe60308092818303049fc54498f124bbaa23c433019e4952848d091103d5116925910d18e5510e2a284790a6550ae4308845045e0e44a155441842e0a528c4c1bf0376018c04943dd8c1615748c4427d80fa1c3413e42df87ba0b7c1b1543f883e07ba18ec1cd063a420206fc0e101bd4ece2ac9106a70704fc9d94e639cc64e0c7c9541b863607242068135223e0d2437193e3044e43f4020941aa497035420f924aa87b03a4723543b885a072c661816907ea325c151806b01cd50de4218814a86b03a49918e48a867033c64b537ba84a4deaa15d33907ba0b8aa13c21f229d509683880a125fd4d6e219867f27c203343a68749081610cc33f81cb20e24bfc9ad80a105a7102c39c822105a50afe205842d0636072409a911f07ea0d2410b8221057e0794331877d0d5e1e3c1be837f284701bc12550778cfe41daa10c3f527c341c405392fe985f1df41a6412f825e04fc0104aed95da30bc33993e0a83f1df41a753e195da4f840f7541b8c6e07928d0c719234150661d683951439494638c9250a1470eb46eb49cb86361d4421882a121024d949a490a28a371544650878f0f261d449cb86410c6e10c43af851b27861c5423191e313961d4c9405411a296423aa04c41708322b6a478c8f100d649528f1c3ef07ca0fcc8f1540187de0f941a540df81be)) (q (ReplayFast.packedGroup 6 0x4b42a8bc6bb0d621e5aa8ac011000a053a0f8c67102ba07c2172c30105c9544e1c3843e85cb0a7c17250a98eee42a2a88c5ef02ae428c664550f9ca61e8472b550da25e0c9283dc41d20f5542e1cd819ea9bb537460e512d8cc644b2413c07f104e448a74ed50b0f621ef474e550b9cf21ebc73e4cada9c632b435f550980d205fa804c6df04553bce8048ef30b5e3fe2a7fc37707e9522ea7f948a826702ec09981dca8372114a0d484986ea0f221bbc377109152b620a94acaa0f37546aa80ef1c8d541601b914ea923001ca485503800e001407255018076023aa7fc0170022038a95ed08b257a192a656ccad0036038aa7ec22522494d4e20e838b06324d4a424c117064b1dc41924847863210040e1829f08360b9c9798847109218a43fd884110ca076c15e832b06c953ee18c94f9883a4d4a954c22f07324aa499c54f18cca04cca784ce182c633821b0c15506c153de06a8886954b047c552517fa19a5322315d30726e245fc68193010c5553d66eb917f1df953ce18c90a8a9e302f40ef54ef9b0e362424e8d82a0f72074432907a8fab0a7c1ff87d4a2a310248a8507b86320e3483d54ed89b6477a4e5c9cb251135ee00c80131af553ae82c92b8a9d3086c16754e7824a3ad2a56c3892959539610d8294a153100485494aaa9c7006400980e2a9c3005c00880e6a9bf0e341b2462d85ce1f5c423862d0fa953763bb8c7ca62b106c98a54db8802047c42d90f6a97b536ca5e8bf8a9b70e841c78c2286fb0c8c1be54d9847210a485054d7898a0242a6acdd71e5603fc78a54d38ade45baa68c01700120312a67c38d0661533605382d0954b048c55254cb840a081c14a54c989da150429a50a9824a42a210cc219017e0b3a9a3c5df268d52e683494b8a98f1d4417b54c587ca32ca9ccc5512731530e06b912aa98303a46d7443b884210ea199c1250eee0ccaa5fc71908c6185c27454bd872a2fd2a5dc3a108710ca619482bca97321cc6684361883a2184834836103d208b406782f4917b22f44095215807e4852670c32119c10bb620a8cd0836f0bb40db5433876e02621ebc3d702a650cc17354b7807e45a29abc78926ad52d6166804129671b64114483b90761fdaa58c6d9059d445685e8645222952be36a9244a95b22ec43b8438a957100432b812503ad52a601c8146a44f107491354a78d461dfaa52d387269a1f4293dc04924f5216e409885b06614d4e0ae867106ca4d4c0f654a38daa1dfa854d0a9066552860048011011d527e02092a2a93b13142ea549581ee3552a43c7b91bbd519e3dd8de0a7c750649f180c699670bec65982f6a833003c00280c6a23f006c00680c285fb521c8a540c185fa4ebc0604ee1880a4c82315c6610a4219142cf423d8c56527a060cee118ae03045208b13047a2ed418883fb08320eb4a3384389dc3101417e8423223e2c4c11e8c39293a0efc1de8a4116d6525477050658852419288fc3b1087d3b860aa80791dc2447c6aa462ba83218aaa4fd4191845527617e84052289526e20a8438a91b52345c9506d85ee0be4153906ca9331ad43568796a17b118c85e5495976a0c3c5b5548d861e2d32a37c209040e0bda9e6c67b0fa14ca69a983609af703949e641778aba182433084630b2d05ce0bb817300412dde19b806f05e91ade20e9288876700fc020834e866f0bec17a870323890bf611e82fd16ee0cdc1d983b5291a355435b840d28be4abc99446b7a8de35ea19bc23d05fa52640e4840d292a07740f18637027e0cdc35b8b7726511ade219925728c207ec84c83f521e2029c15686b7278d526611e949505fa2ddc6bdcd7b1ba9525e33090e8a92b08f417e8b77265219fca49c4332849524600280e6a91f109c8f9548da91e2902a37d25b006e003c0614b7796ee0ef49eb53ed8bf631e29ded2af01214e0e332840d27054c5e3c59316a40304740d050a3903a22f6404819c9043347c20681c90cca49bc45e8ccf10412f1e1a69435223a1df2410d3ed23990bf6a37948d018208f49eb90a305fa03343a093bd178e29044109200a77b0724206843306364ef2a1ac3490dc60d3217ed48d01820bf4a1a4c5d8a82152462e548da8de315a91ec31b24794f5e9eb948d17a551be851840d26d1179633885e528dd42c605690b0a91f01e45b54e6f9cde0aec72c475f8aa21d7aa46c30b060a2e4aa45c06902f9522614f82bca90b018404754838cde23a445693238a6a18bc2da50a3955651fca419485015e4c8c219867f1482315ca1290a2a64751fca41823d26465214057948914820eb462b54899bae39248aed15d290f00148b45485847a2ed2991c0cf24ae4c8aa41c0c118ad52063cb9284a8ff10149b4547d883e41a442281ef05ce199c9ad547b8a824172a3cc78b0ab2178c0ae85b4a86f50dc15e5363884a427a7cdc26f1f3535ee5da80af155535a66bb8d6904de35ea15fc749057d2dde5bb830506122c6a5bbcb2b061e2dda9a3c1530339070637b81c0a573150406c81069ef71e2c2ac84458ce21112403c80703413dae32b93629ad7496c01b92b8943b28747bd93471b1128766b5826504e23daa478c8f1143a2d32a3bc65707fa4d8e09081d682db05b49b1547581aa50f2962d2c5169a0c245e95463877a026219ac40b066a518a6b5cd6b04b235d29d3c121274d5046205821f2821) (ReplayFast.packedGroup 6 0x14b62a985550a5a37fc6e08df10a52438c3628e208a5b1b042968dfb1b7614a602b85288a5b36bc36080591ba614a612f82d906bd13be2aa92130aa603246ea875909de32947198ddb1ba21bac22480c90a76080413586c70e1e236446b90b721c2449c3508a63056e32a46e08059245211fc294852d12d600d422f886d21a525ae4b587b91c5d298e5cb8a63173208448918cbf09da19642008031261e140a719c7b91bb6124c4b58e1d007a11c43708e0b8f5a38ca6f7c2b71bdd3296032803b0502024a4b5c96b007a37624b5c065012218542378dd8913700f4048861508dd13be032922f05e603a499692b084cb154c064875b0eb215544b5922d1c1637d47068265094212b425a8e051c06382438091cb0906181c002846e84cb32943a082651c0a1c048e58483001e4404ac487b91c11099613286ed00a2461c46b884f046a449c46c86c106be14ec2249019228219bc20d88df0d82036444d829f0fae13b4277872aa45b25ac2a980c90eb61d642aa853b0e8248b422480532b16563c13b86eb01ea378c6e986c1230e0d7c46b8305224e2e6444d9140ab1f154c3ad958d81923782ac5c4a11bc1562634685baab0f1b84837522d8aa603242aa80f51bb64bac6d7496b8aa603242aa90c91bb6154c0648dd50aaa154c3ac875b0192561c6f084a10dd6014c224853b0e8203d44b58de30d821c3c46b912724524fbc44d8311060a36bc2aa82f301322f2a4b5cde301ea1284375805308921d04360870f11ae449c91493ef1136562413f91111b5d226e337870f11ae25ac5cb8a630d4213b432c94c90386226c3fd88950fe251c428185592459562618882b7060a36c491782f322220edc5e5558784a24444ac38dbf01ea382aac3c2771ba956162a980c91a49560e96892feab03123c27e86c908fa000422e557f8df61c6a1afc6ed06bd55f639d8764aaf719e421281faaaf300a4364845e904f0adc1348826a93f0d04a4f45a180c600e42d045cf8b9e4caaabbc05f05b646a4418c831062955d60308090a2831bd48a04cf38a0200bc67991eca00f00d495d4f819e02401c762c32f1d893dfe7bf84911f0155ce6c084911b0555c63308596aadf00e491d556d913e1a228ffd1ff0d1141be32d860720dd55ae217867f24ae07ec0b080deaad310c43e555678df6120aab2c0dd265d075e20081d6aac3558425684a11f7947161118225000a1a8c8e254798ce251e262ec54b18b951c632c9470a49b198c9265251877649421b4c05306d144ce12f9132999f072466741f1883a07c2670c3bb19c11d4e154875299ef196c67b53c988024f221f9c3f300561ca41f382d0813f017c04f525380d2494a965c035259532eea378cba9683054c5a0415f888e057a67cc40319f132d636a8cb49b3b36742528daaa86b1804a1a4fe785ba398474d82db1cd50b7616e8fe71f31558e20181d888eb1b8423a555d88323322a1fc0d5287d541e0388488a4bb541c92e8d3301f636ba9aad3552a8355746a080fb1b793e167c295411a66040472742ab85561c9aab0cfc3092a3f42aaad51f1b3a55546d5555f9b1236042498d82aa97552c2cf555d81e203d46974115822a0522aabc2052aad509e20582cd284e0b421d9c3b3229d556e05383f4828710340a14f0b9aaa3c7c1328f0aaab312b4812523d839648f2097c12f20ad4cfe99f872caa3f547c81584952075555e10482ccaaab124c6d1551f894212b480e5441aa3e0c4ca2055538e5200aaaa8c17128d538ae15b82b51c55553e3278c529b2b04840ce4d299a5235fc07f8d94aa9b100c1868cf8a6eb54bc9ba4d79881a4ff41a6834b040a04ba6b7d54d1af2094c6b7554d84d209747b7554ba1c60d3a521c0b114855526238800b0d7d551eaa28975060a25a2aa2c3110616258a61fc5fd187d0dee18d842d06f5550e35586b90e7d0d7636f835caa833e1407a80f91ab9504e3298651153d4c7e00394128b0f161c98f553fa50a10cc8f881faa667102c999553da06a410c2508da6aa773d5c3758f44aa731b74236553787d20f841a8553380720d421bec42d0f1e0df292ec0f501e23492079d25d01e654cc6ee553582ba2f0251bc601146d54ce0778d5c81e703cc07b8d24aa63019c01d8092a92b05040f6525d9c9e36bc07e8d329f0b391ca4a8f1a9ee302cc0578a44946f179c2f98a369b2f00ec9fc4d71863649726b4d34110bd0cfe0dc833f037927ce4f9839513e92b0e5618d971ae209641388d689b2f2b0c13c82631ad135c66b682651ed92b0e5618d7104aa09b46b44d719f46095c6cb4ac39f0a3dc41308d70957f2afc561552faa5a377407d8d5caa5b03fc0808d24aa570fbc1f28350a6eb3c6c9ba8d54989f179c2f98c4eaa531224a93c6af0acd549636c9244a8830c445564a618162298258bc65116052c5658a8b169f5719446244b6f87825102561cac3060a2b4258bcb6f06120c1458b4b6f96de0c3c59042dd85ba0b647d54fe785c23f9aa91c6af0d461df2a2cc205041651624f5c6010be627aa559cab306160c4c5574ab395a20c2455954598d7a1aaca2c4abf86220c2c55f55219c120aec7bc551f95660c3c561551d84be4342510c60114414ce620d9338aa3719443278c6a944317cc51054358bce2802617c34d0ed650d46174b1586220c2c1898b14aa3319a42d852d1801e)))) (q (q (q (ReplayFast.packedGroup 6 0x4b8c2468015001a024422880e309522e5c7c18ffc972f038c25492e3091a114400a800d035e3b5c2b7809325c606bc18a80e3078626745cb89a38bfa268a7c1c7bd01c53dbe9718291290d0c56971848d002a003418a80928d9f10dc78c431581c64b8c228831505223dbc24886ce9edf11442278f3d093a3cda77bc679197f197c3494b97889e115492c431581c6114418a8f29089e124479348558d962e5a3c2c44f0f0a124424e8ff28f0b11442278ffd09523fb218ac43706291b3e2548f46862b113c18a84911e2d0c562288f1881db038c07684510922128c7a140ed88a2113c0718f39092e3cda071d2e3089e521caaf80e3285e0a44a4080ed086e26a4a4392e3089e557c071942f05bb0a4404c40ed9fe2123c80140e3aabe521c12892e3089e5614ab0828f05120a4407680e31fe23e848068f832b1e017c412884f23521d6c80740e381da521c9719561051e5614aaf825105ba017c37a80e31f161d6c7c682db0e8a46a2071c0ed086e557c16e805f0d9e5584ac2948704a21aec227875b01c640b482686d1006a46a441990e1042a0c9ca5140e3aac212343ad955f05ba1bd402f80ed290e4b8c147958504a20054006844f00360adcabb8fb5205e2094ac6884f1d3608cc8de88c505ae0d5477b80912582038a16ec0ed25c6521cab08289051e56141288015089e006c7d28f6f1f520adcac784371052215418a82d70eb60b740738e608d9f521c971956105220a243678fa10f623eb2367c0ed290e4b8cab095850d9e20cc65f46cf85220a3c128844f21c21b3c7c187b11f1d1b3e3c290070d9e0adcac78211065a3fc2803d02d200e40327dad02f1f1a563c8264cbfaabe1bd402f80ed2ac2521c1288015003646a411981c705ae1d6c74d80cd01c51e16818958f209d03b6a4392e32ac20a24aaf82511f32017c37a8785104a213c11982d7002a006c3ad82dd019a03b47354785889e521c97195611f820a3c7bc80352b0a3f9436482911f6a094424686a9002a003435d8cbf0b12084c95d8215055e3afc7048fe9064e024488f81370f09563e15b8cbeab1b0adc27748eb8dde23aaac5c63720ad56163ae95619eae557c22784931e75557e2288f44aa3f096c7d35487801a0054246809325c552067ed848f1f8151b615a8e2ea85f50bc8128493208550be24c848f20554fd67e084951f9d4f0ea8f849f096a12ac80f53198cf6192a6fbc6c9006a0adc99f8df6a61b124424e8d9e933711e44cd44818b861202971d2e3261a127c248844f1ab14c3e2548da4a61b4b8c9868451089e12ac79b530d88a2356a971c451089e4b4e79d8f45092a357a960c6b10d7605aca4052b18cba4f0a475c05f05b623ac8d452a5895a51b2945c42f03f54996058930c914f204c4538576a49f19dc845522d8ae61182458c4ad0d8a22c2413c6cb104d48363ae82ce86db0dbc1b651df80ca479a71ac04f1c6946be4279127249e08d2859c6c70e1d38d6013819104da01fa719c6cb21c20844193877e9c473c0c78e82691abd38862049320913719e434945a9aac2557a1efc4ff07bd1696364889a8ae315c477385a91e9d15c62d385a51ddd15b62b88eab0ada3ad22b8c5710ade3cfa70ac599269e166a705c6cb1bed1a4632d86909bff1b1c13591629bf300d422f4df7856e099c8914d0d809234349714df18b46494a6f5c1b5012937a6031942e8a4b01642929228913700bc44d4b2386aa168c59148b191b2235c46d90b7224e1fb44584ca9a1661a22458c6eb005246fc65493ef228611742ac866f09da19544584dcf80a600940ca807e9b8b01149604cab8362025a558cab101ae2cfa654c04f032221b2395c8df0e552f1e1a387c297331b1425691be94c748348a0496b8dda014446b88db109e449c3f691bd08fe0564436489b8a021172436c4ad25a51a862e392648a5b132495244ef8dea094c0e388d5197d099603282850125008e3ad80230aa65632011c02304ca5612011c553019237543ad87590aaa484c277852d235e018444d80230d4238a46ff8e2100be097c362835f05ae03a433c896b0d1a21b2350c6a112d70324a4346a18d82032401191af0a761a2c34686a104be376c436c06123be1bac02f870f06be235c16b912724ce03a48a08007002e02a42d193f9012226b4890828b0c2a07ec1f483e1178e192c11586a70acd1a8606486a11bd2365c14587bb1bed008e030889b10da008c6fd84931bf1008e4b580231bb5214e42983148047097c36080610926298c41990e10f5a1eec7118e15036a110c0488deb00462e5e15b912294c71bb412f80612a3a0b5c0738007012244840da8dcf254e38524b5c96b0926127470e496b9c3612a4713489ba1c600f4238846f24ee226c04886e10cb60a540d793190b3521b67148493093a388444d8e2e8a5b13bc2aa92130aa603246ea87590a5a21b4531803d08e21b844b587ad1c6925ae9098a63007a11c437090e312d61eb46f94a639bb6124c6ec496ba42609ac15b8a631bf6346c41990e1197e386c3dc896a94c7124c24e8dd912d700f423886e11c1600f4237865b08e21b84345889b0af6003c88087ad1956192a436cdbb092612746dc8dbd27ea1eb46e2452d8aa603242aa853b0a5a09ac36386a10dda14a43878dc111b20adc8708a628d431b1c1358dff1bf60adc375928b14c5) (ReplayFast.packedGroup 6 0x64aa1865d0aa647644a34d7d8016004c00c81c901865012482c26904a635f247dc905024a23ea494c11f12513ffe7ff92d2a1df1acc00990eeaa9310c46bd49218242048c49054b9a9723b4c2538ecca973125424d8ece930b52e4944497b8caa13b4282490992f60e341c4890892f724141c989849293252449a80d712f554962169098923b259c480811f1239545e08f8dc6a9ef19dc9cf494981aa03644a454f3860a03aaa6fc42d0cfe07ec1ba87cca9b7536c78382b51e41536e15d82b91df552564c58777139925a6189830912d2258c2118d7aa90f1f4c4d254818632537aa37d16d0b21512e3c892e6a85f0e24a7953fd8ea21f426ccd30d1b314f6e17d946f01bd4f46007800501893dee2f18f7a8bff19b432985ff20194f3679a8f2d0f4e3cba4dbc9b7194d14de337854508f214da13dd2890a8e09ea5cbc67f172d4f1e0a981e8a6df1b5442f50678846419a3fec7fd02114cce204865f25564ccc82b5361a0e25184678535f8f221e3435f5219a43200248905333aaf64ac4689532f8cee109c3e652e78cf61f22851d0a303d94b8eab2910ca583197c9a245798cae04942bc45e582ae1792163c2c1058e0fd2041c0890106008295dc25d23514ac6050803f001937e61e78f14990300c485b90e1190237e27dbc18b1f6d4a060368484a43b19d490e524f8cda5254344521b9ae21e5a839c0a509f100360069072a4230034ab551f7801a5522097c00d025d35e60068d78a3c700349995193801a4ff20b9c00d02e5059e00681669043003441040df801a037a8bfc00d23c545b60069280a29300349b04cf1801a33c265dc00d1975332e0068ccaa26b00349af474b801a1d2a88fc00d2421431e00693c6825b0034096508b801a4f4209dc00d0275422600691488d7f003435f4021801a0082842c28d2a493e962028fa4a09f435c35684f8a09b019c90d502f808a49fa4cdc03b1335220644092e69fff3ffc6ad84911ab13ffe255849f1e6d3f7601e846e9f6f009c027807e990f04440d18039190d3e8e032828923d13e8637e828927593e6e1428dea9eef1bac8594f6d8d9200d415b93da9e2300e403181a301213c2e9c68c049cb3157430385969033003416882cd01422062719c427279933ce15b8e3299470fbc1f2834893eb3b8c6ab818b1d5127c665189f5074227c2651c3a7075a2cc2321c00d0c8650124ecc0092325272678589c91ac2097478849c984ee097c6a949bf8b5e3d124d4c4791c9925f62158169076a20024b2c7771ca9257e33b87c892b310b43e749579e263d9c1708e568f9710949a1478588424d0a00dd1350036099c13582531f45006e00d82551f35147621387ca88a70aec15a8fdc889f1b246794015893212cc6cc400d802a27643c2801513b200342a992b10e76113c229865d223e14724a3c0e5270124c68fb908481c73db47ba825d1ad9006e7c982591f6d003600a89d9001a006c06289471262038a4a6c67322fe44324a3c9bf0a822722498c9bf016224c2071c0e31bba1a343458ca3211524f68bf928892734b94aae4933823a02b40ea491b81ae5322479d09103dd1ac6329900c8d5312846cd44559ed60484403424b8d12225c466422b88623dda00ac7d30029007e803910c802b3ffc35886a9002a003400d801f045603944d48455129a24cc48d824b12720c2406c8e691cba08bc49e93030452396447982590126137473648d38ca6417222ac01b002a039448d845512fa257c18480ea88ab005400d80e501ae005448d842726861a64723840911a6447c22a491b884e1d446508f7705f24704481c3e526d1234e187830912c9115622a89568d7702cc4698688845710cc33f801b0455115648d895f12b202bc06c83051b69007e7ff801f1351114633f843304574e7c97f401fa866007a0bed2ef22da325a00fd385002a1ac422a8751218e006c07387410d32101435486bb0efe1024203911f001a08ac00f844f028e4e0492b875b02fa251c14b809109b615442ce941308a2240a22ac42722121f2c33d951688a3114422a85df146e25ce33d85d4928f19ac336894c92071a24463906911d2251c481910f1f42107c4b94947929a251c49c900f81b25322806c689113e4f22803c1410d1140061ba80989fff151c4e4490f872e083c18c94da9217047c0ce49038cda242c481890f1f6b443427680dd0a7e4cba7d8c42707e93eb620f94f69f4b512c21e4fa183de4a2406a897c9f3f195c3bb9088902f105c21c4579a956205c2bc4f8f853e3e3606e936e9f07083c1878efa9eff15b47584f778ea20bea7b9c43327713dbe79b85af1e81381618c838f0f1653e26b9cf7d1ee609746b94b9788664bfa1a5c35103660d2a4dbd4c911d2203a4d1c0e724ad267e183881081c7038c4cec5550d2d038e07189b693370a3c11447858392197c92743158ae23baa076c6750ba9038e00a800d091a4b8c04880ed01c63dbc04c40e381c6003400a848d25c6024c07683c30f7a1e12076c31501c6268c18a80e301da196c2fb899c81db0c5407686930cea266c4cf48539fa63ddc15d8e0481db3e0c0768b971ede1aa497186b1062a038c2468451089e1c6c3ae875b04a20a3c14487bd1efe3e7c7d88fff20020adcac782db10a53e0e5cb8f6f01c6114422787bd1fd92e5e071844f08a22e5c3dc901e972f)) (q (ReplayFast.packedGroup 6 0x4b449f149b3860e50aa4d8c22d168104be206812e933f0fe4a56499187364c5a4c7c66f28850b7e20d82de931719fca9f49898da632d24bfc67b26be1f32341c64f16ca194c52d86250c46189c34286830fa62d3c68789fb12fe2d8406b898b165a443440f87e10a6a1d0488489890a39262e9cf8ca1131319ec3c4910716d10d26182834892ff454455e49718412082c7d8496d80b646a47b391911eb9258e30c869692a3081c10280e304a609a46bb493588620fd21a1c20704120d0a496c0af1ba924a6058834892430c2c1a44913860a036446949018802329a28dc51b28b923ee2bd913a85d7183c175477f8eb20be21a4c80301aa42421a1c431298d0c0e21a81ef06920c0c889890107920d0a181c20b0d5607bc18186bd0c0e1df41a4801d00160524102835107c21a441c3860d08e6177c33a892d07fa10d44e691130f9e1f341e685c5123a244c4d9812129721152348c6ab0016007435e82050292507a1a1c6ab0016007435e877f028e41bca4a88fa86070d0c1a481ef125a244c1d6892106062284a2c4303925a07bc1a4834312260eb449086910cea102c181896c9243244c355800b003a1af43bf8147131641bc08f94951d950c0e669830319f226ea348c419082a2544494899086870d240f7843522260f240f791130cea334c1a4800b003a082c10283430d2205241a883e10f9e487c34b891d840e002c00982050aaa02443ad82968d231ae435986ab0d7a196c72c869112390d0e33a8cd30d721acc35586bd0efa0d0c32d855d123a1664348c55523ed0d260f78349125a1a441e083870c1e19d4669892107fa2584a7b897f133e26c2348c6ab0d7a1dfc3489495139a262ca17911313211a4630786750cb6396483781a5267643bc3484349869207bc496893529ee0c2c4bf493592421aac35e877f0c1e19d41fe898b074210e443a87fb29562734837811d03ae19644b84921a9ee24d21a4c1ef0c1e19d4496820706920f842059551277224844b1899112da0e5467c897199a626ea4b1c1ef06920f849dc840b131124d620c8415082e24d4996897091f723ec76549118f2e4bba0f7d36d03dd24262ac857883df24b44d8892d13a2258c4c581ef12a224241f083a10cee203c40988611012263c4898911023e33340ce498f93160e8499689912362105418c923683df24241f082070412106433889b1101e41a40f780cf138a0bd406e897e921326ec1d0890912a210647028991085a42644c7896d060633e24c7d5532aad258e4e8892d131e102c4848951083219c49b689b1101e41a4aae922703da244c4c8815312c526c6a2e89ba931f25b4496898f12260c0ca7b897f082e0a7c4d894f712fe19dc1c38395069226441f0932d0f9e27144a887411f1926c667c936d1375263e4b6830313a224b41fe83ad29ee25fc20b829f087221cc83488452aba254406689c50e8248aa181c30329ee25fa4c4cd7b2a890d2610582050691260e9ed92fe92d319dc6694963840e082c10283b528d60f841a4c349027a51624aec60d0d2d256e15a916e92ab19b48874947860610e2484c1cb121124ee0ae8f7a925310ac103820b02f650c2490c419082a24ea48ec6750c0e1a3a48cc0af03a5244648985ef13a124262199098920f1f4c4ea48fb920e23ec4884907924224a44c449058b921882480c9091306263c1cf8906900719b4a1f40c3884e030a16ec5512521030e16e8905013225b44a384050812030c48e8913040a2402061c9050132251c2048405123a25b416e86ab0d7a06d43bf80c3292a200c2ce40c38d561af43bf800b040a00640618918900702641e1890505ba004c93b83c30d66200c3948768928f08241058d7d07e92476005801d035e051a48cc91905760ae47be49199be60adc708490585ba110404c8409080a241448c86ab040e1af4102877f11fe258248cc919128e0ee44b686b30d561af4102891d13161ddc3cc87ad065e273430b860b0e361e5c7c84947931624b408f89129233002c00e896d1232051c0d9891d840e08144c589610f5e083c6b78f789233081c102898b12c2083c75d8eb904ba3522482c00b003a251c8a3820512da244c480c98b125a047c75382b71d4523fe6b989051f3a095c6c745a99afe095c7c942dd8056426420484050016007400c80c30b520b744b18147120224744aa891912b6545c47f491d85ba102400580190186081c1028293052e25743ae9374920300740058147040e08141878901123a01e46a482531a95258e00580190186081c1048205128e2584187830912c60bdc9ba89678eb644924a3c207040a26c216ec5a905ba002c009808f0d7a25841878d0112d10b762d484090016006406184050d561af44a382dd0efe259c6f287ad1bc1259e07f8f510f5a3d4a4a3c409001600640618405128e2574a6586bd040a378c7988f0729b6528c4b3832d1ec5257620484050016007410283c3228e378c75994db1239251e00580132a861d742a8895c8b531acc00580131e42550c4a3875d0a1e154486b85a90126257604883c3299516a61038205052e28742d4895c928f3c84204800b0032030c9ba95430812002c00c80c3080a1aac35e8099128e44541488f1f0efe1eb479151159e36102400580190186101435580130d7a023c04981af036a1dfc78e91151e461a1ca6e49478026) (ReplayFast.packedGroup 6 0x48a4078888b1bce239ca168d111ec913c607a8d670dca033c0128f611e260b6468d8837111a176c7a785251eaa134447684f08bb700947b0904d097e1c0417c85db1e6a1cb47cf84bf0d411cb679a8f13004a3d8475b8eef070206341ac87b5140a3da48cf81ba8bb70a2ca9845239f263d6a269c0f51acd009679280251cae134c7aa92c909e303c46f344d3804a395c0fac0f91e49009601280611ace071e7928101038e3d52012c5db1e1200947ad84d30b82162c7b481f5051a1ec479a41f58bb63c2402480251eb6134c8718f2519d64b1c8738f4f253252cc27881f51eaa4b249fc872d1bcd13c637b92b683eb3c947898f6703ea4284217873b22964a7a0fac2db0a462f5c593849b04b6359c6f58f34804b439c7a78f250bb63c2441c8d6719d64b1c789825d1d6e065c01280510bbe5034278849f1dde168c03f87e9109e35ec7b3825d00a201fc3f4884f237a0d5486882d723d607d40f987570092237c14681bf24a5237e42790d105ae4a64a59840b24ce5094a66483980920a3c26b93f88bb7144c7898f250bb63d5496484cf1bce03ec6b38289007a4fe2396c0fb1acd176e2898f131e4a176c0808d67051223ba2edcf2509ae3df22d6c7571ec9144e04f8f2484a7094c79a44cb9eb6467c129c7b51ed108460d18eb6813f132c7a082111ace027c7a785131cae4ffc7b382531eaa32147b0803d097e019c106822d135a23942578f5a8a27094c07c8f5484a708446b3809f1e9e132c7a08c851ec21b1c5a093e91ece3d9415b871d04a6395c68d883311be1cb2129c2111ace027c7a78b4109963d049f48f65190a00f425f806704a6083411693f906a60a544d6809124621abc35181af0352176c2388eef0aba25b48f78cf31065132e26585131ea9132e41c8e570422359c04f8f4f04a616b47b392eb091a132c1ef8f61250e379a2d6c8391cae08446b3809f1e9e094c3788c8307be379c01b926d1ec2132c2d64c83813e3d3c1088d6700ce123425290db1ec1144e41c8e57006a08446b3809f1e9e094c2618b411ec23d9c28988bf104a438442788d912da47d477784a90a5a3d6a289c2af056e0ad47b28de70a26466a41cc09f1e9e08446b38067041a08b402b80f11bce00dc07c8f55098a2d047b390dd1ec226b441c8f5a96472d047b348d19eaa130c11a421191a208447b048d191a23d0436880510dda12b47b688f902023d947b38a638eb23d52468c051013e3d3c12982111ec21bb446891a91a363d9c72b92eb0972049a468c0271066213c8708a6325b2215424682b39bce420c7b2423581ea395a108c09f1e9e03d472b84c3024f04047aa409f813e08440938d67093612547aa8f41038f4b2464141278422123404f86f500be094c0938f41006a123c2488f551eb6463c79a81c71066438459141c78466071c95382d71cae3bbc03092032241049e04f86d70422123401e84730ad2094c11a8f55092e3d6c890918f233e46ec7778f351ed23adc018810d031a049a11ac09f00be094c1594211813e017c12988d11ace08447aa82351e820ace9f492c91eca379c1098825109e46a43ad8f66846b027c4688d6704223d5426e847704a60acc11a8f35052206a404b48d182023d544688c8381f6379a468c027013e094c4688825164721544bdc75d1ec9234637a805f109e08cc0e382d71cae0284074926700d246ca04fcf6112f623446b380fb013d23467b0897b0dea08447aa8eb911a125ee7b086f504a60834116848d09421264249849d1ace3d547a08f5b11a200f44d692d900c2209472b884f038d23467b0820d045a379c04f848d0942124c24e8d671e823d6c01b8511135a4f44a0c92db0cc6103c2c69056813f379c36386f500be094c6748ced12f6359c0138a63109e23446478e5705ae028407380691dde46bc04f807e94c71b1c8da497b8d8e1bd412991b51113213c9568d1b1cad084637a82532346395c1088f610d8e458c75c88d7255a379a108c2532346395c03080ff1bce00dc956882510fe4b2c7a084d7210649c47b282910d96215415b8f350062084475b832d24663da211ac2351d6e16249498825105a3d6c89388832282320c2d185690356187a11ac6f500be321c4198889046a2c8c8a045ad84a623d415980632242024c0488f5b0522068c7d18f3485673d3c12982b30522463c7ad85ab8bb215c45a942b39dde1b441298ce919da3cd4462923f06b220cc53190b721c216ac2d68c8321a6563c159854112f53e8e9498eb691cb019c106822d190a12fc7b0809301221b1c47c82950352016c77747438f6a3cd2395c4fd0e3a1ba436285230e86560439588888e87148c38e887f11ca1d0a7cfc7bf1eb53e763dc8f5a9f271efc79a4f9189be3df60808d669ef7029428491009ec719dc32d871b1ebb184c2aa868e9e4315ec325434186824a8a783c009000a060a75dc03b25653ae6135940288a7114c70349b3883626ca489c54712250b7633082dc9277107449d4ea3824a3e7a72cc1cb210137ce019922c9bd3127c9864de3894a4a926bec66d219535ee02892ba9aef00e46f44d738c0e48726b7c43127f9352e32d8e589a93137c7d14ccd850a477a292c4990a4932d636a9166993b0fac8bf499b8db2266a5a0c4c52425027e129809e86c7106c1b149d5a8c242324e8c41b255127161e98c9c9377))) (q (q (ReplayFast.packedGroup 6 0x33ac79280fb01ea379c72b804100d649fa0afc26d0b1103fe02a80cb9eaa06946b3405d80aa359c0168eb7032a062c79a90f91ddd015602a8de700ba395c0788f2480bb01546f380251e8233ac94d8f090da21bf40168eb722223c947b380ff1eaa13743ae8f650a0247b44718883233237cc7b44055804a3d04675929b1e121b4403293df0dfa4eb42148355005a3adc01b80cb00aa44441748cbb24e648ec0478f4f091a137c0b18f5b1dde01740af40cb89ba214202ace57006e01947aa818300aa476c7a740559dde01540128f4119d64a6c78486d10dfa4eb41aa8065005a3adc23b848f02be3d6c26f8f9b019602520afc57102bd032e675929b1e1200b475b86fd1e6a06ec06584df23323da20c1c037004a3d04675929b1e121bf49d68065005a3adc87c8f3505623d3c247925b03563d6c0c19292819700947a0848f0196060e1338f24805b00b42d181831ace35240ad8f5b1aee15c20c1c2650306359c67581c71e1240bc11a8f24830700b42d18d4909ba056c7ad85a10ae100b601692c31e12060c0e38d6709ba33320e3c0251e821b443ae8f650eb63d9c792871d04d20adc99f958e830700b41328d6700ca00e40d7808e805b060c72b802d04e6359a0c1c02d1ace3cd40128f4119d601ac888902f1e4a3d9c1388f0902023d54261875d1e9e3d9424a80530dde563c894847e805b35dc03293df0dfa4eb42148ceb25363c2401c8f35040e00947a0837f06420084ab7848d09ba3d540fa8e5701423c946f3826707bd00960168d6703063d8401291c31e25009679281c7004a060c7b091bb1eb600b46b384d7068e16842b885d91dde027c78492c31e6a096c4d8434783063d840168d6705670a3c13f418385663c240168d67030613447aa84d51eb612340e38f4f0dd600941a388d7224e47e42928eef1cae144c789820725623c9475c8de6868f0acc784802d1ace060c2688f55038e3d3c6ff8f248567060c0168d67004a0acc7b485950e4a4e8c1a392df20c202340a542b3830600b46b384d504dd071e0168d67190a12fc0c18f60805b00b40e38f6084e703d4792427184e63c92016c025030600b43928f6904ca1334137402d805a09967aa81a582023c92016c183091a009426685110a1e3d6c6f38f65034a3c24138802d0312064c1328eee84ff144c78442658222011c23185110a1a41e488c41a59e4a03ec6f381a50a22049a0d2c0250e4a4b5c0d28f68846b01ac11a42639dde4ac472b425984fe37120c1c02524663da43da802524663da40c18f090b8206962c6826e83073cd412c802524663da4361804704c609942898f13050a3c946b380270306163488188ab09f63d9442a82b71052438447088d90e5e1a7c387418384c60a146b380271e4a09940128f5b03063bbc027819301f6209c1594183840e011c0889013034a01bc1b88183004219f425c85832192174a25cc0472206333c88c426584c6099413cc5131e25099614282651acd098e1318d670a263c4c13c82658942099213cc25916a909be3d98f5a84c700940d7809684b3009412882631e6a09bc784827104b2359c6668f1284df1b946e2426384a20094023827904de098c6b38f091e263aec37285c1027a08a2129c7bb1ec100960128f2480b31eb47b040498f723d82018d0c91e2500960188f0904a612e426a80591cae01840248093004a3d8412984b9233e3da40188f0905161d0a0f9c0e703e6556a1b7cf5b06de3e4a25cc0251ec2094c7ad80311e1212e41b7c44306dd12e62918f6086df1ecc7b4425380623c2402c8e57004a3d846758d6704a612ec7a7836f091a12cc25a85c121c63d547ad85850a0e16ec940436f9e26359c7b084cb06de12e43808f668997049c6b344bb9ace049c0128f610942094c789805104ee3adc0188f0909763d948c388db01f6132a25dc049004a3d849f58f9c8973014402488f901f61b046f38f650a2e0b248ad4253804a3d8413b8eb700623c241298f650d8212e47b386e909763d3c25080530e1e040407d88db1eaa132e6f387ed25d247ec7ad44bb80b2395c384836f024d12e61298f65004a3d840188f0900b2395c75b911104fe3cd425c8f4f25d612ec7cf44b984ee128437588dd1b9d0dbe25c835286831eec79a4253804a3d840188f09024e01249f58f5b0f661efc7b48f3504fe0d02018c0591cae00947b08eb7006209ac12985db1eca1b741b788d921c24b6445f8de7055e010c28b915a86df359c7b0826b06de132c7a744d381424bd21b7c09f1e263d84135820d0e1213c4269870900d6081c888922f0e3e0a6c1b7897f2175176e6b3809f1e263d841358031041a215441690e10fda23642658f4f0e1213c48598fb70dd23bbc7b3911127e648ba278c48d06a5132e2508f7684a7027c7898f6104d600f412990e111b213c47a786eb099642cc79a848d050a4fe2278c06b252d094e13592d9117e21546f382af1eca145c8cd4059804a3d8402c8f090d8e09ac12980f51ace12fc2688f4f1eaa14948d5916289a73d9c37490b289971bac859849d0995094e02c8f09004a3d8475b803109a6027c78980f11bce094c132d0c91e9d094e01e809f1e2609ac8418f6510aa209489385251eaa23b413286e104a501663728049004a3d8467580f51ace13c414080651a1a49f47a7870300b23d9c2978ca5091a) (ReplayFast.packedGroup 6 0xc426d84c51eb63d3c3d990e523f23da475b8eef0346321c088882f1e1100be0068f61004a3d040178033006a379c75b8f0905024b7ca168f691eca014c3a1405580b201546b34059801a3d8413b8f2480ab00347b0810f00aa3d9402c8f1304a200347b08ceb285a1b7c01d835d1e4a379c1148c89058209d479a833506da03c412382ef1cad0166006807f1ec10156128800d1ec200947a08f2504ee097c13582751ace3c4c7848f3500a6379c078844f1cae44447b3405388863da4018800d1ec233ac162824d1ece014c7a784c904dd014e0068f610062014c7aa84db04dd014e0068f61004a1cac7a040319e4a014c7a780251e8200347b08055216e01647b480311ace2e642b480f51cae548c1a94059801a0162029cf25001a3d8437580251e8200c46b38055216e2e642b4827706d23d6c91286eb00a6235c46d91270fda4fbc43685a30312187a02acf2511b200947a080311ace00347b0827723ea03d47b38e5725d63d3c3759224806300947a0800d1ec200c47a786eb01fe4b3c0128f4101960174789806502be47a475b80ff001a3d8436290b7212a3da402a8f35036a110c4fb8c811e11057e02e8f13001a3d841428340819700347b0805d1e263d6c06582851f25032e7928f5b019603fc0068f61006216ac94e8f9281ff00347b080ff021f3c241358f2481ff01746528f12819700347b080251e8200dc01c803b1bce3adc784856f12b500c6018805d801a3d8402e807f84be3c9202ec05d1eca00347b080251e821b14792807f1e9e4fc47b38a63012b00347b086ed004a3d04362916311ae45344448de680ff3c9404a807f1cad02560128f41001a3d84362913300ae3d5447c8b2280ff019c2898f091e4a00ec0068f61004a3d0436292eb1ece23e48fa805b11b23bbc85b852d1eb64394108809080bb144c784803b040a00347b086ed004a3d04362870f11b2235c85b884f0b4a379c02e8f4f2a620a2c7928f351a3646dc72b8eef2562448475b887d1eb501760128f41001a3d8437686c50e1e236485b85a51bce235c893884f00be434491492ad01b2395a02ac00d04a501163768025244a3d02016c1ab243100360168f1304fe011402a800d1ace00947a086d9007620ac7a7805d1eb6137c0658eb700fe06d422180950e363da403086f7212a395c8d68f6680ff00346b3805d1eb6467477784df008a01540168f131e6a0e041ac807f1675032e0068d6700ba3d6c26f8055195501760068d6700aa20ac7a7803b008a00b478980251e82017496184431d6e3da484a887f224e450493a857080bb1ef479a404580aa00346b380251e8212340228f5b092223d47a74055801a359c01682b31e250116246805d1e121b64022957f1e9d01160168f13008a3cd40068d6700ba3c2401d848d004a3d042478f550eb64fe47b38e570a5e015403fc25b1e490156016800d1ace3c4c79a919d1dde0d641c08b3e808b00348c78d66801b00b478980251e82003479a8045092a12ac7a78f5b1e4a027c78486d9067501160168f1300fe00947a0802d1e2601140658eb700aa014444086c90b59032e0068f35005a3c4c961827e80ab00b4789805500ff097479240559ece01140068f35005a3c4c028805d1e124b0c75b91fb0fd2213c0874045801a3cd47ad802d1e26011402e8f090db20a347928d7b1ece1bdc38d875b1f223d52022c02d1e2609fc41990b7001a3cd40128f4125860a3475b90951ed2527c6f380fb1e4900360168f1300a200947a0802919d233b4130805d1e1201140068833106e42dc3f6888d033601fc7ad8189032a064475b8eef0222465c97b8f4f1ed2450480c86cd0cde11748df84ed0caa15ac4984045804a3d0424a84a7008a3d3a006c02d1e26098402880251e8200a4006887f110a449c3f7819b00fe3d6c0c4819101fe3bbc8cb8f4f1be24502006c05d1e1200b4789826100a200947a08029001a3d3c02a8eef232e01c47ad90dd215a3d547b480db0d361b2411980cb1ec9043e6bd8f2481b700947a0845d21ca13f427f8eb71eca2f1c6f34055801a3d3c0168f1304c200947a08029254e1a74378845d1ece1d5c7b284fd008b3d5426180fe801b0174784802d1e26098402880251e8200a467588c521a246f477782d706aa003444787ef0336015403f8f5b1d6e0624022811125ee3da436691bf0ad2053419c834501b603fe1398e5681b701a40f9948a801b00b47898261237a0d5c1aa90d105ae2314777805d1e12450480c85a3001a3d943ab8957250a47aa006c66f00a200947a08029040633a467686c92af211742ac865509da003443787eb0fbe066c2da40cb805a3c4c3ab945b1e490036276866f1dde08140128f41088e33a4676855908b2195443787df0b6a439475b80cb008a1f6404d80db001a395a065c55b021e18d202ec279005b00947a0802d0512359c792805d092a129c4688f4e80bb017475b802d05063c241448d67050e3cd4792820701f6379c0af87eb21c203fc065415f81ea38d413140ff804a3d0401682831e123c941448d6700520a1c79a8e0b12f501760128f41005a0a246b382871e6a3c941418f0904a2057c41687ed01ea395c02a8f4f0986032a02ac4951b9d00b679281631e1203fc02e80551ace00947a0802d1d6e00cc07a8e5709863d3c24a8053104e25ea0b1c0551ace)) (q (ReplayFast.packedGroup 6 0x273c2ef860d0c32274c48a85b7024222bc452857684c7111c225945d0cb24992130c449089619cc867928884bf4b044934259817202f4033801884af1974861424d933a186448a860d0c2609344e985df04a6273c3268655137a153c8f242538ce208d445b8823038a020c1ed8cc8849b183412686730ce22702126c8af0bbe274c11ac44d0892055c2d942318cfa4cea114c7052099084610d87170535082e5a7830917a9082617a8b1480830a841f18321059a425c0208018840f0c249354205883608bc18482e28107112c22687f08027118c30b8661026e493400992350ac2157c02c80b901061c442744203872a0e6c1c78a1083eb38ac22941f38cf204b40fd41ef8cb241720e3c1c703de27740928a2883df047c0918a94838f29e45098121180100be01b8061229e00bca2a41a585b2015c118400b801625fa0cdc00b2561060e005946e8107002c041417380164d7a0b3c00b26c1058e005933282bf002c40c413b80164842097c00b257904b60058172824f002c0b341178016208206fc00b01bd044e005916c821f002c8a440ff801633c2065c00b2269031e005874a8187002c88f409f8016431a02ec00b02590166005908a8063002c09d402f8016332a010c00b119d007600586be8033002c010401385ba191485e400b8032002c06184072aae1ca467d89708017002c00c831300160d0c00c830912e9002e018800b005e0064128801d079e0cf41e6801904a2081c00982050cee549431e8cef22ee479a00ec02f0032094435986ab040e08140d981af143a0164018400b805e081c00c82050036094435986ab00621c6c7b1855512c6002c00e805d0299016634b85550e3500be0178019040a081c892402f80b2027c00c82510d661aac10280310e36031c26f8619069e2694461802e813f006412886b30d56082c10280c700621c6c30c860d134a0f3c0f7840d06a1016600c8207040a027c75f8f791f32095c6c38059018e135c7f4859d1f8215cc4e640c78032094435986ab0d7a031a04fc01904a21acc35582070d7a081404f87af11fe031e0188f630ef9027e02c84dd0195016600c8251013d01262bf861e803301244b08059021e197c33c80ff0226078c34a8207001608240098205003215542a98091018e0a5c3ae82cc8227258402c804901fe19e40058209003a00641f08113123a260a089c0590092044633c939c81ff197c2198679040e08140fd889b25f206ac149404992c2016407f8049040e08240098205021e197c0898111081e417c16691e50aaa1d74a2a829682275524a7189491c8d04461a19546821f012401840ff80b20124005801901fe4e8486080c726da00c207fc049006207240058013003a1af400c865f0cee4db496090ed0c1e508206dc65f271d016606d8031060600c449186b90d661aac00586bd00320d0c9b68975132e016465680c5016224fc06a8dae81c7196c30f40dba2a6030a065c6970061027e35986ab0e3502560d3915680ff0e74aa640738cb63d7202ec6ab0016004c35e80190efa35e43484059802600649d789a280ab102c6b840538cf253dc97f404f8aa61a52024c1c9081225c2022c3b721e100c6a438907134100be103820501c625442d44029843e464a012c29900760a52006c00d1ec20d040068f61004a3d0401484ad1ace124c7a7806709523d6c24681b528aa3c946f3930b1e12027c789870901e20d4c72b40299e4a00bc6b38127008a3c4c02a802f1ace00947a08029009203d472b806b001a3d8446c90b7287213ec870820719d600c42d2958f1bce3c24050914b0082039c21780df229e031c174840f07ea045c089804dab1607ea018c53b008a3c4c0178d67004a3d04014804901ea395c035800d1ec2236485b94391732235c893820700621b146748ced1eca1d647b386e9009a3d3c2608f5b21ca3adc07d8de722964ac4039404d8caa450c9f7852b0a4e156407d8504809301247ad8055001a3d840128f41005e359c01886c50e1e1bac7a784c1024d012602a800d1ec200947a091f51ece0114789802f1ace01247b287bf1e6a014c026804f1cae3bbc1b8922e80a700347b087b31ed21efc79a80451e2600bc6b38055004a3d048bc8eb700a63c24371825880a700a415b88270bf645ba024c00d004a00bc01885df0eb213a2022c02f1ace00c40068f6102023d540228f4f09823e72022c02f1ace00347b086ed004a3d0402a803119d233b423b836909ca011446b896b1162213c8938eef1e6a346c9f781ad1be2395a022c00d1ec20154022402f806200347b08f25005e3c4c04f8f0900923d5426d836e809301247b28f25005e3c4c04f8f09007608140068f610dda01540128f41229a02548998de71e9e395c05087c30592019c8cd91690a3204ba024c00d1ec200bc78986ed1e4a015401880251e821b14387852911b2235c72b90b700c216946f392ad01423d3c2628f5524be0004379835e805f00347b08031005e1bac7a784c91eb60034024402f805e015401880251e8200347b086c50e1e4a3446b84fb224e014c7aa84fd229a3d946f3805909923d3c2928e5724da466c1648f0880b300947a08055001a3d8401786c50e1e014c7aa914d1bce236485b8f251eb61ecc7b480db1e1249b407c8e5680a700947a0800d1ec21b1446c90b708be15a446b912700aa) (q (ReplayFast.packedGroup 6 0x642ae8663039219ec32580a52741092e2fe89b4845344b409b867b234e4cec11481b8846b198c0bc809f006209ba118cc97046201b405480df01cd07b630089148027154400941dd8cc615740ee413b849a275c09d892f0fa619ec129939f138e08d44c041eb8bba182497541dd8c12166a09dc9d3125e07ac09d824d088e11344de89d70a9619a432881dd023a04dc4e791ff0aed077612689d70ca219a42a58447089607b434488c9112a140c059896f081e07720f6c24d13ae1944334854b088e112c056824b0a0504ee0f581ed03ce04ec687833b134e10644e3854705d107b609d895329e2097c9d0413b867619a40f6813a84bf02e409391b28277254c4e7926f20c253c44c6896f04be264c16289a706220e241768873086604ec422886106c62602162d4f10c9e1994223844d0892112c92190af023a02e44e38577024e151c451924111d2033c299425f8c9e112422593bf138e033c2a3825e83db0cec0f689ce8517113422482c483db193c0e2866905160f6c0f688c720d24a244e341ed83da1a22145c64f0cd2111c226844b05161ffc4518320867709344eb4339885e037c0fb41eb83d6245219ac449089614c4130c8990d1108d620f80d90a8e09820f5c1eb02a6055c8d9895283d708d419a892f03d645444a9433584d208d213cc9c506c909a63e989a684a7254c8a889a683db151c4e341eb8892113433485b3116e203441181c504f207b41ed82690c9a24bc0f6841303d6035c4cc924308120474a89819c846b0934129894f0ce2055c11a88b7104607ac06b89c285df00c48eb42e38ea25362135c409084a059a12fc689113214ca129c0cd0e824bbc3c4824d089a112422589c30cde16c445987e1288e14e2127c1532365093612782ef0ad209ac126825304be24ac1a0833884bf0cec19a824f05de15a4135824d22164cbc3a0878905c6097c19e8341a6b2187a19ec24f22161d0419a833b265e1e241718253124d097e129825e8677094c177824d0bbe0ce42f092c112490ce6129826b258224aa129c25304d6274a129c339067619c41778657049e111c2268449265e1e242d888af114a094c48a857726ba04944c6433b8bc60bba19cc2ef049a0ce44a185e306750ce61778335049e178419c833b849e344c06782ef08920cd4225957b02a6325432b8447089a4cbc3c485b7115e22942bb8121024a24349ae89868673442c99787410f120b8c4a54335849a26d429d91e50cba0cd429e89bc866b19742a489b8849f093c4d342ef849e269c4e7865b04d619dc885932f0e821e2434a86930a76177c4e389d305c71134224844b0cde14c49dd85b085171134224828a84ff1a2c32f924325f607248858f7b0afd09ae02789bd04fe181c4e782ef04fe177c223844d0caa09ac4548577023a4c7419a892e84d70ce417182ef04fe183c2ef84470896224444b826b0a0602b405892fb11f90ce612689b485c70934027833905c626aa19cc04f0a9215144dc404f8cba19d402743358cae09fc30785df088e11342bb812112290bbe127824d132a0bbc2a2899885df093c177899886431e642ba42ef849e0bbc4a0827f060746cc2e492ee85df093c13b94f712ed09de20f827684ff093c13f89a685c715044d7427f85c64b0434b910b22a6008c058827e85c719d4349865d13790b0633a8cd284d311342248268849f4db412782e3049a53dc4bc830b1372112416089451e32495c975898a85c7093c126936d1355017602e801908d61662162c15d244e05442d942c18a8a0b8a132c04320e9098e24184850d460014238424f849e09341318ef7058a0992131c24f2582098a159c4711a95098e33b939f049a098a140c48326560a02131c2b304ca098c2a489170582249a132c9af04ca2492174c9530582271a171c41905810b762ea82c98e0a0d4a162c24f1dee098c49742c181ae0982159c417083224da158c0d90fad0a4e3c485b0849f093c497824d04c626d2145c08325b9098e2a4826285031d344af426b888e112403d84b6849f093c27d826b0cbe072433b824d23ca0a04145874d0eb6120c149858d0af64e948eb4293888e112481087ad203d0a2e32f81c90cee257c3e783e1085a415c0f1949920e615fa140c1c90b1e161c8eb905725aa45d2135c24d136a0934127861f272a19dc2ef939f139e111c226844b0caa274c4c0898d138e1ddc06c8575131e23a4451424f8c1e2454303860f0bbe093c135427f8166247a127c5df09f6093c13f824d088e11241d689b500f6152425b8893101a4e4c576427f8c0e197c0e48675049a111c22492db04fe4b5432585bb0b7a408c3cc902084ff19d49cf80cd12be1714223844901d239fc4a980d51301093e27d86070cbe072433a824d0f021034127827f0502029496a895f10be0a0e35284f88503111c224864b0b7644742de90230efa1b543d0901e84ff181c8b5878084f319c411a81512ab909de06e826084d724bc4e7826b122909ce0ac899e84e3197c207905f0336415a126c555049909be23393c4849b093434b42658a82098a126c5df0c2618641268265122909b63bb857884cb09944e7826b888e113432b8121114e51da126c24d12a604444974269810622bc2d942658aaa269c13291e50cbe24ba132d32f0f1219dc1268447089a11244a9957b23ca1e1c34b81530c9a) (ReplayFast.packedGroup 6 0x25602281d517660ba404a935915520d041af4095812a2c4417481d517660114a7b8bef01aa07bc554836318da25a430a861918f6318c32b944f18e907be04a8b1105d253dc5f780d5008a4e549608c1b01d218541a38c7a812b0ba402281d5176653dc92b936d18ea033c636854103de02545544341a2161d04057829f06820d945888f8d18e90d969ae8c1b265e1e2488587412af64cb40a98847186d0ba60ea8c7f06ca2aa43298bb318ea0ba42a393af20ba035c588436584f61024990827b17de01146878c7b084e45441a0909f01d2306c1a3c78112c90d0606780d524ae2c420ead15303a9025604a92c083ab0d0462a81d515520d1c1b1936d18d90d8e5888c5507fa53dc5f78417139631d21a3c34118aa01140e5932d25de46cc92b8433019a30dc3c486ff02a6014c4cf80a7068e306a0ead4f70cee011432f9395081e417c96090571836524c0d983a101d20754724435d880207621abc54b12510d068a9827b84f631fa19ec03d037d0b9e9e8914a812b19dc21991b3284a0252162c0e91d0d093638b824d27a504ce207813284ff19b41624279a6ee192a138c75108620a84659929e83e718cc97941d5867a2b6406c8b06829b44dc9db404584764db411d804518aa0534185835e829b011462a8c6d04760534588841903aa2fbc33b939718ea1d0406b8673127907560a68b11147e011462a8c6d0476035420c81d5085a30dc1c9815502c7058c0f48789103e41a44af884b10e61d0417341d58cee03543e78741129a31d20b1c419072605540f4881f103a41a4425886510e609e20a6c23b29ee011462a8c6d17de0534554945d01620d7440a414d84763bdc33c81cb0866495c8d9827125fe50940f98007002e02a48ab857f029901166368a3f04760d040228b1102c62aa4058865906be107c06a830506122ecc5b48407087630dc0aa81e910361fec0ea90f7023a306c1de82171f49058e13f823a808b08ec51f834118da19e40b184252af651845548099088202c4202840718362ecc064811f061e371c0228b68868331b411d834116220d5c5f7842304fe0d8c5544357884e09fc1ab8aa8868331b411d81631a262aa4067865906824cf463a947b17650d06636823b02c62aa40588341147d0d763fc835c86c70d5c1afd4f717dd0d5e058835706bb4ae463a435781aa1fcc3fa947d0ff60f546534355812e2b0a1a3c40b063d000e0018824868b01ec534408382264bba001c08300050d0e04187d8868310949a180c9084a4d0cabd910b265e014c011822906f24b446ee8ddb1ba60d541ba85410a92485c1d78dd6867b035406b8be285e34b6c8819156847708ec63f42e785e20b9a19dc30b082e0a7c9048cd0847709ec11d8c7e866b0c6499c43218f023d6207fc0e101fd0c7e18f921a847708ec51f867f084a4424977939f22a231d417487410f122fbc554866b0a8e101c329843d0c0240343448c1b118e4c0c1de884510c230dc5b4830913a108ee11d8c7e858b19ac583423b847609ee3e98c54847708ec51e8b0f0182306413d84230ea24424ab486990132199c3c483e504ee0bdc1b98c3484f709ec8a98bb084f72fb41829475161d08ee13d84230ea2454c88495690d32388404c863f0c6e0f94115934905ee32cc072912f2382483c1b991fd0f82001c8a3828704764dd4a4c93410ec21cfc28785510b3e188486c82c51e063ffc7ab953b1d72377a162ca370c3a3c7213dd153058a27b45058a011466107c1828d7d122609ec51790b113c10b169b980e922a60b148a98699080a0c84a798a7317c62eec057854701ae36bc2ff8e4f019215445ec432194ce2dd45c08803226e4f22174caa917de2ecc4898c74858b292456c8acb12262c1a13fd31d25f6197c0e4867722164cbc8f292c11ef609fc9bc864a83e71034955865f239a04fc0f993b5137602720f9c42b03e602848c1428b8196010213bd07b221d09be32e855323b109a615084310ea232848508cb30ee21c1c0659096849f0a843aa42298e0a09ba0f6c67b07c20f9c00593cf0f9d04ee370846c81070cec4e38083139e17cc2a382e8810709a40418749221219ec31b89c7067608a4174853b0a7e150c4de89b50e624152041c9c7067604ec29f89bd0a8609dc1348427001619ac22389d3136a118c12787410ea226040f6895319ba020a0f6c33b0cd6112422581ec849f09dc13484270016274c19d813b0d0e271c33580cd0306254c1458992827709dc134842700160cec4e3866b0276194c16283350e8214743c4824f13a50b1619d827704d2109c005822884ef09a419d86a7058a1a1c3008229122a271c33d8d01273e254c13b8980858b0b14174c33b138e19ac09d8653089a1124174895304ee1a244c088c719424e7c45687890cf654644e942e9867619ac09d8653019a1d0419a42c5938e151c19d426984d20cea127c13b0676194c226844919525462041c13b03860cec3298083115e4bbc3c4844d0892093a137d0bb091601b464b41eda21a03740f6424f849e16e212fc1cb0c9507ae942855d0cfe325c0f585d684a71e546b7413b82760cea126c08719c2020400c424b873e10644c241eda19a14e204fc67d013e07fa09dc92f027607b412540bd817202f400c424b8be6273a0f6c13b03da08a62f389d283db07b42ef824b225a119c114816f02ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c9718c6884c3059c196867b22121d041308ba7060a0a7c6348f8d12262a7c8a88b0284c3059c33d91090e820cb413083051afa0a7c2a5867b22121d0421387cd2226190c322915115de106c1588b0a8c8b152c544841b05622a8a321c305016635f42a5832d03a233f448988d30192205406787f9161628d464b810b0c02172403b935484c3280c2a58601175619ac06c82608b3b152c335859c8c6b19ac34446338cda3ed2135c67d04d6546a2ffc6010be627fa2fac0b3148517865718a47279227a22eec739264d176e38194228b7b0e1c0cf45b9874e242a2dbc0b1016629722dac0b1016629922d9c8c711d2511c2c145b18fa63132017c02f2335014e21980528b0714fc2c1427b881e09ea16cc3af05b116b619680448b57018492d45a9877a1e022d2c6530d1116861fe8a9e82cf1f4c1b887d3189a3124512816717aa3eac3358b950c02167634488cd0ff213de059830525710aae27b82aa8b3303ec6ab421d843a1b9c01e829684870a5414c803b012107ae150824282f705ec3ca81ea851700ac14583f2834b096c0d2436980760da22cac79b20910da601c8ca328210c9619283688b1f438c67a82cc8b0f1d242bb45858e764e622c1c66b266915e638b801c8aef109c00545758c0219b43448447118e41a4474910f0aea246c5e245758cda200c8878bc2865b454c0b34245865a3b12121c243048a190c1fa43238056502c145c729283909161918245051515ce3bb8b0c8ad7036455c455b8da652c22a7cfdb2a3e400a16cc39b074e2cba13dc13104f5069616c83591062069229ec2171946423a29cc03d00721662298c06300ce4cea297c5470a96301a0afd08902bd14b672a8f2301ea3592295c1231d69144e06a8512813f005c00494e1013d0b46a5a82d08a5352149ba4475807a11d2293d2bf0ba506460c88d46833301ac0308298830b06146a38d570332357a292cf7f1eb215cc79d451381ae2f9a287c2172802423a265d3d128a912e606c8b04888f19b4803880285a70b4436f82ca854b43d4223416782ce19ec9cf91130fa631342a3866b20c212e40b382d3081619ec9cf82a485a7059c33d939f0fa6444c62685470cd60b4c26584b995f2143425c855120d2231c5488c430ca617f434444cb85a6059c3e98bfb222619ec9cf84cb184a2a440b08c528997072c33d855d0cc2192c27a8b9686af1c5ca7242a5854a1cec28942d3a0c2059e3e986810cf64e7c8898bd509960dc4626866b01b23124276816715f2143425c8c9f0aae207c3c687910fc2032c29a874127aa2a44105835682cf19ec9cf84cb05a6059a265c7d30cf64e7c5ea911302ce0dc4626866b01b2143c57c84b9103e2074834884b0fc221944638c49184a1944a6486890bfa18043d187bd1886289416f84cb040a2d3a287c7d30cf64e7c5ea8167189a03643358371019a3dcc3a0850f18921944130c2612991143e68f8a2082cf1a0433d939f22261f4c5fd8bd506e231340b380d90a5214943a080cd25ce512c074878d0196149c28685570c224f5428783c70f7a3922294c401152114963358c49136e2a420b3c67b273e444c3e98c4d06e207240b384f101d22be4292855d0cc6192c2758c9f0a4e44b48b283dc8a4f080c1e48e488a4b1a04889867b273e1f4c0b38af9097241a4463866d01d213c41b8878108b2546c74a86890aae177c29292e728961e3406593d5078e3a72292c75b0f723a7a0b3c40f0cf610cc0b391131ee60f2410187d30f0211647994523896a12a46cd45198ca63dac2fa956c8a2f106418592e51005144e92b843300160884a3091548a1f03a42788e508a1b03a472784f18a1a13c457a450d81ae036456845078cf64e7a1a0c2a108164a7c16694270ec24f4410f834088a71de406542a5854a0afa227c40b19790f7e3bd83de80e315742e9807123490b4e33e92570866114ca709491229e518497f908905a602a422792ee8a0b19ac276853f0a65094e33d825289ff194c54844fd8ca6193c54644f181aa2f3a26fc3eb25fd13362e082ce85bb05ac33e82dd2315132e1e091a089833e9c1ac9002897f0a8449a44bba5d6325a231c72308bb02a427c420388c6080c22e44b990062f3c35b8bc088c7080c23144b78cda2bfa233cbe701ae2b72231c3ad0742283a1c2d1110709117650d83a717e511668b98bfa88a710cc39987390015113e0b987490e4d11361cd8b3888931124896444b8c724a820eed3c522ca0772224d34f07b90e1618d8384888f1cf439a801c88874eac6f186a920350f7e234957087b7005c2b2930487031ad427c911c82cb05bc0b2427b816e09ea1bfc06729ad0de615082ca82eb19f4217907103f605d406f43718a8e152c622436f87324ce21b6d34d270e38ca0b2c165003104a60b2812903750da684483f486cb01b400c4363a61246921afc113194100c61538030868f28dc9f68a3c856319ac27682b0868349fc17c4339816253aca2e43298be62eb2174c84107f2105c14f83290fa909ee05d801882331dbc08c856683df01e41d1819e812b45ec7544045808a02540f782e917660c3c13d42e983de0254022933d17de0c2413dd38516d107be04a8c5506162fbca7b827a83ab10a49b5416186320e3c854412781d23952055c42f0542103c099804d0672037c09380ab20e101360b081290099) (ReplayFast.packedGroup 6 0x6da31ac5470c691b3620c8938836f072c21980cd25de495c0db91b28d931d4466346c78632106c3ea926886fb10a43a8837d193a0bda02ec66100b91b0e65a91670db61d82360d37125fa1d820f8c15d265207c235fc319045e489c0ae93288d6b148c35a4187801200140c341b7836e53fa291c6bf0a4616ca35fc4a3095e12c46cf46bd9d623a840c98d468d7336a4a9e849d1b411ad66ce8da68d67011c23845db959a176c572434783120d1a358c1652761160e20490d6833b047c0ce8583040d1aa62ae93188bc7537c1e445838b0620121b5c15d06d6489a1a3c5ef068d176e1078aba82733a8c3f2813885d31fecab181d30c520ba22acc6710ce631ca1b3c3a10d510546a3c815103e10b7616e81f886670d9c886413988020cca095c42d21e620042ed87d0803304ac09c801885ab41a416a426d8ab2178c13646a987562cd232ad10b265e008c2e48696843f087c00c4049a9ee01220f7c4210ea2195465040eb81d6454c0f743398ce61aa20f7c0eb148253dc0f789fd14124dcc064830526e624b44ef41efa6e607bc064910b00460ce46ee40eb948253dc075459b8cb6166a075c0eb14610e464d98873082e0c1c1c840eb81d62892355c42d19aa1f3c087878f0f261d242bc876881d703ac52043398a8228d2075ca0d01d627bc185804913ca0ce451a40eb941a079c074830b01d51aa63a092e287230e4421c41138226335234fd5032ae9152e2a5848283bf54e487d8768809303349778433039619dc32f81111dee1554a1291b324ae077c2e48463009102d605a943719f91a6e18d83508b67409c82184ab1b51152e9408408896f3a9c2b78f1c887755549e18d9888131c0486482f887a727c41d2917c83df02cc05889da825b1a6c096839722a2059c02281ef0a9617a425b85b31856102483488c707a61a22204c955160507be9818397081210ec0b39151008a17a409684b70b662c0c0ab869f103a41a440488c70d121a0c0f78c0c8d3f530c634469d886619fc9d7958323650e5e1cb869b825a1a463e98c488ccf151c22345e18a8e1ac2130d33104c10e5e2f0868102ce08ec2f48669282604b42d98689119620249818c2b28c60e5c5ae45e18d02059c11d85e90cd204b42f046578d12520c46345e1953e16cc3588c0c8b67151c634459d8746081e10390f68b0718943f343d38c4a0f4c58b43ef87de232a2a5c15902ae2ba2282c6a30a0914fe29f8a7b02462a6a29fc11f02423022282c74d03050fee3a8866687a710743c58444870b02bc5c44371873e0fe421c412d8fa604b21b3d06b055b0fec20b8946840f047c45e412d840e04b406687410ca218042d8866b0a7e16cc344412d86e20d9c8a880cd0e9a1d243a093af25de10cc0e58167070a101418f812d055a4a3c1e9412da75e03343a09151070a17a432886690a961a24465880911921fec463886111d2518c282900f025a29441cb8a888a0b10149b4838722a24bbc3c493af154630c40968ca702b2106c84e43858bd21944334854b0d1223243fd88c711d2195c8078a7712022efa1b8c0cd25de1e3c3a693af0396059c1b8840507a2486a1b8c3670bd21944334854b0d12231c4749151019a1d0497786570b06033c8008c9686cf059c022426b8bd21ac2103c167040e01142f486690ca20dc434488c720d22be4a6185b0840f09ac71085e104d610240b380450bd219a41c280e90ca2152c5858add0d12167406c88c7119a23a443087f9201e14141038741157a147421d878926d2060457783871c7655dc1b3438582ce01142f486690ca2152c34488c720d20e122f0c26b0812059c02285e1081245141c3939f0c6e07241ad875102ae17a433486510a9615d4344843b20fa232c55e950322b6202403c920103c917860ab85e90cd219442a5857516162b74344843b119a2af43fc820684d7523c135457582b2055c577426b82ce01148a985e90cd219442f081570a961a24927841d0aea09ac54445e18ca217842a5956c8d0f080c1e48ee2803f14fc00f4685860252222bac5e90cd215d43448751118e232483487fb0bc244ac0678667845641f4481465795461ac46094655a64202641f2837305ed15d62f486690d12231c46490690ff615d42f0910d14ee1ac45df45e195ce43dc52645758bd219a455185e10d62332420f8bb88a1f1e649d340418856103c0e582a100810fbe404839687a74b4464b43d18cfe10cc9f0405585460154968412d994e51c41e883d3023a26445e48407025a0ec4931420780f2081a1c2d24b29862f9a1adc269097d08861e88ca6825b085c205923d054610b418d81cb06b6088410f8113025a4a141c28c9683d71bfc18f40cb854e15d205bc3ef07ca0d32020c04121ea1ce406580c727b10106150842b081e072484b82cd016e07ac1fa82f501c201021cbc159072d0ac610b850f12660d3a135c8c9056209aa25bc66b096d0e5e03c8397033d0aa623182a909f1191687e935705f1059e28381668c8718043584575885244fa172c0b314bd0aa615482f68563231c46490690ff6443c87b8cfd16f509ae3fd90f719fa2b02130c41b045e0b920b3c26117c2059c33d91090e82444c130832d141a152c1358add22a218045f38a7716f219ac67e889f0b4909ae2a586510ae909860b382610c4e188c32886850cf64424a09874104d6)) (q (ReplayFast.packedGroup 6 0x7c34885510a1913666268c250dc62e52222c62509b21112333c38b06690f661fc839d102d0c3655e841d06190e5e1fc949a861b1a0c1cb8abc816b118c325407f861a01fc10783d90169075e42d81d68c5f0e2c33341f18c5e520206eca8115122a8c52d8a4d14ee03740f84667883e1afa32bc7d317f5193e33486568c5f219c43487e1116a4c8a114c22925dd0db62ff82df06d9007e33485e7003d17fe3e98c428bfb10741cb401f8ca2007a2fac16b037107c61178319071607c219fc33f20c500ce1078032839f0ed40e741f1883a07c218fc64f063d14d633585348be7106421c40b5880602d22f8c7d31521179633992e284d30f8c13441178e6e045a291c5df0a4501d62d180748ab319b42ac45058d5a1412096c189025910f610b8bbc87b70c9c21e41dd8cc607720e6c1cd07b509a69d7826883eb07d478042e585ca2a0a27ac4f52a420ae46f744f59f1651b47f2417782ee06fa235c41715b909f633d81c90c160f74896949708d6459427a86b080670c3c1d2827c800700cc10080030b110e3e1f094c480bb198432584f500b904e618c838f027113f664e8726829b053492544d998aa057461243298bce0ca2267c65314d505162f98144889f17d47b88ac6870b0c3c083427180864d3a0e7c31b02da0064065c1cf0195089e0d591b282cf02c41c240a3864e028c0b38227267a1712113c167064e028c27e812d0e7609c20b3c327014632849cf86370c7e1d44113812d02ce13f42e289ef28c64194a4c93410e7e1d843b286f9248a437c26784d90b2e113a113c227064e028c77085c58fa62892227c44f147d13fe9a09244844f18043e984ff1a3e13fc2e283270146089caa785f0844f4e0c20685c50cda13f419380a30d02419c8a29303070e141c65080450c3a06043c4934102ae3bc442f82270bca2e2c1878b448bcb055c20e94f9227a428a27fc5c5064e028c2f284ff0be3141c2d8814118a917961938ee10145171627e832701463b84229459f80b21d7a2c8c625220d15369db8aa284ff19a413f4543a25e542211dc23b0b4910eeaaa843b278637a49874519893640ea287c42f16ee07da0c8c03b2a6506360c6819089fb0c9c9d780a3a91e028a227ca3b1276287a051c7d3144a10f410b80550fa6114c0518d1f09fe05042d840a388a6107c0518c531992206c45285e51522553c28740a3825a4184229812d0cca107c62985e50f1210340e4893b0f4a3094a888d710b22047405181e4887b011403ac07526ba13f20a2c5fd173501d603a814486db19b48868543200d01d627e821700aa059c196868101d210f421391130cf6518c88487cd06da01d42c3443d865a19ec8848741083e19b4a1f80d5103e41a442587e1118e0f7c5d585ff0a6a189c31a43df860a45c20a2c4fd26ba05120bbc19b0379051627e821700aa03a419681670d02109c889867b0f9a47243a0858728c60db403a844f13d627bc28c8ac9155a0c2436c4075880a1574330877b08d20f7c0bb90b90b8a241404b814500ea501c21e451996161b8c57744fd8fa631543e984fd0a32085c348832d1afa2e5228cc4fd042e14642d687d30dc9146668f85b10fa61994aa7866720fe288227ec05508a71f4c57c444f8c9e2c321cbc15d249d085e10b8bbe863f17c42a68688842f085c9ae83ee828317a40a04217842e2efa0a0c1412985085e02a83ef141a2b74336860117ce151c18f8689042e169453b42179a3e085a18fc8c720d225549818bc88283050431a42178c9e2faa02ac0550fa6085c18f8bb722a61f4c02a8217063e2edc67f8bbb16da0e5c5368653276e1fec46485e70c6a2ee21cbc7d300aa085c18f9151176d0c7e9b18bd48477227c9db421780aa113c5df8a0d22a21a041cb831f047619a42f4809928c60ec45f38bc914ee2cb42a38216863f4544196859f17ce29dc5bc8beb0cd60c7a227c05507df1f4c5ea431f8806151c28c41038d5e529a02ac05502061f4c3e58bfa856302c40578b7e852b13b4376421787de16920e0cc1308f23012081c10300aa304c5408913170905a62759496820701543e9915117f5029ea489574804b0a54012900880ab0154219909f0fa601547b9804502d2102c33f843326f6029c41e82b10bce10cc33f81031522194c2d88c2501b218d43c58b4f040a231a081c13d0782085c5b7844f02060704229429388f214dc4c787410c5e0a4a158c40b014e19fc219937b1ee6313c27e8a91063e16c4977863504164d0442f88c907821fec158431f989e102c21981cb0b62309406692ef01b218d420d87410e9a231ca0d831e85270a4c942416980aa10cc84f86e8814f072c18d83b502d225f46b88cc3192e029ca22823f01cd1ba63e980550cfe10cc9bd86e58dca16c202ac6e900a91bb629a88990c6914d62a380d90a691ba621991f28b3f4bbc066874902e6101433f8433039610f62cf843c8dc7106c371459f8cc2525c2ae877b08d24f948e8859e822f15449fd40558fa619fc21981cb23660f4497f85b100aa10cc33f946103962e5406692ef12261d34548840d022e059c18f4055865a0152372ca9112262e52371c305053e19ac06c854722e21f5c426862710e218d236cc07908211b4e917876285bf179c61f420590c22114184839913a20b7c10244c189823bd2208c54701b21ff431a41b78822) (ReplayFast.packedGroup 6 0x4edc407881520d21fe440182170a0e01149138bf70ea2015400b83b9222e0fec36483e5071e033c11c814d166e14bc1c24055802e4ebc02a41d794c22e320bfc389072d04ce0aa9468809b072c207946102660134192416989722b5a0a2d05b06b90376031817e80bb179c2d2401f859a0b3c37382a3008614440624017803e03743e580dd275e007c8a88017270a017453b8be716f2151c335823b0c02283202ec05d01ba03343a0801f22a205145358aa315120ffc182829f0a8e19ac06c831908361f5c31881f2828b017400f8017270a075c20081c3060a0a7c48993b71862203c66c931480bb007ca19801781ba033497793af003e45440a2801714ee2f9c5bc8bc90ca6151c33580af047601740b4860113f505a64878a0c80bb20f433f8427064e33fc9a094251bba2cb41128966802f051406e80cd0e824bbc3c4801f22a205a400b805d03af2eac50185470cd6190a02ec653122628d4618890f16c1005e200865301ba03343a092ef0f1219fc9d781cb003e109c67f8d010ede4bfc8d9925728c2005c0a980cf00b905a65358a5b02ce2a2202ec0450cd205a45d585470c9e26dc2ef832900ba2e9a0b4c305122602bc4238c30828b03749d7801f22a241dc88980450cd2051453b8be702d228320a2c01f2226011406e9077019a1d048a8814514d627945518a5b060a17a42a380d900f2104408486270fe623a429a4145a226011433480dd20ee05145d58a03286a17820a2c6532226011406e9077019a1d0448993b7146a2d8440785e9108a05120b3c2610ccd051608f829f08020e8c180820f0b3a0f5c0eb40dd803e03740f78144829b4e7c320863719421e3c3a8850500b20afc3b085210dae060a0a2c01f02ce03748a98145222609fc022832703e205342a3822303b22de2111c5470ca604b20a6cbab029a2f9a0f8d153028a03a42828aa314ee29ac2a380d7060a35f41a48f8f153e02b43a091090a3a18dc320878f00b214846818e6e828b2c2c5268add12262b3a06ec167003e09a433680dd028a32842838789008a02641c394fb1862287c54481698a8e09aa0a2c01f02ce03748a982690cda071407481f1287e107c06a881b0ff653cc11193c914050376134866d02ce007c06e8ca10a0e454c3c48045028a0f0c364822d02d230c45448b8b0a8e07620b4c319083a0daa0a2c66d028a05a42a38e05171607662f3823a82d330c49a98b60828b2a249a98a5a81bb09a433681c502ce007c21380e901ba0f0c9a1936903e20fdc1f283e7287e107c06a881b20d21fec46381d90a8e088c65385a50bce244c5d38045057e4df433d85770e82045c2f281690289088e5448a6b06320c1465c87d483b315345d540dd803e09a40b3827301ba01149be867b0b0e07640f8cbc914ee2f9c35b881b0ff64edc5bc41d98e8219b4a1f841f01aa206c40f90690ff6212c46383df1756133c2a386350c6617945d384eb14d610040ec80ad022e502ca4b814481bb0c9c06e81f1029a088a139d153003d09a60b38b0b149a151c33582690c8627ba134c01f0132007c19383c3157a09a43a8944d0d823e0c5674269957a2bbc585842701d24fdc56e80d92735088e58e862f171507c67028bc882cf4dcc00f412d8bce111a019c16705c9007e00f85c500664ebc1f780cd0e821f4c300812d008a16b488984d8825b00cc2d8801f0b8a4ebc1f780cd0e821f4c06c874925de1e2409685a303e2088c08b80828067007c2e2812d08a619b413483ef287e206c3fd93c90be241840198b95060a114c33683ef287e207c3fc80d5025a16c40748547068a393c2a885fe80670fe401942699942141c2d88789008a050406b85e90b2107ce0f9862c83e319a45ea8c4d144a309406c841b0a8e17a40ac81f0845f0c2c1394033873e145a00fc01f275e4bbc06683ef0b621e243a080d90fa63dcc11190770065088e02285ff05be11e429b889d0fc21f7c46695190c4a18d2019c01f0fa600cc9d783ef019a1d0402285b10cd6179c26c85850d223eac14a4033984a4ebc1f785b101b20c9c1e38b4f061208bc1c58e62803f114c2d8801f086232843a885070f121f4c019822304d20936282824c84d30b7c02284530a8e309420e84450bf9088e28380450ea24f7465087890862494438c808d184a4d04a4c87670ec20c64a7c85510e7e0e1c13482c7053500ce22985b1003e1f4c283804519421e2406b8547064e088c2ff82df054e309417f8b95169e01f4187803310760422153d3530619088e22985b1003e1f4c2838045273e18dc65087890ea210c406b8327169e4d4c2f383a5184a14143c782a705fe2e54187820f063e540c1118f74863f39e472d8617260e116473e42ff8ea2328421882a126ca043c8508cb32a061d8468e82ce854f114c2d880d70a8e19b4193837321422e54187820f054e0bfca8182231e0215443488fab0d750a9e1f282a7193a1c542cf8547172a08ec97885f0849b08e41dd82f706fa0a9c126427d87f20e741898438803f16c4229866d064e0fbca1f9069118e1f4c00f85ff063e314c1b6832d172a244c6be85f104fa1a421b6c5ff0cda50fc40f87e101ae0db4022401f88a616c41f780e90fa619b4a1f881b083e035c2a381c5003e0cb48898b95184a35f418c86910faa1544660436d86da189c4c7401f87de16c42a38453008a))) (q (q (ReplayFast.packedGroup 6 0x31e22ccc017150d165600b8bf48b23005c61c4573802e28e22b8c0171865153600b8c508a8f005c5f44535802e31f2297c0171761148e00b8c7e8a43005c525451d802e2c0228bc01715c9143600b8af689d7005c51144d9802e311a267c017188112fe00b8b828973005c6054489802e285a235c0171829119e00b8bf888cb005c4f14453802e2902224c0171769111e00b8acc888b005c5d44431802e2e92208c01717250fee00b8bae87ef005c4fc43f3802e2d9a1f7c01716690f8e00b8b2a87bb005c58d43db802e2aea1ebc01716850e9600b8b4c872f005c5b54391802e2a3a1c5c01715390e2600b8a7e870b005c5b1437d802e29621b9c01716b50db600b8c7686d7005c550435d802e2d7a1adc01717bd0d2600b8a74868b005c5f6432d802e2f4a194c01716110c9600b8c10863f005c632430d880624620b1c39302aa106418580d502c50c0654880b118910bfe39c94e881c719dc34b80e30d290b969e8885085bf197c83f80b8859b0ff44089476858b0b1452780b314a90b160578b1884e310c4976426b9e2a16646eb425987c249e210cc1e124ad07b639d821883c34ebca48417180ce12220b7c0e92701059632f91cc828715c44df800c826f013402281f902864ee208dc57315cd02f605e811a8253197c02693370089046e2ca879b202a1eac82940bd8eea23043cd904b0f6e405a05cc04d008a09ac009c017023602e4055804d008a444c0098507297a04a415380bd0f0253747dd412985220f1a093c0170589004e08d804d008a444c38c83c70025046e02680450252049c05c81a9036a06bc09b866307ba15740f093a1225a14e41f186e122ca11c408d82590bb104de00b94dd0f0204a405c81b501560134022867b273e0a9c7f487b91fd502e6093804d008a059409b83dd2742182c89680b904e1059600b94dd0f0202ac02680450cf64e7c1538f22817353c40dc923901720592093c04d008a049c331855d03c244b423281ec824f01340228f730cf64e7c00b94dd0f02049a094c04d008a05c416f82cd017b198c09b855d2742182c29c8449025206ec0b780bc859b005ca6e8781009a0b3402242df82e202340094171809a01140b8860b002e53743c082cda22652f47994171802e013402281bd037e05c409b94bd0f02537480a87b920210b163c094dd1e650afe28892da8527005c43d41e58d6a148c0f285b3094e40aa0f2c4b32ab1077600b8bf90eee3142009c01701560134022850700260f74a6e8292802719ec0e487810cc604dc2ae912d03ba1194009858103da4b9c96a81e481fb35fc7d980fd1c010a9e00b93d6854b005c2ed4295802e5232149c293162a3eea149c01706ce2fe41d28b4c84ff005c62083a1180509ce5b28777166d02ae0268045015609ae3078675197d02ae13580ab081e013402281c9097e19ec88987511ade54349b2426b802e103c026804503c253743c08f73024f09a4093824c83b3005c60e8c3918ee07641cb4269802e2fc2130c017183a30e45b583f90721093600b8b12809b01349ca81f284771eb482540c18c322672026c04d29ee085c0268e21018108b63a884310499030602693af0182005c5898c57176a10641d08cd110e641a4a288c76844b005c6118e0515ed0306207804d03920d6a026c04d018205b49ca8bbe82db4dcc06081f101824e540268ae70ce2492c40f87f926da4e545fd830b181a05b45c284f7182505b69ca8ae720be02b40b6422383e6085a10fc01718ad030600b804d0182085e00b8c1c83e7005c060414387c24ed2026c14303e2005c5f8804d028607c68d992572582014c0d380a122ad01360a181f1002e0c2c20b832720ee46cc92b867f086630e40a980cf0f1622ec433884b0f9a0334026874122e22ed20f8c143002e454462b41d990e641a4a28412781aa049a0b6c41f01aa197c8f2853b11e5053600b80d701aa2f920a1c14315ba053432f8e05179214148f292c10aaa50540748be70a2626a45ed414d802e2fc40a1c143029a197c1fc83270b460e840e7936d23ca4b0458185550c2a2c2c1408afd161a0bc43c084790eee05b20e7c30b082e4b94925416d88ae40820a6c0170286105c1fc8b130616492c83488732975050e9b9801702864db462b4143a6e6005c1938c5715f22f5462480d52582185430c917318a61e0462182f108ae0b120a0c017189500a6150840b1cb200a41654135a1b61d8a065c40b076a032c0e7831b24c605b410f412d883211aa051c0d9052501d6150840721560fcc152405d88ce036406a8b0a80ab0f2c04c401780aa005c0a08452802f079c0a080170cae01d4205805d0ea24f741ad405d80ea050400b8217026a050440185ad0cda01742f89061025a1a4202ed069118e01742d64075802e050432b80a300ea4e7c28386370b62151c0a1907f0282011433681d90be1050e3e98b9480eb050403a81358a8e16c203ac141002e085c4019069118e195c03a80a30cda05342f88135081a07c4056814303ca193433286890d2235f419441f182820d244908b94829b050400b8217100641a4463865707b619b402e412d8ca204b20a0d373029a454c05181f1029a0154051801714322a045738653276e203c834880312aa085c28381ef008a0504618414da6ba005c540814d22a607c600b8b84829b005c02a8ae7015e) (ReplayFast.packedGroup 6 0x2f6ca2e88150ff202c418592b918bd106e33b86aa882b53dc18f43ff878a355a1d4c73b0bfd08ee1d487af0f3208ea1d4c3a920a61e8c82443a98f421ee482843a397b6443462f41e981aa107c92581e9008a05548898c26809307c402441c7823a4c740e3439f8c9e29ea1c6cfc11fce13d4a078fe4832b193c54d80af1745062e0c580ea831b27d40c6819486df0fbc1be890907090d760a5812506b90d86320869286bb03ac754835786ae0ea41d1846686af0e941cf83ee824b0d5c2328489024a15ca1abc5e70ca20e221a2c66d27cd0b5620c839505aa492219dd11302c6309a055d39501550cd627685e4863311c4ac3846e85d341d437080210b0213cc23842bd871216647028520853b1be4879420f854a035c1ae8325041e111214ac60f0371093ea28836a846346cc034925683db07b423383fd071107b61fc8401072107661ed945106b9070e0748e4702ff05342d980d90651059e3d08e5281470d14182852e813f070c2298167049e088c13f821f0b220764126821f064e02e42d681610a6a0a540bf88750ff651742d8829d063e21e43fc887310c20c6420a827f0cfe0db42a2809f089202bc15e810704d2033c3a88644813f087c19380b90b5a058429a829502fe21d43fd945d0b620a741b6867f08660c7c43988ad11d2072c0f693af04d2028c291816b013e182c1189496853b154404694be814719bc2f580a2852b087c18593af04d107662c88e050a460764185850704d1076619381d8849f070c229938502cf070c229824f26ba070c22982170b220c64127839707320db48a9844907fe083c0b38523009a1e2c2d680af052a09a49d7939104990a561b786851086219a0b3c4270cf6141c9be87cd04d21d043c48166849f0e5c2c88399043e0c4c14a844903e6085c12781d90499093e1cb824f0b2209a4a248334852b0abc1cb8591073207cc10b80b9078e083c2d680af29e90a4e12c82f484ef119c18884be84c3050406c832c845f0a4c14a41db819237540e8c64f016610c20e1c1c303a2164410f824d03e6085c0ed852306da087c0f98591072606241e480cd25de4ebc3a087490f1209a441e817301b209841ab833b0891076e97793af0f1208bc13441c383a209342c887cb089207cc10b838d22a216b4200811f03864ebc06692ef24ae46cc13487410f12033c0a9841b0d8e5204314886310ce1fec42c884b03b60ba415a9170847b111c8a88a6a83a307442c881f3042e109c1b6867304ee1e243e6867b0f16148a0e8c23d0b2102560c481d1023e025211ec15503120a7411e81e703e61a1c1e4948b029a392214ec18903ce141c0c081f30d0d071620e81c510d60a741b046019aaa18047534637823e02bc75392151ba918d60f9890108cd18cea4893f88813102424345198c6618d428c86371b451a2686a90d682b3055c0ac8aea8d071ddc553457f829615fc988424b84964ebc126424b83e610f410f84530d061a24224821704960db2344c217043e114c1cf82e31bf11a0e10f8311062611241718396887b07cc10b821f275e093413f843d062608b41cb443d88320fe421c83e390e641a4a28836c80ff09fc05c807f07de119c1c4954d0832105c28b93af087901fe05c827f043e16b4188807f19f2106420b83db275e0f8a059c0b3015e0e2a336c2af0c9e02bc54942b38cda0aca340c6f123a5075e32781d7015e2a2a336cd4b008e41ba335ce27207a140480e46699d4e04047574667a8aa4a0a2bcc7130af11996905869286ab09441aa43778c0e35cc1bb933a8caf10f418584668ca71364185835a8ca30484235464f816202cc53545fd860a17f22cfc56f0b3d0cd619a887707b1190e1be80b106e518de31a84991b5518d63198519095e125c6d24519896612c428c46338d7254f425a849f206d16ee2649230889b18e494a4443875a11320cbc40b0d35005631984431bc600520c7c5bb2a51062e35e818f0316065c775418f9abe063c6a74633888618cc253848f1b4918ce6cf849b203d18c668c922312bd188e31d91c6840f0e9ca88419d833a188c103440d881a4aac0b29257033646ca317c62f2ae6361a317d3f50956127c7de462da9de18b47e784b51fa118b624f84a11fc5189e8f98054899b54e4266410b821641640e946059d52355c300d4a1295116de2db80af14e106564fa8d4f032a3a822ffc5530ed1054659e8b5902a22ada2fec30907b9176e1f180d906b90d9e30e83470643178419042e98632047ca67427f8bfa09fc30284ea84ff07cc13f42bd86160ff40e180af05d2085a13fc21f0c6218b42ed9113008a141410f80130bfe0d9c11686010c6618bc18583fd057a189c2c2827f090611e436742bd907e203c057829f057a074c19582168c5b176c8898045043e0d9c116860120d2492c83b862c8c670c2c1fe80b1194e20543fc92b90c630e84192462f874212e2316c3a10a2d189e1d084be8c4b03a492e45db83e6176a302c3a103e61222300c3a1087917fe1d083888bfb0eb41d381f308cd17c636b86dd0ed1135e26b803d08e517a633a93128b3f12a443e88b90b3d005e00b94088bcf005c5524367802e0d9a075c01701d5178600b94dc8bb7005ca5e423d802e08f22ecc01711e1171600b92c48b67005c56d45b1802e31ba2d6c0171555169600b8c668b3f005c302459d802e)) (q (ReplayFast.packedGroup 6 0x58c615911312b201143a08c690d9a0f547c645259b5a411424490408327355c79681931dc514660748d3289ff01f403d83f6896f444c04f444b8f761e943d88de1001a52bc6f243f38312025c03d8d24819710a406541fb8e02541a08cc3f30d9a0f6a010d2590b361bfc01040b5a36603349779257023202d20d7c27d0182050a0b4c77520de09ca0a1c27d036a4d140da81a9013a0ee413e80ed246206bc34b85530c7212d402284e709fe050a04ec4b7013a00f413e81b50a3102760d781b504fa07ec04e844b02d107ee32d931a82d353dc0b4409d84fa06a404e81fb01824fe2192c56d0a4905a60748ab31c8e0c940b441eb83d61f3a273c4e71e8e3d5c22b8f3c8a3325a4279d34b08dd13a601e831889cf139c24784a51e6d139e7a284651e75112e25b827d035206d427380eda66e18e4225930901d9139e02284b703ce09f40d481b52462424c2738e511c9a169c71c44e781aa035ca7b8be689c7394472684571c95135e06b84cf862e3932110c0b101ae150408287f30fea41a43fd82212511133633a869722ee1314a2b44b7818209f225ac03d08de12ce32d8e14896312042329028895f112c99b43618c760d82256cfc31fa2115c7f144ab9f82123c7de42cb97a20c245a541fb835209f433c81fb085e524404e427d835246cc1c3809f076a0ee41cb80b903da09f4233851706260b2a13ec09f077209f410f43e3887a09a213ec397049a10641f1827c86df0fbc1c2877706dd127e24f84950b3912a668787810bc23c8a127c24f0a411236246870e88b7123422d445f891a117a23fc48d08fd11f6246847c80eb12ac03a44a7895a01d2252c4a900e901f603e80748947152403a44a18a8a01d224fc5f700e9127625380748937129403a4499896201d224bc5ed00e912562f580748927128403a4491893e01d2247c49d00e9122624d80748903126403a447b892e01d223cc49500e91196249807488af124403a4443891e01d221fc47b00e910ee25a8074883b12cc03a4403895e01d21ecc70d00e90ec6a2e8634846f1bd411b41c5a3c207121d7d2db09990c1e18383d880af015c340416d85ae05b208cc5cd02310eae36b84d6855302a4154423780be120411b43a380ea18bc87d862c873f402414b4399894601d21bbd1a50aba149a1b2c5f900e90c563d88e548287050c18a4345868a15ac557434581aa035c593433b8cea199203dc07b00e90ce629b807486631424a4b426f8b6e193c5b840fd81fa09bc69442b185620e7a0dfc30f06262e320c2c1bf030a03aa0c5c1b903150c9625b8f16863f557440e88090bde0eb40cf41e583ca13a403a431d8b8e005218bc47900e90c361878448859717cc439906928a20c9215cc42f21aa1a242a5835328e504d68e58134856b214c15a8ded056e38a215ac2b505723e22163d0f7023e201a137c10101f63862106c20d075e0eac1cc8a1a841b110c4f9420789ce146403a401589c6005403a4205887601d20f4c45700e9071e0548364838b42bc05c41618c0601d603a833b1885032e18e80ca80eb0c7c03a826f00ea058419c8a9718b633f43e58b9e8273047c10340758272523c57e8161063e0ce454b81e9080243dca55811f074e18a432c8c6103a6316c056830d173e101c0e38bdb08460a84855940b0596083416383170662215c42e81c51016309c20180750cea43541bb41c78272058419c8a9703d243dc32c8c5b295631841d3811f15fa0c7c20f9511038e318a0f4d48f180904e609c8a2c838f154c8c64161868a071c0b0880f063e04e4997878903d22b7ca7b946315f62b4c0748ab5012e03641d78079040a34e41d88c2683d3203c83481c7083a0e8c18f81e9087e53dc5eb443f901e41a402294c3038d10761a281c702c2204c4048427180a318420293030bf610fc613838706722a5c57e8c6102aa36521a2c1c7101e0d1418f4415aa4608ea1a2d57b067209bc20a87cb068a195220ad32f0f12442c09c80e31a2614ec3a080cf2af6054c19c80450bde520c3e58c590b6a008a0e3c31f027203ac137813913ce04e44079069038e28ac8898c270d6e289a0e3c31f0272071a201c31f02720ce454b8a2d18c617bc2dc815302ae55ec57e43a391420c7a0e3d24b29ee281a0b0c31f064e04e419c8161038e052c3c08f0b1d69058618f865b06722a5c4098809101e41a409c8a2d023e0e9c0b086792af64d1c3494161863e2bf4a7b83a2827304e40b0915326ba2df209cc31f064e04e4450860f271a1e0434b8f590f723d7c3ad910a8273058409c9153158a2e747029389184d04e618f8339152e33fc3e5932d19ee2e7461381391735058619c8a9708060abc18f809907860ee41df8c2702c22ccc232831f06722a5c33a860f19fe334c56f8bfd17fe10744e54161863e02641dc8c27077e0f0c19c8a97055e10540b0846511423182232c677265e109ca7b94a526824914a7e44158772309c1e1831f06722a5c20a816116a1105667b88a1156a38145a94339a6e60cec267936d063e0cec9b98c3b082a2f2c61e854109da19dc65780490f9e0ce4578433b86764db418f433b863e119454b833b00922bf219dc435063e119454b82df01d60eb420a833b008a2f6caae881f10960c7c33b8419061603540b181cf184e0f5466b8958867703ac20a831f06762f6a232c41518b6) (ReplayFast.packedGroup 6 0x2dc189821e816f07cc2e283db07de381412583d6813709fc0f980b90032000c04d8d651e6601f40d9838507de539c1be409b83ba0c4c1c2877707dd006600c85c50ea207cc2e286c32ad1006600c810c80b7540c92e40198c2a1e0416f860f0c2a000c04e805b2a46466404d83b50636102c9b68677085a0c8c09580e907ea30bc92e82a327a2006204dd523049235a44e4800d068a03a40b3405b8c1e18540658212800706c40da800300b6185430782df013602dc086836901264fe400780d128164e04346868b0bba154c1c0877c821b53dc58a40b7869e02dc6cb8ca5021a502c9c0868b024e0f842058208824f02dc1a683e903d64bb2086c34f0076024c068d36d27a1026e02d82df0c2a000c04e87810102026c8498e54813703e40788f531bca154c172408184e60c4c22c405b8006087c18983968007000c040827f00b50206305827f03e606d4093405b836a06ac7718003008a016c1c18f29062e0db202dc00d0b5e48c400181b504fe3ca2001c087010206d40d581b10c2a183c16f804503f20854346868b031e08cc19180d1000603c4726913902b6543a001c251034a48ec0ad828f1e1e3ab47738f291bb63bfc02d810d018a026c00141a5834a519c6eb41a5818a53440528279001a0694a94864a834b1e9479440d18646119413880f101a2378477680c529a216bc052827900190346078825124760a3c0688dcb1dbe3b7406482af09dd034621f875d01a23cc4786958d1df9034607881a501a23accac68ea481a3043406841a59ba23be421b80c9055e0692068c0030b12026c0688825282e213c8688dd284e311941288e391c6e3924729923b051e3914721926111aa1622119c5530429063e04081f9042a1a2c346860f008a0b7c30a80870356154c1918fdd1c963b940788dd9018a5344052864b031e4ddc7b74215835607e411993810c1e011416f8615010e020412881b5036212149b68fdd018a026c10a843f04e23cac7578f39021a11940018f51051e3c02138c0f90886392a119cee901f238e210acf4301f23932109cd6904e107e604e814fa9ee03a2079d1311ea50276029822700a603cc9d7809d1a2603049c28632813b014c04e808d010e053c079867919a607e491884f309cd07e633c84330f9e1d6c34b41f188de139a04ed3af013a0366185831316590276029809d275e03cc99682470cf2053c0228cd303e203645378bcd164202c40fc8555179e0b9491883171c2e096c6fd40d981e607c41848a530cf2334c5a380b1029e011402993af169203640fc855505ca48c418b86331b7507e634b80f2829f03cc02993af03f25244030814f0182024a0dcc2cb06160c4c594414f81e6014c0b5808d01d902d605a831106162dca05acb91060a2f42029c0f30cf207c49d781cb016a08cc10983c100a605ac0fc81b9292253840e3814e80a708cc07980450182014c92b80a1042908ce05a80f30cf210cc97c421381e619e466980b5265a07c49d780c1113618e416e804504261f2c0648214842719e40e58b15078e102c977843307a207aa05ac0f30426011433c93af039603049b6843319ee02d4a1293750d1a085624a82008427183c85342019abe03ec6ef41c78cb6157499d81c70c9503ce83b809e81a7139c023833c80bf017c79e84791e8d017e24984a71e6d015e6ed84931bc1014628484f8804f0144069825105220a1c0798efb0eba009c6ba8d831b16017c37a84570d96360436b92c90eb6349c6c682bb04262094414884f11c2015c11991cf1a6e0b5c27d80cd263e11c2013c75d1df6009c24880751fa63ef436592c90eb60ad47ea91230e3a4cfa079c0f31b0a12447e640f388f612646c140d381a606bc04b40d381a6466437c80f309221e8c7ec40f381a6466437c87a31b21034e06986d7248a03cc2488d8f0f3a3642079cfd70f3a3f62028c6fb00a212f48cc848701a7080403a87af1f91014677d825105220a1c0288d7501a636041cc8d85098603cc69b42018f5e363a079c291050e35d4128875d0eb6362c6c686f100ae0b843a240d399221bec10080f30f5e1e8c6c780d31b2103ce10086fb01e5080696484c30eb61d746938d371b1a362c10988d500ad0146143829104a201d424c8efb004e1bec3d787a308fa01447df8fc91f96341426186d50ed61d742e78e651f8a1d6c3658fc701de015c701883321c208548918327055e1e0c99590d706625062028c6fb00a23f847ef8d0901a603ce1a980f281a7420c02187650f8a0ba2028c0511df6009c10092c909861d6c3ae85271c1a38447098db51c1e1c7491991f100ae1bc41708dc91b9a20cc41a810d11ce0d0c06987468a4f130c37d80ef1ce632dc73885cf0fba0ba223ecf951f2e4b242618df501de397222fc6750a6105d6050914b02ea039a22dc6a3090d000622f845b0002150423e43d58dd61b1444688db09190e860028472859b2e9c0b1c5b10cee53dc5f0841702c601242d08a9f18d20c2c06c83a101d60eb4166843918d621e403987f900f6128408443a1a5de033437f8433039633dc99693b918d61e5c1e8804504da1dc41fa840b1819058e21a8b0302c603ac16f85a129ee2f8406a830b082e31a4074945120d221cc21c8387072a0e843dd87a5185630341918e731cda10b4282878f13120c6c8f14163a9ee2f841858677075a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c0df820901e206e40a78248837342d426182f91a8a34ec69a82db037108260df822d216a130c17c82131a4506fe07d80f5037e01d412384c31b7106fe07d95411c3a130c119406580b6019407d825b041206fa12dc0750876387a032c05b040253dc074821300c9091e07d80750922386a119c4791c4d082607d84a71c3906fe71680fb1b5506962528d5880cb34ec2528d4280370274849800301a2054416f81dd00b6006c58a81bf081209d200dc0d10aa6027484981af0006054416f81dd00b601943ac875d0412096c1238213003609c40d242098eba424ca988ca50efe084c1044065813a424c00182cf2a623294133821309c5016e02d909300c9016e08682330aa60b3c02d91b884b70de41f090be80cb4fa493b8065037e0b3c119c55321c506fe58a944105f2154c0df82c5004507e60fc81dd000608cc12d8249849203d4136425b84b608cc00182759f42139a138cb4f06162c940588a5084db4d54124849101f636ea12dc23303f20774068815105be027412d80f104260be401182678efe0a84149425b8006138a124d355045a03c469e84571a7508ce06885e9050107e60fc80d0845b34ac69684571a5d06fe189830f037e01f45c7822114d50776068815105be02740ee82e703ba0274a8181dd000608b40bb81dd013a000c068822d229603a40a882df22d20a8403483c70e760cfa116c03727f10776068815105be000c04e81dd035e00dc04993d100ca018c2a9822d01f208cc1608495008908ce260854f156108b60318065045a3a447308e791c821284119422d80ce08b40318065049238fc74484570b4e3a04022845f0755092623d84a11c7a397c73a823384b60d6459f422d845a08cc749847b1d1908ce201848f1d1108b67488e8b09023a5a104c2091d063a2c2328e968413082473f84a51d19082622b848f1d0906e60dc81e9179a0c4c59241dd841203440a882df000602740ee93d10aa63e120eec21301ea160c7c28553019207746af82259ab6115c6ac4213868a0c4c278420981a2054416f80031a660404104855327a2084c10ac21500ea124421d8e7f21b63a1210ace83094e11e474b90db1d15084e96488ed0d46435c1098e9709263a2a109c49108763a32104ce9100ea124421d8e811d1212f474941dd854214442c793d107c20cda0d9c0c101a106966dc8dbd094a36fa0c7ce8f1d3e119474340bdaa4602f20a8d38502a2034404e8099035e04a48a980ca82a3054404c415d801a4f343d587a91ead05468a980d100064d2c0ae83c3035e108c84f8781031e054413991c525fa27220c7c003013a359429680fb28a6452c6f2415d878606bc7108423213e4c040ae818f0f02359429680fb296e37920c7c0d100064d2a0aec0d10846000c9a58151878606bc84f800304e61ebc71140d1813e4e2405140b794d60c3c1be40a3813e087c18583e2813710f404f4003813a000c30c86110c2e006404d804503e602dc0518391057a0c441898a6b05c60df2051c0030c32185c30880190136011404e80b703e6028c233851704ee11ac189893b07de0b8c2ca40a38006186430b86110032026c022809d016e028c189826d070a2c349288e050ae102de0f9865701460c2c1a4826d0a8d028e1c8826d0a99026e00186110032185c30c9153016e028c0f98269060a026a05bc0d10006184400c861903e6454c30b80b701370fec04d8a6a81a3000c3088044816f0c3c0018611003218640f986170bbe027c928836e813709b425f40578bfa09a2001c0570006454c04d83c30bfa109c134869919421d441f282fb27960bda04dc0990005015e00180990c1e00640018615013a0ee40da83c322164cbc34c867701a21bfc9a0949907ce1a34922812f1ef64974a81928108e6017a00cc04d0089000e0ae809b05be183c00c8003013a015c38b8713016e1a34345875d0eb6154c19194f712be1f3c0659499025e0964028c0a500a102de04e94f702a1015e0ae809b0c1e011430a8019000602dc0d6828100ad049e7a884a71e71015e02f85c1052e063c07d80f500ae049c15f90830da5063e02f8d611ab6353c24085af1aba00342a9934108d9057604d860f0c2a006400183bb02ba02de14c829b1a0e170402fc05f016d057604d800300320274a7b871702a21a2c089415181d23e12089c1130e922562065c0cb0aa6032431240cba6ea45747c2409b81360064001827f01960eec04f412b844a119a093ce4d0926394a065c2111aae09ac08080f51e5639244768f2708f2129c79484c31e5d02de6ac8d6108ca356a04dc019054e08b404f408183e602e200cc0030032026c04080b7019635940938d5729ee2c543cf87b5001a35844c49244824f183c022809d076a06b46a794f7156605745a240cb816e020404d860f008a0b7c30a8003013a03d406583b5021a0344a7b81b90aa60ebc0a880e903d2392a068c67726ea3e1434a865d05cd032e040809b0032000c07a810105be032c1358e491e56154c1d940cb81ea03ec16f831508964db41d940b78006026c307804501020c4c03e80b7061202746ab83b5035a353ca7b9535156502de13a825b04ce35846a984c71aa1020604d82df0c1e185400c80030bbe020405b807d1ac902de05b8b31061653dc58f40b78102011405b94f7037102de4848a5a8137027404d860b008a) (ReplayFast.packedGroup 6 0x435c2ea85d30f2a43120a7cd59093635820a2c49d1e7905063418a8082731a9423484f8825707ac3e64127824e3572092caa7023e043660b81211501041e6b081a51abd031606281071e7a110c7a341078936120479b40a3a1b6105486b40178496005c83b80170146070a00bc24b04fe16b40f9801708a6085c8d993c102a6148c2f794490339005e10f82230b5a114c00b824d222604e42914101823e088a07ec49700f6067a07dd00501eb3fbc2328ff881c308bc07081f30ea2141c3b0876500d6011438b875306be04aa070c311089103663c081250296178475a40c59e863ce42328f50817703ac9b68452816f02bc47940b39b0e11e47e040a18922115c6c0409d895a12ac23284a51f9d01b61f091d480d701a42ab404183b6010407580c903a201ac03682230802047c0e988150ff209a405b844880d705fca60404181a2454c06481d10082155c7038c5d09421692020c069008202349ba4041808203440348f1b0b6215041b6404180d603ac0f9835700d2010403fc01b1bf101ae059809f072e1e1418640698aaa1544035806900fe07cc04e80a103b61e1402a40b3813e1e140ed40a180fe388403f91510aaa01ac0e1409d80fe15548a981f300d6154425481da80ff01a42aa81f30aa201fc05c80eb06ae01ac6fc409b86e2085a03fc06900d615442aa81f303da027404d8387014201fc05980c50872106405d40c58aaa15440358069013a026c03f80b30b4a0284439906928a202ee9d7851c81670e2c1b980a10a76031405982cc80ff155403580690aa2027404d80a10a7616b40f9807f070e07b40588ca7102a1fec3fc8875020e10e406780bb018a176a05dc41908261d449d790bf088d02860f9853b074a13640a08467072202ec32c80b1018a051415080cf01ae143421780a105ea1d3c97081f6813715542a8809b01b21364058839081b315542a8809b01660b342aa855100d2026c32181f303da01ac0588389073a0364290824f08324b9206cc5550aa201a404d81f300d6027c32180b107120e740e880ad25de043c7dc82cf0a0249ec7d740bb882201fc26c409b8aaa07cc034806b0aa214ec05d809b018a0e441b5838b07120d2495c87e3060d03160f980c509b2119c1308659028903160f980c50ff2041c067925702fd031640a8879076212e4183835a8137155404d809c817f0b3426c40bb83e607b429d837307de0e941be8ca70cb2203c0a29069019e495c0ec409d8aaa07cc034806b0aa203ac1ab8f1500d215540f983ce80d3155404f85550aa20274034827f043e092c2248269055a21e43fc80b78b6213dc1b64069a86601a2050c42f217d02762aa809f0e3201ac2a88555013a103c17181c3019a028417f821b016e134ca8282968143155403582e30386020c066409d8e32027405080cd010602de10d817c814302741718719019a5244a70875902be339410d80838e92020a04ec06b0aaa0b8c0e1406b80d601a404e87190ec20284399873903050286035809d0e3201a42aa80cd0ec250cc15381f3085208e49d4906d2a060e7a04ec555072e15542a8809d014202dc03580d101d60c3c03c8445086208840668446814302742aa822f1c42015a04ec06900d615442aa809d0f0a171204ec1f3054210a485f90a101a203ac99e801b06ae32cca8192b5079e09aa035c55500d61d4404e915300ad02762aa806b2866027a036d15103ce0d24182823c80d71d442aa806b061609a2035c5550aa201a429d82a70b8a194c3a08141065a13b42f2850d08561d2433f8083284a0bfa034c555013d012ea76949c80830104a8182e70a5101069c08d6b1f0900fe086822e803700a404e801b00960c4c01f822f03e613ac020835708ce01e41c8811f079e1812025c397007f53dc014c0d90415006e00d80290aaa053c025805b0bb2171401f94851aae01b4035806901c23c34771825d07ee0f5c0aa83da80db012c02d85d903e600fca42826b0142355c11780290036154407580c500f209ec1f7838502463aa40cd91b301c900fe0f9804b045e0abc02d85d90052006c002806d007e375c13580fb09ba134426d95010c0a3cbc7938f2d29a63bf201fc5d90b5602fc01f818501d60d744fa86091e0d01b6002840f0176517c135404b829e171411782a100b61764014801b05ae143c72480f501e2355c6eb8c8d09ba136ca1d803724b63ca47978f2d1dc64ad402586eb0b4e3c3423f85c32a3900a602d806d0bb200a40a78e4901f23caa014c06d029e016c01485ab020100a602d806d0bb208bc2e28029290a053c07e40298bb2001c002950300520f14a6a406da9ee016c0d9920524ae084c02d83cd041a01b473b41b380b606ca080c20d02023caa0d9c20d079a04d2036c05b041a0f34036810082ef0cac76d414f81a207cc1e24101aa5a040429d8f85000605da080c101041a355a036c0f900b601b429d94d480db16ac724406580f6357200dc01b079a053c00d806d01d601ec0328d5680db053c032801b00da13fc0f983fe826b3cac0808d5680db04340a780650aa6006c0d983c50e763e140dc806d026906e67948f2b0912355a0d9c55300360ea4abe86f70e360f344c4414f80360832032c01b012d016e0d9801b80b6006c0ee809d2126446a02dc1dd2a5e006e00d809d000603440a882df03ba016c0fc855300ca)) (q (ReplayFast.packedGroup 6 0x35742518d5501b2358c15b80bf20c2038415340419aba358402084810f8607446ad4095803e02bc0f980690e324dd402087c30ed1010614d8297079208e411f915e803f007c05780bb00f601a47c2401f815e07cc13f80131aae0f247c28d55003e0a9c07087592751007e7c280ff01b1004e05781f3017609fc02083c9016e46cc78380130b5a02541114013803e010405780b723664b4492b80af03e601041e4801301724ebc07340b98e32066205bc01f015e07cc02083c9017609fc0269257236602dc2d6822303c2025205bc67d0aba461411a401f815e02ec03d804103e60f2413f804d1aae08c400f40af83e602e204ec041013d026e21d8fd0810303740ab8ee28097068c02540778cf64cea02ccff5202a40442cf8eca80ab40c481f8465209100ce800957a8043193c5d080af1531007e8ee94551d52475c0804017803e53dc04f801f29ee01ac03494f7010207bc00b8d1f04a606fc3308ca1273e14142e7878f0c7e01643a9835f08d2165c65a84e6803f007c05b92c10aa604a4075802126e6079c074806900f600cc2788d3300aa30840aa8e39232a448202ac069016e007c09481e701d2154c075807b26e600cc2788d33012e4b0433b81132226335438b80450c3e394c0ab8d1f0f7638e44248e48806701a405b8553003e04a4075807b0066444c0228157063d00ce00f80b70aa604a4075937303ce01a41d680330252079c68f88a1008a06040ab8686806703ac03d80e905e201746998e4b1c92025c14883c91ca60594232813f06fe3932010c1e7016e03a403480d70216035c034807b0ce602dc00f93730cee154c29d91130066015488680cf103e207418287f9101204140568077183e00845c3407782aa01da010c33500424d6a03bc1612a15015603d8bc102c20e6c09986b68067035c03d867308325144443881d061620245e4839302aa05840cf401f83ce02dc074806900660a0402284d7003e00cc0228671016e01a414081e701d2154c29d8c4d0832015454c8bdd07fa035418581cf11e6221c1c380af00ee01f45d08b570136066a02ac01f189a2f9c29d809c8067007c05b85530a76444c0198c4d00aa2f9c04ec0d50616146c551405598522a645ee83fd01aa0c2c16a829f02c62e82019c0b72226154c29d867301ae00cc20c945120d221cc02a809d061623cc0658a83072a0ccc16640cb815e0b3204ecbc3072a0bb41664055806602dc33b80d70a76514440f87e10ce653243a087cf10361feca2e87f9083229dc18584f711e629ac05680208067007c5ea801f016e154c624910d103e1f8440d889501ae19cc00f80b70aa601a429d84ed0a6613b454883010cb2088423c8502804319dc1f083eb04b20b4c399875902e61f2200fc1e7016e03a42a9801f0132454c9c280c9035e497200fc0b70aa603ac010910b0e921d643ad81e701d201a407e91130aee032c019878100aa2d047ee8097013a007c01180f102c2192202ac55301d6442c3ac875b00d2015400f80c90221007e203821b003d00ce034855301d601ec885875b0e9a518c04b8033075e177410293d121ad00ce2a980330045032e889855301d6442c3a484270cee1a340e6809922a647cc31385a900460ac4065819529521ddc29540fd804201a430f80b70aa603ac022815700d2125c0f380fd13b23baa07ec0b70aa601a4140802122161d6c0f84021816e442c3a4855303ce01a4191937f01d6008407e80448043196c997910b0cee15742bb8607039a1aa401084f902a6001c3bd814681fb01a40ab8513225620744048099070e03f2088c16126a9042e14084cf008902de0858111016e03fc153411181b202de8a980b6821705340f3943c81ff418403540b7829a01a429d809f2226112413485230ab20c1420f80cf08a605b405b85ac819f01ec7d6409b842201a487188ed241a0a6a041c35328964a02024d36d0091010633f9077013645442d680bb0202088c20093af04d244243c280830082045c03d844906da02bc18284a10215026e04d8017009a004c3a893a903aa0f9407f409ba4ae087c067804d002e347c1349077017605ec0228013082e0c2c04d8873108a23a41b680cd0cde1d041ef8339299211242c280be804b01641208024810312dc30d808103e60c82040c4b7093d0136026808122a6087a040c09f009a0204224821f260617843c081ef049a0db406b826901d20c14738404d813e12dc21a8017008a01340f9836708a5020604f93c103e602043c085e104fe044430e80bb068e178c808411183e6020405cc0b901b3005c04f4081886647cc8a885e10f0203640688f2280ff196c309858d0af6162caa5401380fe07cc009401b812e13fc6ab4013a2a201fc00d801304fe37e2009d151002501fe03f8553022101fe03f80810156197c09b4081810201fe03f81f3081a01fe024915101d60d5c03f4081a2a20202080c1010b59074e248848f08ae355478f8d0b1e2d00ce162826f00664d34a3241d1a5d61d8a0e1c0d5023506fe00c8620837305f479c41b387c24c920d2d02d1f1640f474c84ef1f51066e69b8e6508f2399a0c2c22500ea124479b4035806a11820c1ce6b1cca115c73340b381663f3a013c027071a38220becd5d08f23d0a0afcd5909123cda09cc6b30b261a8c09c800f21ad054e2ae86750566352c3518139001e) (ReplayFast.packedGroup 6 0x5de323857d213505760f48eaa829b158430f4131800e1c8208cc1190262126c2219040826340842409032817b02f476c4119a08a12c481c40d39fc6361c2498fce818f041c7ab80751e7902f676984651d9d02c627a82cf174d023604480d904c5022687d846d1fba11bc35183ed040d021e0f081d880b30f0c0a14037806e402c22b8ff2806f11dc2328058806b034405b80ff006e00d40468087016e11c4237845b037d018e7258e51094a394a01bc037006a02340319309016e02240d481c6811302dc044808d0179022604680b701a215740cd81a306c5018e01b8035011a02dc2734037800200d414782910eba1d6c4158f371e963c6477f8f291e921c746fb4035816e00dc01a8078803b007406384fc809709140bb4037816e0344031806712e618e404740358262012c0d780b7031205340448039023206ec01a80371d863b04763882b094a3b2201bc5a3006e1c2c0e785d101623fc43d38ff68163167c7964037816217447f680371ff502c6797882b02fd00d605b81af029a00e40dd80350ba220ac0ae4035835e00e408c803b0262012c05b8f37006a3e1c75e80378ade005c586403580723ab405b8131009600dc01c911301a63e8479b86d101ba3c3c7a28ddb04aa15bc2c48a57105a02c4441803481a706bc04480b701a5053604984c509ba05347a381890b4602dc0d7813103461eec0e7cfed1ff63ff42cf8ec2829b024c05b81ce8097034405b80af01b2157429885390336012c049413181a202dc09880d90a6249da098c13103da06bc7944131875607b47a387bf075602dc0f6803d207604c476a81a312e60534268907503dd04c606880b703da0eac81d803d035e04748c4813108ea07be3da903e83db00f4033942883c73a5c4158e8a83c3078c20181e083c7078c23d8399203d078e0f1902683d7001c007809280b33fc42478fec80ab01643de805483cf2b845868af315d250bc52241e388ae40da0f0c1d9091e129480d41dd8db6217a0edc55d033502f62439309017907660ec9025203a120481541d983b240d4232904283b3110c24d903a837f01dc2ae81a3037d00069a88000806700cc00041d5a6fe0002055c0ab00010126024800083a30a54000407f80fe00020e7c4cd000107362748000825304a400040ed81da00020e3c4af0001044e0898000837f12cc000419f896a00020cdd259000106660e3800083274d14000416982d20002027c04f000106161b0800082ff0cec000417b883600020bac3190001036e06d800082db0acc00041658afe00020b1c631000105569b3800082a7188c000414d889a00020a3c165000103060608000827f0bc4000402f805e000209bc95f000104d6140800082672574000413184ae0002039c073000104661758000822f4cbc000402380460002088d31d0001042eabd8000820b562400041019a26000207fccd3000103f667b800081f3335400040f7a3b20002078d4150001038e8f2800081c34db400040dda2ae000206cd18d0001035e0fe800081ab442c00040d18cea0002067c68b0001032e3038000817f185400040b98c26000205bc60f000102ce3068000815f196c00040a18c32000204fc6770001027633c8000812b154c00040918d2a0002047c6930001022e3478000810b1a3400040838cbe0002040c65d000101e634b800080db1bec864835305f101ae450800080c353dc000405781c60002026c4e5040901069768000803702cc00d80a11f7900c62028350803f06146af8f4508f23cea00dc0b3014201d46c14013884e189a000c09d0002454c04c801b00260edc04f401380021a6404c801300ae07bc90f4013802602ec08081f3044616b431b860100f20f7200dc0010132004c8a9804d03e603441e181db04fa18ac77d82a5041e005c72382fd26e9004e9b98001815e07cc009801f003600041e48285006210a43a8906c8063007c018806100ce006c042800105220364009817f1ca6391c72682a7090241840358e4e8063006c00f8001050a02bc0f983c901b2004c026804104f6452c018817f054e391a018c66300da33140189056808302bc00f804d00260364020809100d2006c00082850cc6078c9c083e107ca531c0744041800e001401b82ee8003000400d801f00820214045806904fe0204724817529a9020613f804100d202047954001803e000402680d9015e004c05d827f008a055c77180dd02620f942a18e49045605fa020c27f00823cac00f80af002609fc34f8e49010303e478a4041802e000613f80d90026143400080411e5601ac830844706223c52020c01309420ca2000c01b04a2007c05780bb04fe01342b480690e323cac7978041008a17bc79684c909aa3ca479386eb07aa1b1424690a50001010613f801b0e3201343048f2f0f723cb200dc01f009a036433180af002607cc05d827f079e006c020850d210e0f6a020d4a10082020402240418b4615743048539011e521495a806700c639247868f291dc6035406b8155046d007e057801303e602ec13f804d003e0f3c00d8d5700d201e4795813507de0e941ed80f707f210642f9811910e6182483493c70325007e009801f002e093200fc0af03e602ec04a807b003e4dd46ae8041016e420c3ab8d590886020c6ad40b7815e004c05d809500f609fc6ab81f3003e4dd4020828d1aa2))) (q (q (ReplayFast.packedGroup 6 0x324058864f0cd638247178e31008237f2017c02300c200ec144828f04a21254000800f2ace1d6c3ae870b012a0abc16781b3005e4954021805d0305010e0d2805d1d36078c73080418e3a0c5c475403b892a000400780232ace006404a801b00a603a4124805d27a208546a040378002003c0119567012a00d678c81d31e3900c6a0e80c905420d041c782d08047000409a8022804f016404c402389ce003c011809503aa3f72011c02300a6026a011c001008a0134007849500460c5c6d1903b00c203a43d68e8b207e03bc37088ed1c4d008e24a8023001e009c9c28061002e2b5457a830b0135009e00b8ab8804701f41ec8daa80231bf42ad871a801f000c03c400181a202dc07f800f018200040e4808301a60714055813f008643fc0cd4001801e02dc06080d100d63f74881801100c20ebc01880270002005c01191088063003c060806b027602dc87d8fdd08de01840029113047645648718296804f11bc002953921f63f7458a80310745004605b85f4801f003c01395230022030405b80c7090e139a013c011016e030401380c68063472c3b04027802202dc060803508ee168c0c480ed034606a401b87b100a90046000800f018202dc008882b01da05fc0b581a326de005c1928b0c802302dc060801f016e030400081290eb61d7404a800f2192130c86e92bf00da4f440e381d1037a4214a8a83bf07820b3c58a8026801f02dc0ed813d015e15742cb80c101a2003c65a8376801f02dc060800f03b601dc788804c801f02dc0ed813d015e15742cb81030182034424390d700ea07940078071012a459c14185ca801301a403c40038022028405f80b7000603c40f084852ace076401886ad001e02f40678085012a4c12001c003014202fc00480e103bd000e01d80031e2d00ee0508011016e017c020875b019a00ea020c15f037100ee03080e9013e057c02f817d010a1d6c09b93dd12b21be4a4c9341025e014492e4011816e006405080bf036a06c404c8047019e02540e78011002e089c09b87cf12b22c341f483e11ad230bc08d81e703d23cfa008c0470eb20254050875b014a02dc2dd80bf039e021406781b50362006400b8061044e1d2401182cf04b20a2c01d804100220bfc29e80e910be036a008c1eb012613e40088278804702542278022814b02dc02385bb017e02540e78085019e06d40d5801901420b9401780c929a2505c0528c970516192c2b3876d0ee643ac062875b002e018406dc11b00ba063a062c047019e021404a80b7003203241459417014a192ca6880bf26ee1f22023c047036a02dc05080bf01c2073c0b180c503de1e943d8800d26de3d342218f3e808f02dc0da8045036206ac05080bf01c2089c0e7811101ba058c03080db1e86266c18b80e91e02011c7a98e4f03862ee206ec34f194a04341bd80db01ba4d0414792448223548c0b88f2b018a1e949b7800c821b019c910815b0ecd037677987b10f4a411a06dc0fb0f620462018c0a1016e0784ab3803081a7036c00c4031824e00c40a740bd99c6336c23284a719be16ec645404b824202f2023c04b1f01010e021804701b9032e08683270246049203fc31700f6356a03ac07f0196348403a8d16819710ec2538d1480ff326c64c84a5192501be037809f085a01fc2e391f103f61f4203fc06f222601fc90380210b82187c0d681a7019609949ba40cb869e3c1413985251e9a124c6b2406f80fe008403780b702aa02042378303232901be065815300dd032e03f8021010211bc23681870d4e1a8c488406f804201fc03780cb0d4e1b7489d851f08de027c12f818681970384236406f80fe0084069804325b6099428584730d4e44ec0658175004211cc90385c103960fc41f3940703020d2c03781ad158609cc67340cb804211cc2e080b70b7e0fc41f388f7280e0d4403783cb06aa05a467340bd837e02f203fd1050d420052010c09f017e02e404b80af00fe01ec01080e3273e005c3ad80cd22122acc6aa4021817e02e404b80210196058c02f407f817e02ea018c127083a0512010c0b9019602fc02b8095017e032c01080bb0b1a02e404b803100fe108421283cb0302063203fc0310172438c2c68021022202fc05d858b012e4d0c064807b07e6460415840318172438c06580210b1a162c20280312a6e54ac0f940218b1a162c05f80b9012e032c02281c101d6438c03f83cf079a347c0cb80c900f6098c6ad8d25062e00820e0c09503d901fe06580450b1a162c05f80b9012e03ac871807f031a0f4c79986a100f635b46a68d93065e07020f9c3f103e3027c09541ed819602fc05c805681f707b407d415f82be110c24e8d5a83db07b4221849b1ff907be79384431e5107b67f984811fd906be0ab811a82eb027c28a4009812a02dc05f82bf001105b604280cf0c9606bc47d86a708d904e613180d1027205d4003800521ae413c351846d0b0205b209cc1392205078605b80bf01e2121435183a083b3121424180112a4d073e26a8fdc837f06fc240849b1d9906fe76b84431da104c609893ea83770eb41cd8c2081a702bc04092da8137026c06941af815e033c79041079c9a1194729409b820e124404d41079b06123c6c4400988da11bc35386a50012159c083419b81a202bc8744107819e0214003800509f2501432540c7820e031c253843b1e75) (ReplayFast.packedGroup 6 0x3d2002c011001e003400380010026035408b84270c3e161c68c91130be2189ca318717002e1e040028118802f001c007800d00020044009861f01aa161c2f881171a324dcca3187170296303c50a804b14f90046007800d0bbe001c00080af01b2008405c80f70176027c9cf9463008a00445718bb902ae01ec925881d013220242de4011801e045c3c48007015e03dc00080d901764dcc00680b9026a011401085df074e005c008819d148e38145424017813e001c08983b70e2e17c407d401182b230b2007c0e1000e003c0038011015e038a008c00101d60034001861f00f6444c0dd8aa3189a00342ef83fd08aa31c2006c00700f10026003808b01fe02bc00480892462021a003c06900020254075807b000e0124006809500d2005c00880192462098c0634011801a001c0e5809500d2006400f817923e2004486b80d70d5a007200fc007013a072c04a80690002325c94587db0592029ca4881990bae04540c54011803201a400381cb012a00340bc91f121ae1ab4008801d88ba066c05140118032001c0bc93c100d6001c92a83e900d2435c0e580950272432400b800d00220004a9180c7012e0dfc1218191079100660038017001a02540348019003a0864237401d815e064a00cc06909cd005e003875b019900360039257001a1d640668006801b00440428007013a01a40e580170c96007c00e8001003200343b080232516030c06f82f30b7e05dc10e402380d2004400b801d0ec24bac0008085000e02740e5864b012a029ca4880230af6017a011c46f00bd007e000806900320034003809d012a03ac04b8022803b00040348085000e02740e5864b0032003404a80eb0eb61d7400f801d0047008430f913b27824a2c1e694910292063200ec001003202743898717003a15e439382ab09bd00662b18018803b02740e580010039007e04e81cb0002025c05387130e2e0076945801d0b7e00662af861e802f005c0548451000d005e92b80068023001c212844107ca0274a3080950202042c04c800100d200443ad92bf21f24e2c07380a7292202a4923801f000e1094085809d039601a400080850b7e187c4ea943300410046003842508820f948f980950f9604040858099039601a40008011010a1a8400b805f012e029ca198285005a0aa42df4017800e040408581cb012a01a40b6813108c61d82008c0c9013a072c075808f030a18e40578165002e00440ca83650402361a00bc0a7033e0ae427340119a6234bc24784a51a5a04e4695400d8aca0532003c061001a005c003830b15b9001e003801715f1001e9b98006801b001c9b9801715f2017404a801700d20004075807b0a7604243fc8879000e1fdc4048161075a068408e812d06e2051c573400780ba03a4000809501d601a4006807b196234cc09c837f2462019c415800700c6413c082400d804602b400c8001012a01a40088097007a11c417f800c804703a4000809501d601a403d8daf099634ca00cc0e900d2004400c81071c9500660008069012e094404a84cb01d21d6c3ae8289051e0a4416780190046370c6e08db31b6236dc15b84372aee36ea011c095001900661678095001a36d2008c06900020254075807b0a31003600b844e801307940468206800b1ddc6384003800200240098069000604cc00683c9079e1c642828005013e044c36e84e10bbe018407c873701d60dd43c486db02f6011403980e900ba004455f93b30169004671d81af1ce10036006871900060024009809f00e6018400c800300c2003438c80e90012004c002809f00e6000408980f9021e1e3c01286db01d6004401183ad08b21eec74f4023875a13c2008c0e9002100360178003800a0124004801300061ce40db4003813e4bbc8d98001019a1d24089817300050026002809f00e601a400480b3001a0334977843304521d5c0ee802302261b7436f8015004e0d3c1ba91b0804f10cc0248001007244648d84023804e001400692ef019a1d2400480b32682008a013c09f001a002405984330396102c09582a308a10036070800901660184074802f0e3200143948069004e00ac3b39381081603a416181f10f8e003402e8166804f01840748069001e009a017c069001e01840748013000a027c034800101c200bc39c8113041a0f3402e8e48805f03a4013c0c92701008e070873e8027001408b9373084e03540308069026603849a1916101924d04019816e800b008c04f87150226004c06692ef0e9205cc0024013813e008c38a81130e3200040098387041a02eca3f82d88027027c01187150226000401781810e32009c00983cd1dc5004e04f80230e2a044c0008719002500be0348132804f01a409980450046027c38a8113000215d405d402380d21da200dc3ad03ad006600080e90f02080c008c05d1cf61eb473e400f8106038a002c0010d39000e9688450800303040018001008a003c01180950022491c00390fb01fa001407292c91a1612549aa40118002003c0119567012a00d4013801b005e003c011875d0002006404a803f00620b940a180110ab60b3c12c871b053a266a018c02720ee00bc24a800f00461d6c3ae80010032025401d80310401009e017805b006d006e00080232ace4e240138151003500be12884950002003c01195670eb61d7400c809500c200ec1478289005e)) (q (ReplayFast.packedGroup 4 0xc251400b813e001c0048091015e001404c83bd0102020c2d4814101e6454c06440098016001c00680b300c20384181800900ba03a42518e4e800b001400380010006038404b80eb09420192005c001000e002a007d373000e000400780790006187a007c00700f2000450c80cb0296305c02780b3181a077c0ae400b8006015a004c00900c2000c00080eb000e01ec00780110092033421980050eae1d2425080131b0a368401483170e2e002c0224013812e4abc9de84cb0cce0a3c0fa8ba68023000c00080eb00f60024030809f000e01e4008800500ba128469f918f012e39dc38b8e69086e044c1cd8c1e80230184074400f8012018400780e90012003c001800101d601ec0308007000a017441584a11a7d003e37d809f000610cc95f835303fd00260018001000e0024007801109760332008c0070002000c075807b0012003c0308079000a03a402e8d19094204dc9098d3e801f003c8d9800301d601ec0308079259a0014074805d09423a2469f8317039a0112007c01500c2000c00280a70942325c02e8e931d02119474440098006002403c805701b2444c8ca846f22420c72004c00325de012424580090b92036404480868013000c00284a10916027c0758009008a01fc0379121062e00b4265803d206e05ec1ba8e250036) (q (ReplayFast.packedGroup 1 0x1e42ef864d070e000c007811f0cd20b1a001c09f0002001c0048091010203ac0028099015e16a431e8083077a054c0b281411d6a14fc00580071fbe) (ReplayFast.packedGroup 0 0x4f8001000e0024048808101d6001404c80af0c7a020c1de815302ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29662 : (runProg 6 (evenMask 217) (s29662,get4 s29662 0) p29662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h62 h64 h72 h80 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7701,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5610,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2261 60),(R Z6971 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z175,Z3633,Z175,Z175⟩,⟨Z1018,(R (R Z5125 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1791,Z5883,Z1791,Z1791⟩,⟨Z2435,Z7129,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z372 8),Z4062,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1202,Z5280,Z1202,Z1202⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z561,(R (R Z4415 u62 62) u126 126),Z561,Z561⟩,⟨Z1410,Z5437,Z1410,Z1410⟩,⟨Z2170,(R Z6819 u88 88),Z2170,Z2170⟩,⟨(R (R Z2995 u124 124) u126 126),Z7513,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7738,(R u65 Z34 65)⟩,⟨Z927,Z5005,Z927,Z927⟩,⟨(R u93 Z1580 93),(R Z5655 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2293 u124 124),Z6996,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z5167 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R u49 Z2505 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,⟨(R u93 Z1292 93),Z5329,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z6630,Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4534,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5473 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2188,Z6848,Z2188,Z2188⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7581,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7784,(R u65 Z67 65)⟩,⟨Z971,(R (R Z5049 u62 62) u126 126),Z971,Z971⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5712,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2319 109),Z7061,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z293,Z3738,Z293,Z293⟩,⟨Z1128,Z5209,Z1128,Z1128⟩,⟨Z1849,Z6139,Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z7238,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z503,Z4211,Z503,Z503⟩,⟨Z1348,Z5357,Z1348,Z1348⟩,⟨(R u8 Z2034 8),Z6741,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2787,(R (R Z7451 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z618,(R Z4627 u103 103),Z618,Z618⟩,⟨Z1453,Z5521,Z1453,Z1453⟩,⟨Z2220,Z6896,Z2220,Z2220⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7645 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,Z5091,Z997,Z997⟩,⟨Z1737,(R (R Z5772 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u109 Z2360 109),Z7100,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,⟨Z1167,Z5238,Z1167,Z1167⟩,⟨Z1865,(R (R Z6318 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2556 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z539,(R (R Z4306 u62 62) u126 126),Z539,Z539⟩,⟨Z1381,(R (R (R Z5395 u62 62) u103 103) u126 126),Z1381,Z1381⟩,⟨(R u109 Z2116 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7477 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4915,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,(R (R Z6940 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3335,(R Z7665 u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7710,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4970,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5618,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2270,(R Z6975 u88 88),Z2270,Z2270⟩⟩,⟨⟨Z182,Z3644,Z182,Z182⟩,⟨Z1025,(R (R Z5136 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨(R Z2457 u16 16),Z7137,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4078,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u8 Z1207 8),(R Z5287 u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1954,(R Z6462 u88 88),Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z565,Z4442,Z565,Z565⟩,⟨Z1414,Z5445,Z1414,Z1414⟩,⟨Z2175,(R Z6823 u88 88),Z2175,Z2175⟩,⟨Z2999,Z7534,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7745,(R u1 Z39 1)⟩,⟨Z933,Z5014,Z933,Z933⟩,⟨(R u93 Z1590 93),(R Z5672 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2300 45),Z7004,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z6081,Z1832,Z1832⟩,⟨(R u113 Z2509 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,⟨Z1315,Z5333,Z1315,Z1315⟩,⟨Z1990,Z6720,Z1990,Z1990⟩,⟨Z2734,(R (R Z7435 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z599,(R (R Z4548 u62 62) u126 126),Z599,Z599⟩,⟨Z1430,(R Z5483 u103 103),Z1430,Z1430⟩,⟨Z2199,Z6857,Z2199,Z2199⟩,⟨(R u60 Z3061 60),Z7613,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3539,Z7820,(R u65 Z71 65)⟩,⟨Z984,Z5067,Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5723 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3759,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1140,(R Z5214 u103 103),Z1140,Z1140⟩,⟨Z1853,Z6178,Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z7242,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z507,(R Z4222 u103 103),Z507,Z507⟩,⟨Z1354,(R Z5365 u103 103),Z1354,Z1354⟩,⟨(R u8 Z2043 8),Z6750,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7456 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4644 u62 62) u103 103) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5530 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2225,(R Z6905 u88 88),Z2225,Z2225⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7649 u88 88),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,Z5097,Z1001,Z1001⟩,⟨Z1755,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1755,Z1755⟩,⟨(R u45 Z2383 45),(R Z7110 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3823,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1186,Z5249,Z1186,Z1186⟩,⟨Z1870,(R (R Z6341 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨Z1385,(R (R Z5406 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2136,Z6793,Z2136,Z2136⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7486 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4929 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),Z5567,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,Z6946,Z2249,Z2249⟩,⟨Z3351,(R Z7670 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z7715,(R u65 Z25 65)⟩,⟨Z905,Z4980,Z905,Z905⟩,⟨(R Z1552 u126 126),(R Z5627 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2277,(R Z6979 u88 88),Z2277,Z2277⟩⟩,⟨⟨(R Z189 u72 72),Z3656,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1035,(R (R Z5146 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1820,(R Z5982 u88 88),Z1820,Z1820⟩,⟨(R Z2483 u80 80),Z7145,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1215 8),(R (R Z5301 u62 62) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1963,Z6534,Z1963,Z1963⟩,⟨(R u120 Z2660 120),(R (R Z7417 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z573,(R (R Z4506 u62 62) u126 126),Z573,Z573⟩,⟨Z1418,Z5457,Z1418,Z1418⟩,⟨Z2179,(R Z6827 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3042 127),Z7555,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7751,(R u1 Z43 1)⟩,⟨Z957,(R (R Z5027 u62 62) u126 126),Z957,Z957⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2309 45),Z7018,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3719,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1096,Z5196,Z1096,Z1096⟩,⟨Z1836,(R (R Z6110 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2513 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z492,(R (R Z4184 u62 62) u126 126),Z492,Z492⟩,⟨Z1328,Z5341,Z1328,Z1328⟩,⟨Z1998,Z6725,Z1998,Z1998⟩,⟨(R u120 Z2763 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z606,(R Z4560 u103 103),Z606,Z606⟩,⟨Z1440,Z5494,Z1440,Z1440⟩,⟨Z2210,Z6887,Z2210,Z2210⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7634 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7830,(R u1 Z91 1)⟩,⟨Z989,Z5074,Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3763,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1145 u88 88),Z5224,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1857,Z6238,Z1857,Z1857⟩,⟨(R u49 Z2532 49),Z7251,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z511,(R (R Z4246 u62 62) u126 126),Z511,Z511⟩,⟨Z1358,Z5375,Z1358,Z1358⟩,⟨(R u120 Z2068 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7462 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z671,(R (R Z4686 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1468 29),Z5535,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,(R (R Z6932 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7654 u88 88),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z5106,Z1005,Z1005⟩,⟨Z1761,(R (R (R Z5821 u62 62) u103 103) u126 126),Z1761,Z1761⟩,⟨(R u45 Z2395 45),(R Z7115 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3861,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1192,Z5258,Z1192,Z1192⟩,⟨(R u45 Z1886 45),(R Z6354 u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2588 49),(R Z7336 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z548,Z4374,Z548,Z548⟩,⟨Z1394,Z5422,Z1394,Z1394⟩,⟨Z2152,Z6800,Z2152,Z2152⟩,⟨(R u113 Z2934 113),Z7495,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,Z4939,Z750,Z750⟩,⟨(R u93 Z1494 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2253,Z6954,Z2253,Z2253⟩,⟨Z3366,Z7690,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,Z7730,(R u65 Z29 65)⟩,⟨Z921,(R (R Z4989 u62 62) u126 126),Z921,Z921⟩,⟨(R u29 Z1556 29),Z5638,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2286,Z6984,Z2286,Z2286⟩⟩,⟨⟨(R Z193 u72 72),Z3680,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1040 u88 88),(R Z5157 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1824,Z6002,Z1824,Z1824⟩,⟨(R (R Z2487 u80 80) u128 128),Z7153,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z5318,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1970,Z6570,Z1970,Z1970⟩,⟨(R u120 Z2673 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z581,(R Z4523 u103 103),Z581,Z581⟩,⟨(R u60 Z1422 60),(R Z5465 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2184,Z6839,Z2184,Z2184⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7571 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,Z7773,(R u65 Z63 65)⟩,⟨Z967,Z5037,Z967,Z967⟩,⟨(R Z1627 u16 16),(R (R Z5700 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2314 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z282,Z3726,Z282,Z282⟩,⟨Z1111,(R Z5200 u103 103),Z1111,Z1111⟩,⟨Z1845,(R Z6123 u88 88),Z1845,Z1845⟩,⟨(R u113 Z2517 113),Z7202,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z499,Z4200,Z499,Z499⟩,⟨Z1341,Z5352,Z1341,Z1341⟩,⟨Z2003,Z6737,Z2003,Z2003⟩,⟨(R u120 Z2773 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4591 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R Z5513 u103 103),Z1445,Z1445⟩,⟨Z2215,Z6891,Z2215,Z2215⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7638 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z993,Z5083,Z993,Z993⟩,⟨Z1729,(R Z5753 u103 103),Z1729,Z1729⟩,⟨(R u45 Z2338 45),(R Z7083 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3794,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1154,Z5229,Z1154,Z1154⟩,⟨Z1861,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z7266,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z522,Z4260,Z522,Z522⟩,⟨Z1368,Z5383,Z1368,Z1368⟩,⟨(R u45 Z2084 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2869 120),(R (R Z7471 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4704 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),Z5545,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,(R (R Z6936 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3319,(R Z7658 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3617,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1009,Z5117,Z1009,Z1009⟩,⟨Z1770,Z5838,Z1770,Z1770⟩,⟨(R u109 Z2412 109),Z7121,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3881,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1197 u88 88),(R (R Z5266 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1920 u103 103),Z6374,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z556,Z4387,Z556,Z556⟩,⟨Z1406,(R (R Z5429 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2159,Z6811,Z2159,Z2159⟩,⟨Z2982,(R Z7505 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z772 u80 80),Z4947,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),Z5603,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2257,Z6961,Z2257,Z2257⟩,⟨Z3395,Z7697,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z7705,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4964 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5612,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2262 60),(R Z6972 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z176,Z3639,Z176,Z176⟩,⟨Z1019,Z5129,Z1019,Z1019⟩,⟨(R Z1812 u103 103),(R Z5907 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u64 Z2447 64),Z7130,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4068,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1203,(R (R Z5283 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1946,Z6418,Z1946,Z1946⟩,⟨(R u113 Z2614 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z562,Z4422,Z562,Z562⟩,⟨Z1411,Z5438,Z1411,Z1411⟩,⟨Z2171,(R Z6820 u88 88),Z2171,Z2171⟩,⟨(R Z2996 u124 124),Z7515,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7739,Z35⟩,⟨Z930,Z5007,Z930,Z930⟩,⟨(R u93 Z1581 93),Z5658,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),Z6998,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5170 u62 62) u103 103) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R (R Z6042 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2506 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,⟨(R u93 Z1293 93),Z5330,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1983,Z6713,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z593,Z4536,Z593,Z593⟩,⟨Z1427,Z5474,Z1427,Z1427⟩,⟨Z2189,Z6849,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7582,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7797,(R u65 Z68 65)⟩,⟨Z979,Z5058,Z979,Z979⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5715 u62 62) u126 126),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2321 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3741,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1131,Z5211,Z1131,Z1131⟩,⟨Z1850,Z6142,Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z7239,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z504,Z4215,Z504,Z504⟩,⟨Z1349,Z5358,Z1349,Z1349⟩,⟨Z2035,Z6742,Z2035,Z2035⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7453 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4631 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1456,Z5523,Z1456,Z1456⟩,⟨Z2222,Z6897,Z2222,Z2222⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7646 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,Z5092,Z998,Z998⟩,⟨Z1749,(R (R Z5777 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u109 Z2362 109),(R Z7107 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3816,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1169,(R Z5239 u103 103),Z1169,Z1169⟩,⟨Z1867,(R (R Z6326 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z541,Z4314,Z541,Z541⟩,⟨Z1382,Z5398,Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7480 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4916,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5560 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2245 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3337,(R Z7667 u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z7712,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4973,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5620,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2272,(R Z6976 u88 88),Z2272,Z2272⟩⟩,⟨⟨Z183,Z3645,Z183,Z183⟩,⟨Z1029,Z5139,Z1029,Z1029⟩,⟨(R Z1817 u103 103),(R (R Z5970 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2466,Z7138,Z2466,Z2466⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4088,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1209 8),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1957,(R Z6466 u88 88),Z1957,Z1957⟩,⟨Z2628,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z567,(R (R Z4462 u62 62) u126 126),Z567,Z567⟩,⟨Z1415,(R (R Z5452 u62 62) u126 126),Z1415,Z1415⟩,⟨Z2176,(R Z6824 u88 88),Z2176,Z2176⟩,⟨(R u60 Z3009 60),Z7547,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z7748,(R u1 Z40 1)⟩,⟨Z934,Z5015,Z934,Z934⟩,⟨(R u93 Z1591 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2304 45),Z7011,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z244,Z3715,Z244,Z244⟩,⟨(R u93 Z1088 93),(R (R Z5185 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,Z6090,Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,⟨Z1321,Z5335,Z1321,Z1321⟩,⟨Z1994,Z6721,Z1994,Z1994⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7436 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z600,Z4555,Z600,Z600⟩,⟨(R u60 Z1431 60),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2204,Z6863,Z2204,Z2204⟩,⟨(R u60 Z3062 60),Z7614,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7821,Z88⟩,⟨Z985,Z5068,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7072 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z298,Z3760,Z298,Z298⟩,⟨(R Z1142 u88 88),Z5216,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,(R Z6186 u88 88),Z1854,Z1854⟩,⟨(R u49 Z2529 49),Z7245,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z508,(R Z4223 u103 103),Z508,Z508⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨(R u8 Z2045 8),Z6751,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2817 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4654,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1463 u124 124),Z5532,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2229,(R (R Z6917 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7650 u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R (R Z5100 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1756,(R (R Z5800 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u45 Z2384 45),(R Z7111 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3825,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1187,(R Z5250 u103 103),Z1187,Z1187⟩,⟨Z1871,(R (R Z6342 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z545,Z4329,Z545,Z545⟩,⟨Z1386,(R (R Z5410 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2144,(R Z6794 u88 88),Z2144,Z2144⟩,⟨(R u113 Z2921 113),(R Z7489 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4930,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2250 60),Z6949,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,(R Z7675 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,Z7716,(R u65 Z26 65)⟩,⟨Z906,Z4981,Z906,Z906⟩,⟨Z1553,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1553,Z1553⟩,⟨Z2279,(R Z6980 u88 88),Z2279,Z2279⟩⟩,⟨⟨(R Z190 u72 72),Z3660,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1036 u88 88),Z5148,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,Z5990,Z1821,Z1821⟩,⟨(R (R Z2484 u80 80) u128 128),Z7146,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4114 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1218 8),(R (R Z5305 u62 62) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1966,Z6538,Z1966,Z1966⟩,⟨(R u120 Z2661 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z574,(R (R Z4507 u62 62) u126 126),Z574,Z574⟩,⟨Z1419,Z5459,Z1419,Z1419⟩,⟨Z2180,Z6830,Z2180,Z2180⟩,⟨(R u127 Z3043 127),(R Z7567 u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z7756,(R u1 Z44 1)⟩,⟨Z959,(R Z5030 u103 103),Z959,Z959⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5688,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2310 45),Z7019,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3721,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1106,Z5197,Z1106,Z1106⟩,⟨Z1837,Z6114,Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z496,Z4192,Z496,Z496⟩,⟨Z1330,Z5342,Z1330,Z1330⟩,⟨Z1999,(R (R Z6733 u16 16) u80 80),Z1999,Z1999⟩,⟨(R u120 Z2764 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z607,(R (R Z4582 u62 62) u126 126),Z607,Z607⟩,⟨Z1441,(R (R Z5497 u62 62) u126 126),Z1441,Z1441⟩,⟨Z2211,Z6888,Z2211,Z2211⟩,⟨(R u60 Z3066 60),(R Z7635 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,Z7840,(R u1 Z92 1)⟩,⟨Z990,Z5077,Z990,Z990⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5736 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z304 8),Z3764,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1146,Z5225,Z1146,Z1146⟩,⟨Z1858,Z6262,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z7257,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z512,(R (R Z4247 u62 62) u126 126),Z512,Z512⟩,⟨Z1359,Z5376,Z1359,Z1359⟩,⟨(R u120 Z2070 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 Z2828 127),(R (R Z7465 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4687 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),Z5537,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,(R (R Z6933 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7655 u88 88),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z5109,Z1006,Z1006⟩,⟨Z1762,(R Z5823 u103 103),Z1762,Z1762⟩,⟨(R u45 Z2397 45),(R Z7116 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3866,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1193,Z5259,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z6358,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z7345,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z550,Z4376,Z550,Z550⟩,⟨Z1395,Z5424,Z1395,Z1395⟩,⟨Z2156,Z6803,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z7498,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z767,Z4940,Z767,Z767⟩,⟨(R u93 Z1496 93),Z5587,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2254 60),Z6956,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3392,Z7691,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z7733,(R u65 Z30 65)⟩,⟨Z922,Z4991,Z922,Z922⟩,⟨(R u29 Z1564 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2289 u124 124),Z6992,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z194,Z3682,Z194,Z194⟩,⟨(R Z1041 u88 88),Z5158,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1825,Z6006,Z1825,Z1825⟩,⟨(R u49 Z2490 49),Z7154,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,⟨(R u93 Z1281 93),Z5322,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z6586,Z1971,Z1971⟩,⟨(R Z2678 u124 124),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z585,(R Z4524 u103 103),Z585,Z585⟩,⟨(R u60 Z1423 60),Z5466,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2185,Z6840,Z2185,Z2185⟩,⟨(R u60 Z3054 60),(R Z7572 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,Z7776,(R u65 Z64 65)⟩,⟨Z968,(R (R Z5040 u62 62) u126 126),Z968,Z968⟩,⟨(R (R Z1653 u80 80) u88 88),Z5708,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2315 109),(R Z7056 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z290,Z3733,Z290,Z290⟩,⟨Z1114,Z5203,Z1114,Z1114⟩,⟨Z1846,Z6130,Z1846,Z1846⟩,⟨(R u113 Z2518 113),(R Z7203 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z500,Z4206,Z500,Z500⟩,⟨Z1344,Z5353,Z1344,Z1344⟩,⟨Z2030,Z6738,Z2030,Z2030⟩,⟨(R u120 Z2776 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4614 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1447,Z5515,Z1447,Z1447⟩,⟨Z2217,Z6892,Z2217,Z2217⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7640 u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z994,(R (R Z5086 u62 62) u126 126),Z994,Z994⟩,⟨Z1733,(R (R Z5759 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u109 Z2356 109),Z7084,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z316,Z3799,Z316,Z316⟩,⟨Z1155,Z5230,Z1155,Z1155⟩,⟨Z1862,(R (R Z6310 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z7269,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z528,Z4262,Z528,Z528⟩,⟨Z1374,Z5385,Z1374,Z1374⟩,⟨(R u45 Z2090 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2872 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z696,Z4906,Z696,Z696⟩,⟨(R u29 Z1476 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2240,(R (R Z6937 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3320,(R Z7660 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3618,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1011,Z5118,Z1011,Z1011⟩,⟨Z1774,(R (R Z5841 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7122,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z365 8),Z4050,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1198 u88 88),(R Z5269 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z557,(R Z4390 u103 103),Z557,Z557⟩,⟨Z1407,Z5431,Z1407,Z1407⟩,⟨Z2164,Z6812,Z2164,Z2164⟩,⟨Z2992,(R Z7506 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4950 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2258 60),Z6962,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3397,Z7698,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7706,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4967,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2264,(R Z6973 u88 88),Z2264,Z2264⟩⟩,⟨⟨Z177,Z3641,Z177,Z177⟩,⟨Z1023,(R Z5130 u103 103),Z1023,Z1023⟩,⟨(R Z1813 u103 103),Z5958,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u64 Z2449 64),Z7131,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4070,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u8 Z1204 8),(R Z5285 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1948,(R Z6454 u88 88),Z1948,Z1948⟩,⟨(R u113 Z2615 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z563,Z4426,Z563,Z563⟩,⟨Z1412,(R (R Z5441 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2173,(R Z6821 u88 88),Z2173,Z2173⟩,⟨(R Z2997 u126 126),Z7516,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7741,(R u1 Z37 1)⟩,⟨Z931,(R (R Z5010 u62 62) u126 126),Z931,Z931⟩,⟨(R u93 Z1582 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2298 45),Z7001,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z5173,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R Z6054 u88 88),Z1830,Z1830⟩,⟨(R u113 Z2507 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,⟨Z1304,Z5331,Z1304,Z1304⟩,⟨Z1984,(R (R Z6716 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z594,(R (R Z4546 u62 62) u126 126),Z594,Z594⟩,⟨(R u60 Z1428 60),Z5476,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2197,Z6850,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7590,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7805,(R u65 Z69 65)⟩,⟨Z980,Z5064,Z980,Z980⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5717 u103 103),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2322 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3756,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1138,Z5212,Z1138,Z1138⟩,⟨Z1851,Z6146,Z1851,Z1851⟩,⟨(R u49 Z2525 49),Z7240,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z505,Z4219,Z505,Z505⟩,⟨Z1350,(R (R Z5361 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u8 Z2037 8),Z6744,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7454 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4642 u62 62) u103 103) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1460,(R Z5524 u103 103),Z1460,Z1460⟩,⟨Z2223,Z6898,Z2223,Z2223⟩,⟨(R u127 Z3254 127),(R Z7647 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R Z5094 u103 103),Z999,Z999⟩,⟨Z1752,(R (R Z5781 u62 62) u126 126),Z1752,Z1752⟩,⟨(R u109 Z2364 109),(R Z7108 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3818,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1170,Z5242,Z1170,Z1170⟩,⟨Z1868,(R (R Z6330 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z542,Z4316,Z542,Z542⟩,⟨Z1383,(R (R Z5401 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7481 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z722,(R (R Z4919 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1486 93),(R Z5561 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,(R (R Z6943 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3339,(R Z7668 u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z7713,(R u65 Z23 65)⟩,⟨Z883,(R (R Z4977 u62 62) u126 126),Z883,Z883⟩,⟨(R u93 Z1532 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2273,(R Z6977 u88 88),Z2273,Z2273⟩⟩,⟨⟨Z187,Z3649,Z187,Z187⟩,⟨Z1030,Z5141,Z1030,Z1030⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨Z2472,Z7139,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z408 1),(R Z4091 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1212,(R (R Z5296 u62 62) u126 126),Z1212,Z1212⟩,⟨Z1961,(R Z6470 u88 88),Z1961,Z1961⟩,⟨(R u60 Z2648 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z568,(R (R Z4463 u62 62) u126 126),Z568,Z568⟩,⟨Z1416,Z5455,Z1416,Z1416⟩,⟨Z2177,(R Z6825 u88 88),Z2177,Z2177⟩,⟨(R u127 Z3037 127),Z7548,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7749,(R u1 Z41 1)⟩,⟨Z936,(R (R Z5019 u62 62) u126 126),Z936,Z936⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5681 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2305 45),Z7016,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1091,Z5193,Z1091,Z1091⟩,⟨Z1834,Z6102,Z1834,Z1834⟩,⟨(R u113 Z2511 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z489,(R (R Z4182 u62 62) u126 126),Z489,Z489⟩,⟨Z1322,(R (R Z5338 u62 62) u126 126),Z1322,Z1322⟩,⟨Z1995,Z6722,Z1995,Z1995⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7437 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z601,(R Z4558 u103 103),Z601,Z601⟩,⟨(R u60 Z1432 60),Z5488,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2207,Z6871,Z2207,Z2207⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7615,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z7823,(R u1 Z89 1)⟩,⟨Z986,(R (R Z5071 u62 62) u126 126),Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,(R (R Z7073 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z299 u72 72),Z3761,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1143 u88 88),Z5217,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1855,Z6194,Z1855,Z1855⟩,⟨(R u49 Z2530 49),Z7248,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z509,(R Z4224 u103 103),Z509,Z509⟩,⟨Z1356,Z5368,Z1356,Z1356⟩,⟨(R u8 Z2048 8),Z6753,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7458 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4666 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1464 u124 124),Z5533,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2231,(R Z6920 u88 88),Z2231,Z2231⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7652 u88 88),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,Z5102,Z1003,Z1003⟩,⟨Z1759,(R (R Z5805 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u45 Z2386 45),(R Z7112 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3830,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1190,Z5253,Z1190,Z1190⟩,⟨(R u45 Z1873 45),(R (R Z6343 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z546,(R (R Z4362 u62 62) u126 126),Z546,Z546⟩,⟨Z1388,Z5418,Z1388,Z1388⟩,⟨Z2150,Z6795,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z7490,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4931,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),Z5572,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2251,Z6950,Z2251,Z2251⟩,⟨Z3357,Z7688,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,Z7720,(R u65 Z27 65)⟩,⟨Z907,(R Z4983 u103 103),Z907,Z907⟩,⟨(R u29 Z1554 29),Z5633,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2281,Z6982,Z2281,Z2281⟩⟩,⟨⟨Z191,Z3672,Z191,Z191⟩,⟨(R Z1037 u88 88),Z5150,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,⟨(R (R Z2485 u80 80) u128 128),Z7149,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4115 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1223 u56 56),Z5313,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1968,Z6542,Z1968,Z1968⟩,⟨(R u120 Z2666 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z579,Z4515,Z579,Z579⟩,⟨(R u60 Z1420 60),(R (R Z5462 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2182,Z6831,Z2182,Z2182⟩,⟨(R u127 Z3044 127),(R Z7568 u88 88),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7769,(R u1 Z45 1)⟩,⟨Z960,(R (R (R Z5034 u62 62) u103 103) u126 126),Z960,Z960⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨(R u45 Z2312 45),Z7028,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z267,Z3722,Z267,Z267⟩,⟨Z1107,Z5198,Z1107,Z1107⟩,⟨Z1838,Z6118,Z1838,Z1838⟩,⟨(R u113 Z2515 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z497,Z4198,Z497,Z497⟩,⟨Z1335,Z5347,Z1335,Z1335⟩,⟨Z2001,Z6735,Z2001,Z2001⟩,⟨Z2770,(R (R Z7442 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z611,(R (R Z4583 u62 62) u126 126),Z611,Z611⟩,⟨Z1442,(R (R Z5501 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2212,(R Z6889 u88 88),Z2212,Z2212⟩,⟨(R u60 Z3067 60),(R Z7636 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z991,Z5079,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5741 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3765,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1147 u88 88),(R Z5227 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,(R (R Z6294 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z7258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z518,Z4254,Z518,Z518⟩,⟨Z1360,(R (R Z5380 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u120 Z2073 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z2831 127),(R (R Z7466 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4702 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2237,Z2237⟩,⟨Z3317,(R Z7656 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨Z1007,Z5110,Z1007,Z1007⟩,⟨Z1763,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1763,Z1763⟩,⟨(R u109 Z2409 109),Z7119,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3868,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1195 u88 88),(R Z5260 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1906 109),Z6362,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z7370,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,Z4378,Z551,Z551⟩,⟨Z1396,Z5425,Z1396,Z1396⟩,⟨Z2157,(R Z6806 u88 88),Z2157,Z2157⟩,⟨Z2946,(R Z7501 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z768,Z4941,Z768,Z768⟩,⟨(R (R u93 Z1499 93) u125 125),Z5593,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2255,(R Z6959 u88 88),Z2255,Z2255⟩,⟨Z3393,Z7694,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,Z7734,(R u65 Z31 65)⟩,⟨Z925,Z4997,Z925,Z925⟩,⟨(R u29 Z1565 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2291 u124 124),Z6994,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z5160,Z1042,Z1042⟩,⟨Z1826,Z6014,Z1826,Z1826⟩,⟨(R u49 Z2494 49),Z7155,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,⟨(R u93 Z1286 93),(R (R Z5325 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z6606,Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4528,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z5467,Z1424,Z1424⟩,⟨Z2186,Z6841,Z2186,Z2186⟩,⟨(R u60 Z3055 60),(R Z7575 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,Z7777,(R u65 Z65 65)⟩,⟨Z969,Z5042,Z969,Z969⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5709 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2317 109),Z7059,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨Z1116,(R (R Z5206 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1847,Z6134,Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z7206,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z501,Z4208,Z501,Z501⟩,⟨Z1345,Z5354,Z1345,Z1345⟩,⟨Z2031,Z6739,Z2031,Z2031⟩,⟨Z2779,(R (R Z7447 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4615 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1450,Z5516,Z1450,Z1450⟩,⟨Z2218,Z6894,Z2218,Z2218⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7643 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z995,Z5088,Z995,Z995⟩,⟨Z1735,(R Z5763 u103 103),Z1735,Z1735⟩,⟨(R u109 Z2357 109),(R Z7095 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z320,Z3800,Z320,Z320⟩,⟨Z1158,(R (R Z5233 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1863,(R (R Z6311 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z531,Z4274,Z531,Z531⟩,⟨Z1377,(R (R Z5388 u62 62) u126 126),Z1377,Z1377⟩,⟨(R u109 Z2110 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2878 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4911,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5551 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R (R Z6938 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3328,(R Z7662 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3620,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1015,(R Z5119 u103 103),Z1015,Z1015⟩,⟨Z1788,(R (R Z5845 u62 62) u126 126),Z1788,Z1788⟩,⟨(R u109 Z2421 109),Z7125,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z366 8),Z4051,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1199 u88 88),(R (R Z5275 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1936,Z6390,Z1936,Z1936⟩,⟨(R u113 Z2605 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z559,(R Z4392 u103 103),Z559,Z559⟩,⟨Z1408,Z5433,Z1408,Z1408⟩,⟨Z2165,Z6815,Z2165,Z2165⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7509 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4957,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1503 29),Z5608,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2259 60),Z6964,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3399,Z7699,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3433,Z7709,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4969,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5617 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2269,(R Z6974 u88 88),Z2269,Z2269⟩⟩,⟨⟨Z181,Z3642,Z181,Z181⟩,⟨Z1024,Z5133,Z1024,Z1024⟩,⟨(R Z1814 u103 103),Z5962,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u64 Z2452 64),Z7134,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4074,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1206,(R Z5286 u103 103),Z1206,Z1206⟩,⟨Z1951,(R Z6458 u88 88),Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z564,(R Z4439 u103 103),Z564,Z564⟩,⟨Z1413,Z5443,Z1413,Z1413⟩,⟨Z2174,(R Z6822 u88 88),Z2174,Z2174⟩,⟨(R (R Z2998 u124 124) u126 126),Z7532,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,Z7742,(R u1 Z38 1)⟩,⟨Z932,(R Z5013 u103 103),Z932,Z932⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5670 u62 62) u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2299 45),Z7002,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z6070,Z1831,Z1831⟩,⟨(R u113 Z2508 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z483,(R Z4159 u103 103),Z483,Z483⟩,⟨Z1307,(R Z5332 u103 103),Z1307,Z1307⟩,⟨Z1989,(R Z6719 u88 88),Z1989,Z1989⟩,⟨(R Z2731 u125 125),(R (R Z7434 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z595,(R (R Z4547 u62 62) u126 126),Z595,Z595⟩,⟨(R u60 Z1429 60),(R (R Z5479 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,⟨(R u60 Z3060 60),Z7605,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,Z7815,(R u65 Z70 65)⟩,⟨Z983,(R Z5065 u103 103),Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3758,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1139,Z5213,Z1139,Z1139⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z7241,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z506,Z4220,Z506,Z506⟩,⟨Z1353,Z5364,Z1353,Z1353⟩,⟨(R u8 Z2039 8),(R (R Z6749 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2810 u56 56),(R (R Z7455 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4643 u62 62) u103 103) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1461 u124 124),Z5527,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2224,(R (R Z6902 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u127 Z3255 127),(R Z7648 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1000,Z5096,Z1000,Z1000⟩,⟨Z1753,(R Z5791 u103 103),Z1753,Z1753⟩,⟨Z2382,(R Z7109 u88 88),Z2382,Z2382⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3821,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1172,(R (R Z5245 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1869,(R (R Z6338 u16 16) u80 80),Z1869,Z1869⟩,⟨Z2574,(R (R Z7298 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z543,Z4318,Z543,Z543⟩,⟨Z1384,Z5403,Z1384,Z1384⟩,⟨Z2133,(R (R Z6791 u16 16) u80 80),Z2133,Z2133⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7484 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z724,Z4927,Z724,Z724⟩,⟨(R u93 Z1487 93),(R (R (R Z5564 u62 62) u103 103) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2248 60),(R (R Z6944 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3341,(R Z7669 u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7714,(R u65 Z24 65)⟩,⟨Z894,Z4979,Z894,Z894⟩,⟨(R u93 Z1534 93),(R Z5625 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2275,(R Z6978 u88 88),Z2275,Z2275⟩⟩,⟨⟨(R Z188 u72 72),Z3651,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1031,Z5143,Z1031,Z1031⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨(R Z2482 u128 128),Z7142,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z429,(R Z4092 u103 103),Z429,Z429⟩,⟨(R u8 Z1213 8),Z5298,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1962,(R Z6478 u88 88),Z1962,Z1962⟩,⟨(R Z2651 u56 56),(R (R Z7414 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z569,Z4470,Z569,Z569⟩,⟨(R u60 Z1417 60),(R Z5456 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2178,(R Z6826 u88 88),Z2178,Z2178⟩,⟨(R u127 Z3038 127),Z7549,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7750,(R u1 Z42 1)⟩,⟨Z941,Z5023,Z941,Z941⟩,⟨(R u93 Z1593 93),(R Z5682 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2306 45),Z7017,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3718,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1095,Z5194,Z1095,Z1095⟩,⟨Z1835,Z6106,Z1835,Z1835⟩,⟨(R u113 Z2512 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z491,(R (R Z4183 u62 62) u126 126),Z491,Z491⟩,⟨Z1327,Z5340,Z1327,Z1327⟩,⟨Z1996,Z6724,Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R (R Z7438 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z605,(R Z4559 u103 103),Z605,Z605⟩,⟨(R u60 Z1433 60),Z5489,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2209,(R (R Z6886 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7633 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,Z7824,(R u1 Z90 1)⟩,⟨Z988,Z5073,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5732,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R Z1144 u88 88),(R (R Z5220 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1856,Z6202,Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z7249,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z510,Z4235,Z510,Z510⟩,⟨Z1357,(R (R Z5371 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2067,(R (R Z6764 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u120 Z2820 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4667 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1465 u124 124),(R Z5534 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2232,Z6922,Z2232,Z2232⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7653 u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,Z5104,Z1004,Z1004⟩,⟨Z1760,(R (R Z5809 u62 62) u126 126),Z1760,Z1760⟩,⟨(R u45 Z2393 45),(R Z7113 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3854,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1191,(R (R Z5256 u62 62) u126 126),Z1191,Z1191⟩,⟨(R u45 Z1885 45),Z6350,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2587 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z547,(R (R Z4363 u62 62) u126 126),Z547,Z547⟩,⟨Z1391,Z5420,Z1391,Z1391⟩,⟨Z2151,Z6799,Z2151,Z2151⟩,⟨(R u113 Z2933 113),Z7494,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4935 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2252 60),Z6952,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3359,Z7689,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,Z7721,(R u65 Z28 65)⟩,⟨Z920,Z4986,Z920,Z920⟩,⟨(R u29 Z1555 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2283,Z6983,Z2283,Z2283⟩⟩,⟨⟨(R Z192 u72 72),Z3675,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1038 u88 88),(R (R Z5155 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,⟨(R (R Z2486 u80 80) u128 128),Z7152,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5316,Z1254,Z1254⟩,⟨Z1969,Z6546,Z1969,Z1969⟩,⟨(R u120 Z2667 120),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z580,Z4518,Z580,Z580⟩,⟨Z1421,Z5464,Z1421,Z1421⟩,⟨Z2183,Z6833,Z2183,Z2183⟩,⟨(R Z3049 u124 124),(R Z7570 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,Z7770,(R u65 Z62 65)⟩,⟨Z962,Z5036,Z962,Z962⟩,⟨(R u64 Z1624 64),(R (R Z5696 u62 62) u126 126),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2313 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z281,Z3724,Z281,Z281⟩,⟨Z1108,Z5199,Z1108,Z1108⟩,⟨Z1840,(R Z6122 u88 88),Z1840,Z1840⟩,⟨(R u113 Z2516 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z498,Z4199,Z498,Z498⟩,⟨Z1336,(R (R Z5350 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2002,(R Z6736 u88 88),Z2002,Z2002⟩,⟨(R u120 Z2772 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4584 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1444,Z5510,Z1444,Z1444⟩,⟨Z2213,Z6890,Z2213,Z2213⟩,⟨(R u60 Z3068 60),(R Z7637 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,Z5081,Z992,Z992⟩,⟨Z1723,(R (R Z5745 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u45 Z2336 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3793,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1148,Z5228,Z1148,Z1148⟩,⟨Z1860,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1860,Z1860⟩,⟨(R u113 Z2551 113),Z7259,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z519,Z4256,Z519,Z519⟩,⟨Z1362,(R Z5382 u103 103),Z1362,Z1362⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6782 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2867 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4703 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5543 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,(R (R Z6935 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3318,(R Z7657 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1008,(R (R Z5113 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1765,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1765,Z1765⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7120,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u8 Z360 8),Z3875,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1196 u88 88),Z5263,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1917 109),Z6366,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),Z7379,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z555,Z4379,Z555,Z555⟩,⟨Z1402,Z5426,Z1402,Z1402⟩,⟨Z2158,Z6807,Z2158,Z2158⟩,⟨(R u60 Z2962 60),(R Z7503 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4942,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,(R (R Z5596 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u60 Z2256 60),Z6960,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3394,Z7695,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3464,Z7735,(R u65 Z32 65)⟩,⟨Z926,(R (R Z5000 u62 62) u126 126),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5654,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2292 u124 124),Z6995,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z218,Z3684,Z218,Z218⟩,⟨(R u29 Z1044 29),(R (R Z5163 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z6018,Z1827,Z1827⟩,⟨(R u49 Z2495 49),Z7160,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,⟨(R u93 Z1287 93),Z5327,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6614,Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4532,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,(R (R Z5471 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2187,Z6842,Z2187,Z2187⟩,⟨(R u60 Z3056 60),Z7579,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7779,(R u65 Z66 65)⟩,⟨Z970,(R (R Z5045 u62 62) u126 126),Z970,Z970⟩,⟨(R (R Z1655 u80 80) u128 128),Z5711,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2318 109),Z7060,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z292,Z3737,Z292,Z292⟩,⟨Z1127,Z5208,Z1127,Z1127⟩,⟨Z1848,Z6138,Z1848,Z1848⟩,⟨(R u113 Z2521 113),(R Z7231 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z502,Z4210,Z502,Z502⟩,⟨Z1347,(R Z5355 u103 103),Z1347,Z1347⟩,⟨Z2032,Z6740,Z2032,Z2032⟩,⟨(R Z2785 u126 126),(R (R Z7450 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4616 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1451,(R (R Z5519 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2219,Z6895,Z2219,Z2219⟩,⟨(R u60 Z3072 60),(R Z7644 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z996,Z5090,Z996,Z996⟩,⟨Z1736,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1736,Z1736⟩,⟨(R u109 Z2359 109),Z7098,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z340,Z3811,Z340,Z340⟩,⟨Z1161,Z5237,Z1161,Z1161⟩,⟨Z1864,(R (R Z6314 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z536,(R Z4284 u103 103),Z536,Z536⟩,⟨Z1380,(R Z5392 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2115 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7476 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4912,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1483 29),Z5554,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,(R (R Z6939 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3333,(R Z7664 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z165,Z3632,Z165,Z165⟩,⟨Z1017,Z5122,Z1017,Z1017⟩,⟨Z1789,(R (R Z5855 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7128,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z369 8),Z4058,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1200,(R Z5277 u103 103),Z1200,Z1200⟩,⟨Z1937,(R Z6402 u88 88),Z1937,Z1937⟩,⟨(R u113 Z2612 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z560,(R (R Z4414 u62 62) u126 126),Z560,Z560⟩,⟨Z1409,Z5434,Z1409,Z1409⟩,⟨Z2166,(R Z6818 u88 88),Z2166,Z2166⟩,⟨(R (R Z2994 u124 124) u126 126),Z7512,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z776,Z4959,Z776,Z776⟩,⟨(R u29 Z1505 29),(R Z5609 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2260,Z6966,Z2260,Z2260⟩,⟨Z3410,Z7700,Z3410,Z3410⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29662 ok29662)
