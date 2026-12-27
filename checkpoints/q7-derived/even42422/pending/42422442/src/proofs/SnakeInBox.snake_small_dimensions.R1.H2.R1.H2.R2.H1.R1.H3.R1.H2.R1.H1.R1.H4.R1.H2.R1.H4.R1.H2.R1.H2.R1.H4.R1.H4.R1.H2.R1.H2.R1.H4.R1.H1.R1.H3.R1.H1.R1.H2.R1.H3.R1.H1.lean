import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054572732) (lf 8560172056890246201400) (lf 57349)) (node (lf 130303739076749) (lf 1135030262339436640) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 9298276001523035996206) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 8559964864919107715080) (lf 16443613413) (lf 16443613413))) (node (node (lf 1122313) (lf 3424565) (lf 135254426697816) (lf 1122313)) (node (lf 99517816152213) (lf 1117002666804314128) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132676) (lf 9372026963314640552008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930564993069) (lf 8707529812508821061644) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161191059) (lf 3178857) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 136351656640566) (lf 66524816023593) (lf 66524816023593)) (node (lf 12544308438262711205908) (lf 1130512368053829652) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1657386792527921232) (lf 1044931880506163220) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88255274414894044026257412) (lf 12885450816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 918839882200645672) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 7231952429390097743908) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1597579) (lf 1148555360443678910) (lf 129754720993336) (lf 1597579)) (node (lf 97318524510375) (lf 16107044880) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 9150485879449511854132) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 891809492369981448) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 12885426216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130855844004038) (lf 2056219) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104396091621) (lf 11812306956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 138551887888456) (lf 516147) (lf 516147)) (node (lf 135804250415303) (lf 1130531059885998102) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 107762072190996) (lf 7986913395) (lf 7986913395))) (node (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 1080981565829988392) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 1130531064315183192) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968232630) (lf 134151425392676) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 118760409858116) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 819749693805658128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679563) (lf 9150485880549023481910) (lf 1679563) (lf 1679563)) (node (lf 66527500509225) (lf 8707745983091911983112) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112161729912970) (lf 3178833) (lf 112161729912970) (lf 112161729912970)) (node (lf 135802505339063) (lf 123156845821996) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716473473078755400) (lf 1130533257969762312) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 6125057700878335901710) (lf 1957999) (lf 1957999))) (node (node (lf 5972877333) (lf 3383707) (lf 5972877333) (lf 5972877333)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (node (lf 66526963769431) (lf 1130533259983028262) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566565) (lf 134150351650836) (lf 8389566565) (lf 8389566565))) (node (node (lf 57728185999369) (lf 107214597963816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1130538762373087342) (lf 942187) (lf 942187)) (node (lf 136905775554777) (lf 114360350015526) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 135253218738246) (lf 2617368583)) (node (lf 16308936883) (lf 900818886352863248) (lf 16308936883) (lf 16308936883)) (node (lf 59928551661581) (lf 8855401031261475225664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 8707908112678497615880) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171591) (lf 3490139) (lf 1171591) (lf 1171591)) (node (lf 31339772813353) (lf 100067638165556) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728595) (lf 1130537656284774412) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 8560262105793049591822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237135) (lf 327715) (lf 1237135) (lf 1237135)) (node (lf 4362592303) (lf 819754091852234792) (lf 4362592303) (lf 4362592303)) (node (lf 136903762043081) (lf 1130512370469748792) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 8707800033984021921814) (lf 2023543) (lf 2023543))) (node (node (lf 11068316684945203691532) (lf 1008913530458210348) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 9372080991117006307372) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 78074452492296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024123) (lf 972886382975057990) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975227999) (lf 7969885253729721565240) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 1144046259834699888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485861384) (lf 7379517383576880857140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 6789140484234552836104) (lf 16443547813) (lf 16443547813))) (node (node (lf 2751602697) (lf 3424567) (lf 135255500439656) (lf 2751602697)) (node (lf 103916265447573) (lf 1117004865827602448) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 792723703766220812) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 945853788350218387) (lf 3342697) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 136901614297269) (lf 112163071557696) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 1130533258775068692) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 7305739396888977145876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 125906229436549) (lf 13422362691) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 918844280247222312) (lf 175926223028280) (lf 175926223028280)) (node (lf 137453719142602) (lf 972886377069330459) (lf 137453719142602) (lf 137453719142602)) (node (lf 136905775440087) (lf 9002839860469435924516) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7674737355146901635140) (lf 1089541)) (node (lf 97318524477583) (lf 94560953106448) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 8855355988668131672116) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 11812274184) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 15033172008) (lf 65424767508503) (lf 65424767508503)) (node (lf 130855441318030) (lf 1130485978969063432) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104396091565) (lf 7969876222341210996748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838921751) (lf 3449251) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 131955086458956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164759) (lf 138000521789476) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880275) (lf 108861583835156) (lf 16577880275) (lf 16577880275))) (node (node (lf 1035923583015338118) (lf 16107724912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 1080987063388209192) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1130538760896692312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2039929) (lf 972874287676063782) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 129755526299716) (lf 11074117765)) (node (lf 132504104607917) (lf 1116987273641295888) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663115) (lf 8855355989767643299894) (lf 1663115) (lf 1663115)) (node (lf 108807751456828358694338600) (lf 7674737322161552801800) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25839664226315) (lf 3391829) (lf 25839664226315) (lf 25839664226315)) (node (lf 100617327796375) (lf 139649520484396) (lf 100617327796375) (lf 100617327796375)) (node (lf 101553901350691461164236816) (lf 9127026696) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826438324271) (lf 792724803412082702) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825377289) (lf 3539327) (lf 3825377289) (lf 3825377289)) (node (lf 4094074925) (lf 138555109113976) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 138001864065092) (lf 8120901719) (lf 8120901719)) (node (lf 136905641320629) (lf 972874286602321942) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1400875) (lf 109964249595944) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 8855301941074556616748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 16846340214) (lf 1990885) (lf 1990885)) (node (lf 136905775325369) (lf 134151559610406) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 8707908152260916215888) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 1144013269854748688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323595) (lf 7896125307828606435400) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 3408225) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543159) (lf 117659824472116) (lf 4362543159) (lf 4362543159)) (node (lf 5839151123) (lf 1130522263255973902) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 7674521155976508391444) (lf 17114718439) (lf 17114718439))) (node (node (lf 1843393) (lf 11543273516) (lf 1843393) (lf 1843393)) (node (lf 8523341871) (lf 1116991671687872552) (lf 8523341871) (lf 8523341871)) (node (lf 136354006221000) (lf 1130534360702631992) (lf 136354006221000) (lf 136354006221000)) (node (lf 69827109511271) (lf 127553416003606) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 97318390292621) (lf 963880277192015907) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 9150404811357684154414) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 7305577260705321746440) (lf 7047258181) (lf 7047258181)) (node (lf 2056435) (lf 1044949474571255888) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 14093884496544902398014) (lf 8560226100085774745656) (lf 1335429)) (node (lf 1433647) (lf 11677319184) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9150404814656219037748) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167))) (node (node (lf 9195012228) (lf 3350935) (lf 135256305746036) (lf 9195012228)) (node (lf 103915996881045) (lf 1135039055815114768) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027415695) (lf 9372081008709192351820) (lf 14027415695) (lf 14027415695)) (node (lf 110016824881924623630630988) (lf 8707610877302113878028) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3556941843) (lf 3211631) (lf 3556941843) (lf 3556941843)) (node (lf 1116998273120780468) (lf 136352327729216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426780905495) (lf 9932333076) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856689) (lf 8707691946493453205524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1026919682161262724) (lf 13690830915) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557171377) (lf 1117002666804314152) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389402717) (lf 13288128539) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421687) (lf 9002902910864219226148) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7969930296323065118788) (lf 4630585349)) (node (lf 131403384971431) (lf 109955994943504) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 9150593965840568942644) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 7969822176946659196936) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626565) (lf 3260743) (lf 42332338626565) (lf 42332338626565)) (node (lf 93696104730989123407855654) (lf 17046683688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535388905489) (lf 1130504670667014152) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 114358605185036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 123159664394326) (lf 2056381) (lf 2056381)) (node (lf 1108004270019068054) (lf 16845668388) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007157) (lf 9002947938064399990804) (lf 2007157) (lf 2007157))) (node (node (lf 22542605918217) (lf 16912769148) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 1135039055815114792) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 1130534363923857512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440295481) (lf 7674674288259443916838) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 8560226107782356140102) (lf 13221798021)) (node (lf 131954281685166) (lf 864786790262095888) (lf 131954281685166) (lf 131954281685166)) (node (lf 44535388921869) (lf 9298167919530025418806) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 108860778528776) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448974183116652550) (lf 3359063) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010591510958326464662) (lf 109962840309806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206729) (lf 1130494775330652172) (lf 15101206729) (lf 15101206729)) (node (lf 13503584176538450182190) (lf 972874286065451022) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1261038683465875464) (lf 1597456) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559213) (lf 918828887084204072) (lf 12953559213) (lf 12953559213)) (node (lf 729161) (lf 138004279984232) (lf 729161) (lf 729161)) (node (lf 136905641205941) (lf 8560117995003019984918) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745468587) (lf 123156241842216) (lf 11745468587) (lf 11745468587)) (node (lf 13490512007) (lf 8265060173910305767468) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 6789032397843495747592) (lf 1990887) (lf 1990887)) (node (lf 136904835801273) (lf 1044936280431722552) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 130855843250256) (lf 13355786375)) (node (lf 64325255864341) (lf 1080963973643681808) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323589) (lf 8855401035659521736776) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 792711609138135052) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250851340) (lf 3514795) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8120639543) (lf 138550545711156) (lf 8120639543) (lf 8120639543)) (node (lf 1089988771729391762) (lf 1130538755930636302) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372026984762366017710) (lf 90169885884436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1351843) (lf 13087653934) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 918834384642424872) (lf 17114341567) (lf 17114341567)) (node (lf 761939) (lf 891820483057057819) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 135249997512726) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 130303739125901) (lf 1080973874818842696) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852101) (lf 8855337970971087274030) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050675347516) (lf 15570698344) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335431) (lf 140204511772910) (lf 9076770962947600744504) (lf 1335431)) (node (lf 11142328850567594852390) (lf 13422362640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906183) (lf 9298023803242437673012) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 9002758780282980319240) (lf 7449927751) (lf 7449927751))) (node (node (lf 13422895238) (lf 3473729) (lf 13422895238) (lf 13422895238)) (node (lf 9002857885867424759972) (lf 11543085096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040681671) (lf 9372026971011221946454) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 891809492638416908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12080816274) (lf 3408241) (lf 12080816274) (lf 12080816274)) (node (lf 516157) (lf 117661166649416) (lf 516157) (lf 516157)) (node (lf 103367511405016791359471638) (lf 138000521674774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587504) (lf 7305793440084505690132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 56628540153895) (lf 14362001475) (lf 56628540153895) (lf 56628540153895)) (node (lf 565315) (lf 1080976068271767592) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 8781623046772594769956) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 9076734940747651481668) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 136347495235600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262138234951729288) (lf 9150449851752004452406) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3424585) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192777) (lf 1130517864806744072) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 129751768203276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145159) (lf 3473789) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 139652339056726) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 1130511269750145062) (lf 6510288983) (lf 6510288983)) (node (lf 68727329415221) (lf 8707908119275567382548) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 57727112241161) (lf 17046683715) (lf 57727112241161) (lf 57727112241161)) (node (lf 918844288368394372) (lf 7895990184446622285868) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305041) (lf 1130534364192292972) (lf 15101305041) (lf 15101305041)) (node (lf 13872496543863466033208) (lf 7674728331454972461094) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 118760544075846) (lf 1543577607)) (node (lf 3557187603) (lf 1116988373152940048) (lf 3557187603) (lf 3557187603)) (node (lf 51132727140421) (lf 8855337980866691924032) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835899593) (lf 9076734907762302648328) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745222795) (lf 3539287) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 131953073193006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 1130517865075179532) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 101164599672846) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1261056277933637640) (lf 112155286855696) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16980091053) (lf 900815587817930792) (lf 16980091053) (lf 16980091053)) (node (lf 8120967257) (lf 138005219508342) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863540) (lf 107762206408726) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15772016811) (lf 136347495456808) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 9150548925446248644652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 6124958618387998687240) (lf 1925315) (lf 1925315)) (node (lf 9187586568371679461560) (lf 936856486444400708) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 127557845188696) (lf 11208417415)) (node (lf 93091568025198314593222676) (lf 1116998268757737488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306155323533) (lf 8855446071655795523656) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 6789068428839538032652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 3228003) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 112162400469046) (lf 3825639465) (lf 3825639465)) (node (lf 7852466197) (lf 1130494775867523092) (lf 7852466197) (lf 7852466197)) (node (lf 62129856913489) (lf 828759098391986196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1351717) (lf 12215148598) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 1116992771199516712) (lf 1564847) (lf 1564847)) (node (lf 778267) (lf 1130531062973005892) (lf 778267) (lf 778267)) (node (lf 69826975031351) (lf 91270471270436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103915728511117) (lf 1144026468625399884) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 9150548926545760272430) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 7231799291609604079624) (lf 15906709733) (lf 15906709733)) (node (lf 139104664527069) (lf 16510222454) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 286725) (lf 1139548160517701820) (lf 8781532985775163473976) (lf 286725)) (node (lf 130304812884109) (lf 1135030264486920288) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333745161) (lf 9372062977818008420398) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 82472499068936) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140924423) (lf 3506485) (lf 129757942218856) (lf 1140924423)) (node (lf 134702322573477) (lf 1135017065582231568) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117504253868195217548) (lf 9372062992111659581512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930661) (lf 9002677717688710758412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013723795) (lf 3211625) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 138550679928886) (lf 8120705081) (lf 8120705081)) (node (lf 12544308436063285182484) (lf 972858889278283796) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 132507192107241) (lf 1071953478270435348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1008911876090232872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 13153894427) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 7969822192339821985828) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1335443) (lf 3162371) (lf 130854232637496) (lf 1335443)) (node (lf 97318524510351) (lf 16643981328) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 9298059832039456702516) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 936845488643768328) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 13422362664) (lf 1499191) (lf 1499191)) (node (lf 114362766901390) (lf 1130480481410842632) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507057823949) (lf 7674674273965792755724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691175955) (lf 3277175) (lf 3691175955) (lf 3691175955)) (node (lf 516139) (lf 139651399532616) (lf 516139) (lf 516139)) (node (lf 119311441649815) (lf 1130533258909286422) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 7674737328758622568468) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005875364007) (lf 16107044899) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 1117010363385823272) (lf 1630403) (lf 1630403)) (node (lf 8523620447) (lf 1130533263338471512) (lf 8523620447) (lf 8523620447)) (node (lf 9150697582724241866934) (lf 828759099599945766) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11074084997) (lf 3358987) (lf 8707908145663846449220) (lf 11074084997)) (node (lf 106114751783085) (lf 900814488306286608) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 9298059833138968330294) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820872) (lf 9002893888271801679880) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 918828891447050372) (lf 3211601) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 131952938975276) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396644407632368042000) (lf 1130534357481406472) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826572574827) (lf 6789140487533087719438) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3825393673) (lf 3441023) (lf 3825393673) (lf 3825393673)) (node (lf 4362575925) (lf 136355548954736) (lf 4362575925) (lf 4362575925)) (node (lf 6510288983) (lf 1130537658029604902) (lf 6510288983) (lf 6510288983)) (node (lf 8389566517) (lf 90170020102166) (lf 8389566517) (lf 8389566517))) (node (node (lf 10920724715757726105608) (lf 109955994943523) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12027736550504451858498) (lf 7527091331768779194412) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 106994141370981130044981282) (lf 16846274670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554745) (lf 118758396592166) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 8560262142076933308496) (lf 4764852231)) (node (lf 12282388627) (lf 1080962874132037648) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947140) (lf 8855446067257749012544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 9003056017858387312648) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433743) (lf 3539291) (lf 1433743) (lf 1433743)) (node (lf 3825655861) (lf 105565196386356) (lf 3825655861) (lf 3825655861)) (node (lf 712787) (lf 16845471756) (lf 712787) (lf 712787)) (node (lf 16175194287) (lf 118756785979406) (lf 16175194287) (lf 16175194287))) (node (node (lf 1564823) (lf 1335336) (lf 1564823) (lf 1564823)) (node (lf 8523358271) (lf 864790088797028392) (lf 8523358271) (lf 8523358271)) (node (lf 136904298930377) (lf 1130522266074546232) (lf 136904298930377) (lf 136904298930377)) (node (lf 69827109511283) (lf 114359276273686) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11068532865973856059428) (lf 1116991674574110772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 792714907404632072) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 1044943977013116998) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1106053) (lf 69826975227967) (lf 8560181064089500958776) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1144052856904466556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 7527091336166825705524) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 9002749773083725561864) (lf 15369543845) (lf 15369543845))) (node (node (lf 4899086345) (lf 3359035) (lf 130857722298476) (lf 4899086345)) (node (lf 101716973625493) (lf 1135019264605519888) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 9371909871923351961676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429613) (lf 6789140486433576091660) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426915254343) (lf 1130534358286712852) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192074417) (lf 7674674278363839266836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810742502000967812) (lf 13423370312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223011896) (lf 963880277192015912) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810525) (lf 1130531063107223622) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 101166076067876) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 872488965) (lf 3293443) (lf 7969885260326791331908) (lf 872488965)) (node (lf 131403519221927) (lf 95660598951952) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 8855401024664405458996) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 7231952413996934955016) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740152582155) (lf 3162439) (lf 24740152582155) (lf 24740152582155)) (node (lf 65424633258023) (lf 16107044904) (lf 65424633258023) (lf 65424633258023)) (node (lf 1712209) (lf 1130493675550572552) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 107761535320076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777044238822162438) (lf 3539321) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 136353133035596) (lf 1564861) (lf 1564861)) (node (lf 135804116066455) (lf 1130504672546062372) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 7969930269934786052116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035927981061849222) (lf 16644333688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167980613) (lf 1117015860944044072) (lf 5167980613) (lf 5167980613)) (node (lf 12986944728738600517712) (lf 14496235547) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393833) (lf 1044931881714122790) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 130855037943876) (lf 13221601413)) (node (lf 105564995961004) (lf 1135001672419213328) (lf 105564995961004) (lf 105564995961004)) (node (lf 1679437) (lf 9371864823832450269238) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 7969885227341442498568) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 25839664226311) (lf 3424597) (lf 25839664226311) (lf 25839664226311)) (node (lf 135801968418967) (lf 98967723868206) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027432137) (lf 16845438984) (lf 14027432137) (lf 14027432137)) (node (lf 69826438291503) (lf 6789149494732342476814) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5972860937) (lf 131954482479139) (lf 5972860937) (lf 5972860937)) (node (lf 8389107765) (lf 139654620758136) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 138001998282822) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 11812388886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154485291) (lf 112155286634531) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 9298023798844391161900) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876163) (lf 6051162634893771505672) (lf 1876163) (lf 1876163)) (node (lf 136905641238745) (lf 882806693846089784) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9076843033735778336848) (lf 9597689991)) (node (lf 1482805) (lf 864791188308672528) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 8855355999663247949896) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 130851011411976) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3440993) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 123157382692916) (lf 66524816023607) (lf 66524816023607)) (node (lf 16309215443) (lf 1130531059349127182) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 82473304375316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1835200) (lf 13087637548) (lf 1835200) (lf 1835200)) (node (lf 12953575607) (lf 1135006070465789992) (lf 12953575607) (lf 12953575607)) (node (lf 1117015867454570696) (lf 1130537659237564472) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511255) (lf 129752439291926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 130304007577771) (lf 963880282359513160) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 9371765740242601426990) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 7674512142180183867400) (lf 7047258149) (lf 7047258149)) (node (lf 2056427) (lf 13960085584) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 9076734934150581715000) (lf 1597573)) (node (lf 61026049810471) (lf 12080021520) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013063) (lf 7379562419573154644020) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986815079) (lf 7305658325498614562824) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3375425) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702859460757) (lf 1144046255204073488) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040730823) (lf 8855446079352376918102) (lf 16040730823) (lf 16040730823)) (node (lf 110016382146554406048989228) (lf 91268860657676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 434197) (lf 3285391) (lf 434197) (lf 434197)) (node (lf 136351858475188) (lf 138551351017536) (lf 136351858475188) (lf 136351858475188)) (node (lf 103367511432038939215151174) (lf 9933119508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 8781478922788425629716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8412526040113556504708) (lf 13691805772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559217) (lf 1135017065582231592) (lf 12953559217) (lf 12953559217)) (node (lf 761933) (lf 16845946950) (lf 761933) (lf 761933)) (node (lf 135805995245751) (lf 108862657576996) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 8560226106682844512324) (lf 1409392645)) (node (lf 131403384971407) (lf 112155286634512) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 7379562420672666271798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3293511) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 95669054717996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192781) (lf 1130511267736879112) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 8707836057283482812428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 3391869) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 131955757547606) (lf 1564851) (lf 1564851)) (node (lf 1108004270018969750) (lf 138000521805862) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727597867123) (lf 114359142055956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 57727112241189) (lf 16912449603) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907571875973) (lf 1144046255204073512) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401323098192) (lf 1130537662458789992) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077785) (lf 7969822193439333613606) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 8707800060372300988486) (lf 7231862348606289805445)) (node (lf 131954281685164) (lf 900815587817930768) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928551710789) (lf 9298239977124063477814) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 7969930263337716285448) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1215997189231337482) (lf 3424599) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9076653869361651925158) (lf 112161863598126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948553) (lf 138000521592844) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 11812323342) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1261056275651919880) (lf 13086556176) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980123837) (lf 1008900880973791272) (lf 16980123837) (lf 16980123837)) (node (lf 991321) (lf 138004548419692) (lf 991321) (lf 991321)) (node (lf 139104664461493) (lf 101165136543766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11611234443) (lf 123158389325864) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 8855355984270085161004) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 8559919828922833928200) (lf 1892547) (lf 1892547)) (node (lf 1121531563521933528) (lf 1098979475960266808) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 134154378182736) (lf 10134610055)) (node (lf 64324987297813) (lf 1116992771199516688) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724033677) (lf 9150548940839411433544) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 6789041407241773760524) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023080250851336) (lf 3539297) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852417093) (lf 16845488142) (lf 7852417093) (lf 7852417093)) (node (lf 1974385) (lf 792724803814735892) (lf 1974385) (lf 1974385))) (node (node (lf 1368227) (lf 12080930868) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 963870381587218472) (lf 12819292335) (lf 12819292335)) (node (lf 761931) (lf 1130512371275055172) (lf 761931) (lf 761931)) (node (lf 69826975260727) (lf 792724804888477732) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 103915728511141) (lf 963882483530252364) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 9298059828740921819182) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 6124994647185017716744) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675216444) (lf 15839133804) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597575) (lf 1148555360443678910) (lf 118759604551736) (lf 1597575)) (node (lf 11142328842320922066958) (lf 13690830864) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125705) (lf 7527172400960118521908) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 91268592222216) (lf 7449927719) (lf 7449927719))) (node (node (lf 13422895236) (lf 3506497) (lf 13422895236) (lf 13422895236)) (node (lf 9002857885867424759956) (lf 11677319208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13624729743) (lf 9298276037806919712880) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639757) (lf 936845488912203788) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 98966046916740) (lf 3457393) (lf 98966046916740) (lf 98966046916740)) (node (lf 499763) (lf 123158724870216) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 1130504671606538262) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 7674728321559367811092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88859811084653856798556166) (lf 14362894422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 1117004865827602472) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 1130537660848177232) (lf 16980386013) (lf 16980386013)) (node (lf 135805189939383) (lf 118758262374436) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 114362363281476) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 138546786926608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443769480) (lf 7527172402059630149686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 7674728314962298044424) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 94567463469188) (lf 3457353) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107957911) (lf 109962706092076) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750363153) (lf 972852292208517128) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368015970476) (lf 134149814779916) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870385950048390) (lf 3506557) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 131956428636256) (lf 2056371) (lf 2056371)) (node (lf 5973401673) (lf 1130512369261789222) (lf 5973401673) (lf 5973401673)) (node (lf 8389599349) (lf 8781695095570539806740) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338833158153) (lf 17047249022) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 8855220876281263800364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 1130537662727225452) (lf 15101272273) (lf 15101272273)) (node (lf 13872496543862660726840) (lf 107763280150566) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 127556637229126) (lf 2617319431)) (node (lf 3691405331) (lf 1135002771930857488) (lf 3691405331) (lf 3691405331)) (node (lf 59928820162629) (lf 9150485886046581620800) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 114358336749576) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171595) (lf 3359067) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 136351119769646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353741) (lf 1130522263121756172) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 7969876223440722624526) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056277933621256) (lf 112163272884240) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1135012671898681516) (lf 1008901980485435432) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8120901705) (lf 1441819) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498612) (lf 7674737329858134196246) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8633859947400709554314) (lf 138551552344104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9371909854331165917228) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 792711608869699592) (lf 1925283) (lf 1925283)) (node (lf 1121531562716496056) (lf 972885283463430212) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 129756868477016) (lf 13355901063)) (node (lf 101716973740197) (lf 918844280247222288) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629957) (lf 9150593976835685220424) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712109) (lf 7231790286609372577804) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 82814444134824463330082835) (lf 3260771) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279119913) (lf 117659958689846) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852302357) (lf 138000521658388) (lf 7852302357) (lf 7852302357)) (node (lf 62129722695761) (lf 882802293920530452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29140078370853) (lf 12214362166) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1135007169977434152) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608356753915930) (lf 1130533261996294212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113038991888536552793096246) (lf 828759099465728036) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 130304812916909) (lf 1080981571400237142) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 9371909855430677545006) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 7305586267904576503816) (lf 16443580645) (lf 16443580645)) (node (lf 139104664527037) (lf 7305793459875714990136) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 90119) (lf 9335178535360133824700) (lf 9002893914660080746552) (lf 90119)) (node (lf 6936768500368374268044) (lf 1117024657037197347) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99135164195684672269221896) (lf 9372080992216517935150) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140924421) (lf 3522869) (lf 130857453863016) (lf 1140924421)) (node (lf 134702322573461) (lf 1144024264971190288) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707800064226900869260) (lf 9372081006510169096264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 81373255860236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3228009) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 139650191573046) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262308438036) (lf 1130522263658627092) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 132507192107217) (lf 11812372500) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 125906229502117) (lf 13422362659) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1080969471201902632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 16845930564) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 8560118002699601379364) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1597587) (lf 3187075) (lf 134152767569976) (lf 1597587)) (node (lf 131403519221931) (lf 16912449552) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906181) (lf 9371846808334429126708) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 972874285662797832) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 13690830888) (lf 31339772698647) (lf 31339772698647)) (node (lf 130855844003982) (lf 1130481580922486792) (lf 130855844003982) (lf 130855844003982)) (node (lf 132507057823917) (lf 9076626823570268815372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838659603) (lf 3342711) (lf 5838659603) (lf 5838659603)) (node (lf 516123) (lf 117661435084876) (lf 516123) (lf 516123)) (node (lf 135804250415255) (lf 1130537656955863062) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 7969885233938512265236) (lf 16443662547) (lf 16443662547))) (node (node (lf 819750800901554310) (lf 16107462768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663171) (lf 1135024762163740712) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 1130534362850115672) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957162926262) (lf 882802295128490022) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 9076843027138708570180) (lf 13221568645)) (node (lf 132503030849709) (lf 918828887084204048) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 9076680864566774104072) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112161729912964) (lf 3244369) (lf 112161729912964) (lf 112161729912964)) (node (lf 135802102669479) (lf 136350985551916) (lf 135802102669479) (lf 135802102669479)) (node (lf 12396716465226405969936) (lf 1130537656016338952) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826572574823) (lf 7969732108252646506510) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5972877321) (lf 3473791) (lf 5972877321) (lf 5972877321)) (node (lf 4362575917) (lf 138554572243056) (lf 4362575917) (lf 4362575917)) (node (lf 66526426882121) (lf 16845684774) (lf 66526426882121) (lf 66526426882121)) (node (lf 112434676557187077582389300) (lf 7305658333195195957270) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10920940896786378440712) (lf 109962102112296) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027664485213765386246) (lf 7379562415175108132908) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892581) (lf 1130538762775740532) (lf 1892581) (lf 1892581)) (node (lf 136905775456473) (lf 127554489745446) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 8707836094666878156880) (lf 2617434119)) (node (lf 16308953267) (lf 1116991671687872528) (lf 16308953267) (lf 16308953267)) (node (lf 100344237589254090412032012) (lf 9298239982621621616704) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621465800) (lf 9076842994153359736840) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136309) (lf 109963242962996) (lf 66524279136309) (lf 66524279136309)) (node (lf 942163) (lf 1130494775464869902) (lf 942163) (lf 942163)) (node (lf 17114718443) (lf 127552879132686) (lf 17114718443) (lf 17114718443))) (node (node (lf 1564815) (lf 1597480) (lf 1564815) (lf 1564815)) (node (lf 4228309039) (lf 900818886352863272) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687688) (lf 1130531062167699512) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440377431) (lf 118757322850326) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 11068532865973856059404) (lf 918844280247222339) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852103) (lf 7379517380278345973806) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 6789068426640514777096) (lf 7315726437) (lf 7315726437)) (node (lf 2072827) (lf 13288996934) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 9076689898154307928120) (lf 1138821)) (node (lf 8707709974640019669132) (lf 327696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 8264961099116549947444) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 90169080578056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 4899282953) (lf 3391803) (lf 134156257230956) (lf 4899282953)) (node (lf 134702591025317) (lf 1144026463994478608) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027415751) (lf 9150666036628746534988) (lf 14027415751) (lf 14027415751)) (node (lf 59930162339885) (lf 90169349013516) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3556941843) (lf 3244397) (lf 3556941843) (lf 3556941843)) (node (lf 136902151184565) (lf 123158187999296) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106488855) (lf 1130537656821645332) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 7969822183543728963604) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1026919682631049378) (lf 13690830883) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575609) (lf 1008916274136809512) (lf 12953575609) (lf 12953575609)) (node (lf 794717) (lf 1130537660177088582) (lf 794717) (lf 794717)) (node (lf 136905775308983) (lf 7969876235535350530084) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 8560181070686570725444) (lf 1409359877)) (node (lf 131403519221903) (lf 100059182333968) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013001) (lf 9150548929844295155764) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 7305739390291907379208) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3211591) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633159703) (lf 16643981352) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 1130494775062216712) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 108861046964236) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 1548467) (lf 138552156323916) (lf 1548467) (lf 1548467)) (node (lf 1108004270019068102) (lf 1130531060825522212) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16309182643) (lf 8560226080294565445652) (lf 16309182643) (lf 16309182643))) (node (node (lf 8486322024707295297670) (lf 16643981379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 1135030259721961512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 16846094424) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393785) (lf 11812519974) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074183301) (lf 3440913) (lf 134153572876356) (lf 11074183301)) (node (lf 131953275027628) (lf 1144008871808172048) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535388921925) (lf 9150548930943806783542) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205353373736) (lf 8560181037701221892104) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961448974183116652550) (lf 3490133) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015642742935) (lf 100067235512366) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206733) (lf 1130481581190922252) (lf 15101206733) (lf 15101206733)) (node (lf 110621361578709332567834670) (lf 8560036925811680657422) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5973155861) (lf 1335312) (lf 5973155861) (lf 5973155861)) (node (lf 8389107757) (lf 139654889193596) (lf 8389107757) (lf 8389107757)) (node (lf 8120967257) (lf 138002669371472) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 7305739397988488773654) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3020251147) (lf 112163272884264) (lf 3020251147) (lf 3020251147)) (node (lf 14430052551) (lf 7527172396562072010796) (lf 14430052551) (lf 14430052551)) (node (lf 1876131) (lf 6124949611188743929864) (lf 1876131) (lf 1876131)) (node (lf 136905641238713) (lf 936849889374634040) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 127557308317776) (lf 10134560903)) (node (lf 31339638464533) (lf 900819985864507408) (lf 31339638464533) (lf 31339638464533)) (node (lf 112713566560397) (lf 9150503904843137646664) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 134149546344456) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224988445433233416) (lf 3473761) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825655849) (lf 131953475846196) (lf 3825655849) (lf 3825655849)) (node (lf 14430134419) (lf 1130533258372415502) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 792723704303091732) (lf 16040911023) (lf 16040911023))) (node (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 864791188308672552) (lf 12953575599) (lf 12953575599)) (node (lf 136354476007624) (lf 1130538758749208632) (lf 136354476007624) (lf 136354476007624)) (node (lf 69827109511223) (lf 130851950936086) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95119232770189) (lf 963880277192015939) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 8855301942174068244526) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 8559955857719852957704) (lf 7852630117) (lf 7852630117)) (node (lf 2072701) (lf 1044953872617767000) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 114361557975096) (lf 1138823)) (node (lf 61026049777679) (lf 12214255632) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 8855301945472603127860) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960357789828) (lf 3408193) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322458773) (lf 1135043453861691408) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027382927) (lf 9150593984532266614870) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091627) (lf 828759097855115276) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 98966046916740) (lf 3342703) (lf 98966046916740) (lf 98966046916740)) (node (lf 136352328261814) (lf 139650862661696) (lf 136352328261814) (lf 136352328261814)) (node (lf 103366625961301253300994070) (lf 16845537300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132506789224625) (lf 9002839851673342902292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1368103) (lf 14362001443) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 1144024264971190312) (lf 12953526449) (lf 12953526449)) (node (lf 1024093) (lf 1130531063778312272) (lf 1024093) (lf 1024093)) (node (lf 140204310323415) (lf 114360215797796) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8707800059272789360708) (lf 2483134469)) (node (lf 131403384938639) (lf 123151745089552) (lf 131403384938639) (lf 131403384938639)) (node (lf 7969930299079227113608) (lf 7527136373262611120182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 9076626821371245559816) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104703966975552176150) (lf 98967589650476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395921) (lf 891787497707888648) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 118756651761676) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429642887) (lf 3416479) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 136353804124246) (lf 1564843) (lf 1564843)) (node (lf 1108003719927611542) (lf 828753594659684379) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131123) (lf 8560262109091584475156) (lf 8121131123) (lf 8121131123))) (node (node (lf 31338833174537) (lf 16913031292) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 1144050653250650152) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961617) (lf 1130538761970434152) (lf 123709890961617) (lf 123709890961617)) (node (lf 66528306077753) (lf 8560118003799113007142) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1105927) (lf 3391763) (lf 114362497499206) (lf 1105927)) (node (lf 1466419) (lf 918829986595848208) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 9372062982216054931510) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 8560226073697495678984) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1215997189231337478) (lf 3473751) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16175079633) (lf 1130504670935449612) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 7674674275065304383502) (lf 16175194347) (lf 16175194347))) (node (node (lf 1261056277933637652) (lf 107214061027344) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 810743593928343592) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769417) (lf 138004682637422) (lf 66526963769417) (lf 66526963769417)) (node (lf 1135043461982863588) (lf 7674728322658879438870) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15772000427) (lf 131948911853603) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 9371864818334892130348) (lf 15503909063) (lf 15503909063)) (node (lf 1892515) (lf 76974940848136) (lf 1892515) (lf 1892515)) (node (lf 1121531563521933496) (lf 12349472824) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 135253889826896) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 1135007169977434128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960662733) (lf 9298122893429356281928) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 78074720927756) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250834952) (lf 3162467) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543157) (lf 105565330604086) (lf 4362543157) (lf 4362543157)) (node (lf 7852466245) (lf 1130485979774369812) (lf 7852466245) (lf 7852466245)) (node (lf 62129856946281) (lf 6789149498030877360148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1400995) (lf 12080144436) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 1008906378532012072) (lf 1564855) (lf 1564855)) (node (lf 778323) (lf 936856480001851419) (lf 778323) (lf 778323)) (node (lf 69826975162455) (lf 6789149506826970382372) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 97318390243469) (lf 1008918477656555596) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 8265060175009817395246) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 792716006916276232) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050138345532) (lf 15973351534) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204363) (lf 140204511772862) (lf 8781695115361749106744) (lf 1204363)) (node (lf 11142328850567594852366) (lf 14362001424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 828759097586679816) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 12080021544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040681615) (lf 9372081028500401651824) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639725) (lf 972874285931233292) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 98966046916740) (lf 3482023) (lf 98966046916740) (lf 98966046916740)) (node (lf 499755) (lf 131954818023496) (lf 499755) (lf 499755)) (node (lf 135804250415315) (lf 1130511268676403222) (lf 135804250415315) (lf 135804250415315)) (node (lf 1085498367650955440) (lf 7969876226739257507860) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1135019264605519912) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 1130538760359821392) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968363734) (lf 127554355527716) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 8560262135479863541828) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 139646432772112) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443753096) (lf 7896107283534492270646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 7969876220142187741192) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112159649513604) (lf 3391821) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669491) (lf 112161729380396) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843385361) (lf 1130522262853320712) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298226494919463764140) (lf 8559955861018387841038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675913) (lf 3539325) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 136354475212896) (lf 2056363) (lf 2056363)) (node (lf 8120901719) (lf 1130522264866586662) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867061) (lf 127553281785876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 57728185999397) (lf 94560953106467) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 9150368781461153497132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709823844560) (lf 16846258284) (lf 123709823844560) (lf 123709823844560)) (node (lf 13872496542763149099064) (lf 9002902911963730853926) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 129755660517446) (lf 4764803079)) (node (lf 12282405043) (lf 1144009971319816208) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 8855355995265201438784) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 8560262102494514708488) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745222795) (lf 3391835) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 132506252353737) (lf 1130531059214909452) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 7969930266636251168782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221203) (lf 131954482479120) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 1116988373152940072) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 2056368) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 108861718052886) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1417261) (lf 139651063988264) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8855446056262632734764) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 6789041405042750504968) (lf 1990851) (lf 1990851)) (node (lf 1121530463204868280) (lf 1044942877501489220) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 130856380121176) (lf 13356032135)) (node (lf 101716973740181) (lf 963880277192015888) (lf 101716973740181) (lf 101716973740181)) (node (lf 121509793800333) (lf 9150666034429723279432) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 7674512144379207122956) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 123157516910646) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711205956) (lf 1130504671472320532) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1657386792662171728) (lf 936845489449074708) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88255274378863047984037892) (lf 13087719478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 1144014369366392872) (lf 2089151) (lf 2089151)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 1044931881579905060) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 130304007577741) (lf 1117010368419266646) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 9298167915131978907694) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 7674521149379438624776) (lf 15638241477) (lf 15638241477)) (node (lf 1139548161054703836) (lf 7674728341350577111096) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 286727) (lf 2089087) (lf 107764488110136) (lf 286727)) (node (lf 8707709976289488486564) (lf 1117024662070427760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527527676485877768) (lf 7084369478396991160372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 792723703497785352) (lf 16443547845) (lf 16443547845))) (node (node (lf 22541129293829) (lf 3359031) (lf 134155988795496) (lf 22541129293829)) (node (lf 103916265447589) (lf 1080976068271767568) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 8265105227498765598796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 82472767504396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161436819) (lf 3309929) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 109964048269376) (lf 106115288719541) (lf 106115288719541)) (node (lf 12544308438262711091220) (lf 1130531059751780372) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 132507192107185) (lf 7231952420594004721684) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 125905692565637) (lf 13423108168) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 1116998268757737512) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056395) (lf 936857579513495579) (lf 2056395) (lf 2056395)) (node (lf 140204444672183) (lf 8781478931584518651940) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 135252279214136) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 17046683664) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502109321) (lf 7896125296833490157620) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 1044931879700856840) (lf 15638257863) (lf 15638257863))) (node (node (lf 909820592747806859) (lf 3293509) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424767508519) (lf 14362001448) (lf 65424767508519) (lf 65424767508519)) (node (lf 130855843971214) (lf 1130484879457419272) (lf 130855843971214) (lf 130855843971214)) (node (lf 139104396091597) (lf 101164465455116) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838659591) (lf 3424633) (lf 5838659591) (lf 5838659591)) (node (lf 417835) (lf 123158993305676) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 16845553686) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 8560181044298291658772) (lf 16443662515) (lf 16443662515))) (node (node (lf 1035927981531652258) (lf 16107044931) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 1144031961552699432) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1130537661385048152) (lf 1843297) (lf 1843297)) (node (lf 9372058511608756486326) (lf 936845490657034278) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 127556503011396) (lf 10000375941)) (node (lf 132504104607919) (lf 1080958476085461008) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925323) (lf 8265060179407863906358) (lf 1925323) (lf 1925323)) (node (lf 108807456308923179341512744) (lf 107761266884616) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3375445) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 138550008840236) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396716473473078722576) (lf 1130538755527983112) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574767) (lf 8560027918612425900046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5973155863) (lf 3506559) (lf 5973155863) (lf 5973155863)) (node (lf 8389140541) (lf 139654083887216) (lf 8389140541) (lf 8389140541)) (node (lf 5973401673) (lf 138001058758712) (lf 5973401673) (lf 5973401673)) (node (lf 139104933028083) (lf 91269531746326) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10920940896786378424328) (lf 109955995164712) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12027736542807803314182) (lf 7527136367765052981292) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925349) (lf 16846323828) (lf 1925349) (lf 1925349)) (node (lf 136905775456441) (lf 129753513033766) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 118761215164496) (lf 4764917767)) (node (lf 16308920467) (lf 1135006070465789968) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 9298276011418640646208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621449416) (lf 127552476479496) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 44531361898509) (lf 3375457) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558569) (lf 112162266251316) (lf 35737953558569) (lf 35737953558569)) (node (lf 679955) (lf 1130511268139532302) (lf 679955) (lf 679955)) (node (lf 16040943791) (lf 792716007721582612) (lf 16040943791) (lf 16040943791))) (node (node (lf 12751913102) (lf 11544059948) (lf 12751913102) (lf 12751913102)) (node (lf 8523341879) (lf 1080962874132037672) (lf 8523341879) (lf 8523341879)) (node (lf 136354476007638) (lf 1130533261190987832) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440377399) (lf 8707908120375079010326) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 97318390292645) (lf 918844288233209928) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 7527091332868290822190) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 7231790284410349322248) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 972891880533196880) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 14093884496544902529086) (lf 108863999754296) (lf 1204357)) (node (lf 8707709976289488437388) (lf 11543085072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 8855256909476329340980) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 792724803009429512) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 135255768875116) (lf 79791760605864921497911300)) (node (lf 134702591025301) (lf 1117024657037197328) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040730827) (lf 9372026965513663807564) (lf 16040730827) (lf 16040730827)) (node (lf 68726792233005) (lf 792724803277864972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 172051) (lf 3162479) (lf 172051) (lf 172051)) (node (lf 105565532897460) (lf 131954281152576) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426915254295) (lf 1130538756333289492) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856721) (lf 8560117993903508357140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1026915284114751620) (lf 13691543628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575601) (lf 1080973869248479272) (lf 12953575601) (lf 12953575601)) (node (lf 6510321741) (lf 1130538759688732742) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 107763145932836) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 108864805060676) (lf 2483101701)) (node (lf 96218744414351) (lf 105557411561488) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 8855446060660679245876) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 7674674271766769500168) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582149) (lf 3227975) (lf 24740152582149) (lf 24740152582149)) (node (lf 93694038668630720082395158) (lf 16912449576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62127843418185) (lf 138000521560072) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 7969930265536739541004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 1548459) (lf 139651667968076) (lf 1548459) (lf 1548459)) (node (lf 972895731106496662) (lf 1130537657895387172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9224480056519836713138) (lf 8707800032884510294036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338833174565) (lf 16644595832) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 1117024657037197352) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 1130533264412213352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440295513) (lf 7231952430489609371686) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 7969930297422576746566) (lf 13221666949)) (node (lf 1080969475564880044) (lf 819750793317302288) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928820162635) (lf 9150593966940080570422) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 9002902895471056437256) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1215980696489771014) (lf 3539285) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135801968320663) (lf 105564793733166) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948557) (lf 1130484879725854732) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 936845489046421518) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5973155849) (lf 548880) (lf 5973155849) (lf 5973155849)) (node (lf 12953559221) (lf 900814488306286632) (lf 12953559221) (lf 12953559221)) (node (lf 794713) (lf 138003206242392) (lf 794713) (lf 794713)) (node (lf 139104933028021) (lf 7674674279463350894614) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7181017131) (lf 117660831105064) (lf 7181017131) (lf 7181017131)) (node (lf 15503794375) (lf 9298059827641410191404) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 792710509358055432) (lf 1925351) (lf 1925351)) (node (lf 136905641107641) (lf 972878686393663544) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 129756331606096) (lf 11208302727)) (node (lf 64325255864357) (lf 918834384642424848) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510062301381) (lf 9371864833728054919240) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 135249057988616) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 3490145) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136297) (lf 136351522422836) (lf 66524279136297) (lf 66524279136297)) (node (lf 16309182611) (lf 1130537656418992142) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 6789140490831622602772) (lf 17114718383) (lf 17114718383))) (node (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 900819985864507432) (lf 1581247) (lf 1581247)) (node (lf 778333) (lf 16845832248) (lf 778333) (lf 778333)) (node (lf 66528440148023) (lf 134150485868566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 130303739125925) (lf 1080973869248479267) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 7527172397661583638574) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 9002677715489687502856) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050675347548) (lf 14496956504) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 8560262128882793775160) (lf 1204359)) (node (lf 11142112669538808283150) (lf 12885426192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 9150449850652492824628) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3440961) (lf 109960357789828) (lf 109960357789828)) (node (lf 6936804533563976614036) (lf 1144052852273938448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040730767) (lf 9371954913417183887446) (lf 16040730767) (lf 16040730767)) (node (lf 132507057873101) (lf 882802293383659532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10000416900) (lf 3375473) (lf 10000416900) (lf 10000416900)) (node (lf 136352328261812) (lf 112163608428616) (lf 136352328261812) (lf 136352328261812)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 101165002326036) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30239724216359) (lf 14362632278) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194305118384) (lf 1008918473160097832) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8389369933) (lf 1130533262801600592) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 8560262117887677497380) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9002947964452679057476) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 131948911853584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 8855301946572114755638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 101164197019656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3408201) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 100067101294636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418129) (lf 1130512367248523272) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167084) (lf 127552744914956) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429905047) (lf 3441021) (lf 14429905047) (lf 14429905047)) (node (lf 2056383) (lf 138552827412566) (lf 2056383) (lf 2056383)) (node (lf 1777753) (lf 1130504672680280102) (lf 1777753) (lf 1777753)) (node (lf 8389566579) (lf 118757188632596) (lf 8389566579) (lf 8389566579))) (node (node (lf 57728185999399) (lf 17046986878) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026932878649893058) (lf 1144052852273938472) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101305049) (lf 16846225512) (lf 15101305049) (lf 15101305049)) (node (lf 66527500640313) (lf 101166210285606) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 8560262136579375169606) (lf 1006706695)) (node (lf 3691421747) (lf 1080959575597105168) (lf 3691421747) (lf 3691421747)) (node (lf 59928551710733) (lf 7896107289032050409536) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388489) (lf 9002947931467330224136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215997189164187654) (lf 3490135) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 1130512367516958732) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090799) (lf 8560117990604973473806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10330573028832359645192) (lf 109964249595920) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 16980091061) (lf 819750793317302312) (lf 16980091061) (lf 16980091061)) (node (lf 6510288969) (lf 138005085290612) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513076) (lf 8560172038198548529174) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745452171) (lf 131954482479144) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 8855401020266358947884) (lf 14430036103) (lf 14430036103)) (node (lf 1990891) (lf 6051171642093026263048) (lf 1990891) (lf 1990891)) (node (lf 1121531563521802424) (lf 891820490170613828) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 8707908156658962727000) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 900825483422728208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510062301325) (lf 9371909869724328706120) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 792714907673067532) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3195235) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 109963377180726) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973254165) (lf 1130493676355878932) (lf 5973254165) (lf 5973254165)) (node (lf 62129856946257) (lf 8560036929110215540756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 1080963973643681832) (lf 17114325175) (lf 17114325175)) (node (lf 778315) (lf 1130522266879852612) (lf 778315) (lf 778315)) (node (lf 69826975162423) (lf 7969741127546529169444) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 130304007577765) (lf 1008918479804039244) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 9371864819434403758126) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 6789077433839769534472) (lf 6778560549) (lf 6778560549)) (node (lf 114852565098911132447113276) (lf 16376004724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335435) (lf 140204511707326) (lf 127555697705016) (lf 1335435)) (node (lf 11142328850567594819598) (lf 15033171984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311039013061) (lf 8855337974269622157364) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 882802293115224072) (lf 7986798631) (lf 7986798631))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002857884217955877012) (lf 12214255656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040648847) (lf 9372081032898448162936) (lf 16040648847) (lf 16040648847)) (node (lf 130307900154029) (lf 1044931879969292300) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12080816260) (lf 3195253) (lf 12080816260) (lf 12080816260)) (node (lf 499739) (lf 136352864600136) (lf 499739) (lf 499739)) (node (lf 119311441748119) (lf 1130522263792844822) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 8560172037099036901396) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 1144026463994478632) (lf 680003) (lf 680003)) (node (lf 138553499295948) (lf 16846028880) (lf 138553499295948) (lf 138553499295948)) (node (lf 9372063017957968363702) (lf 129753378816036) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 8707836088069808390212) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 783720896249823248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 8855337975369133785142) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8560172030501967134728) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891447050372) (lf 3457357) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 117659287601196) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192721) (lf 1130531058946473992) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007367613317292) (lf 82472901722126) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825393685) (lf 3359103) (lf 3825393685) (lf 3825393685)) (node (lf 1126004373065187498) (lf 138553498501216) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 729175) (lf 1130531060959739942) (lf 729175) (lf 729175)) (node (lf 8121131061) (lf 129752305074196) (lf 8121131061) (lf 8121131061))) (node (node (lf 57727112224777) (lf 107214463729704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878448541828) (lf 9371729710346070769708) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 1130537662861443182) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 8560226090190170095654) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 134153707094086) (lf 1543626759)) (node (lf 12148170899) (lf 864790088797028368) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162573) (lf 9371864829330008408128) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664621465828) (lf 118756383326216) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222791) (lf 3440987) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 139649654702126) (lf 35737953558581) (lf 35737953558581)) (node (lf 1080987069898653896) (lf 1130533258238197772) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 114358739402766) (lf 17114734831) (lf 17114734831))) (node (node (lf 221195) (lf 138551552344080) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 1135002771930857512) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930391) (lf 1130511270958104632) (lf 136904298930391) (lf 136904298930391)) (node (lf 1135043461982748852) (lf 8560226081394077073430) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 59926403915789) (lf 1008900885470511148) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 9372026947921477763116) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 8559928836122088685576) (lf 1990819) (lf 1990819)) (node (lf 2056315) (lf 13154779204) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 134154915053656) (lf 7305658333200028598407)) (node (lf 134702591025331) (lf 1080973869248479248) (lf 134702591025331) (lf 134702591025331)) (node (lf 130305886822541) (lf 9298239987019668127816) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 7969660049559096819724) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013707411) (lf 3342691) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 131953610063926) (lf 4362543145) (lf 4362543145)) (node (lf 12544200349672228290580) (lf 1130511268542185492) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1657386792662138960) (lf 972874286468104212) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88255274414891845003001860) (lf 12886237248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 900825483422728232) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 11812503588) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 130304812884133) (lf 1135024766928781398) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852041) (lf 9298239972726016966702) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 7969669054559328321544) (lf 15638241445) (lf 15638241445)) (node (lf 1139548161054703804) (lf 7969876246530466807864) (lf 1139548161054703804) (lf 1139548161054703804)))))))
set_option maxRecDepth 524288 in
private def p37443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467290ac66b0d71484e16281aaa4231424151813aa40b0e8490251eba3d61ad2907c1d9067d462e8c588a2a41b05bc30f82ad033948160279204a41705bc310819ca41318a48965207926a23a42d55205884a0ef2901c8b323ee066a900c04722b147fe1cd861d0a160f22856c00b003642b20fcc1f903d20cfa8fed0ed115947ee00591f9802e045a8fbc8e510d947d62eb86f08a3f147c2c451f3a3da19228f8c64923df0f1c8f6d16b120147ae2eb8754878b0e6c1e251e9874610448be51e78e46181c2f051e58ada0f342b351e3874242b28f0c0472341474e15691d2a3bf187428883c8907f239441f42d98c6201c41ec42d785ae0ccc16c51dd8bf61f2c33151db8bf61f34331515d82da45728e9c16f23a54766021886b80e2025a066c0cd10d6211e4908846a3af148c1ec51d58bbe174411480750351474e30b80650339474639187c30f45215e4898856854310c404c429d85420cb414e51cf879a14b2875c07d21d543d61bd90f48cbb10842fe865ca39b16041bb881ca39700fc0488015017d47260b8804903151d7e18282ff182d1d6622084a28d7f1d7c2e487588d771afc2e386baa38f1f842cb80b322a61a3c0f291c5927221de48e8876a387185432451c183960872050c0a1017546fe3038756a37b0b0415e833ea3770dcc16851b98b8a46de2e386f0a36b02cc5934909912224220bec16d006a077c0be51b381fa046a8d8c0a1017d46be867833f0e5609a23d2c7230eb51e863d085d10f4946b60b981ad8c6606b28a5c36d229546ae1d08599077d223e194889f111d46a61598943111324a444451a78742182c1df51a5840e083c0e980bca3471e7c3ce82cf0a5d468605080bc923f24bc48f519f82ea074c013493f80ba24fa8cec2a70339466e00c85e0a33318841e3c39b078d465e1cd80690791465612e833ea327013c08b519182e618bc2f0518fa15220ea8c6c1050a3e13c2533c73f0e76299a430c08f10c2462e497883ca31342a44805187a2d6230249fc39b078e023c455892d1075231e49f8941118d46160e8823684db35ac1368d0ca30713f48c0c937119724a446550a18fc242828bfc3a1084e45f602283bca2f717843f487290b1145e6212865ca2ef188c32f517585e20c0c619493382da438c0c0482f926620bc47485aca2e724dc493c7b9106320c449351718b221fba1d6c399075945be1cd83c2a2db217c8b5c92d115545a61538b6ea2cf05b40be47f18fc21fc28b2c06d01251fbe3f087eea2bf1fa48af5163873217a41f983aca2c307ac19f515f8e4a16228aec26d0bd600e40bf515b8bd20fdc324515981fa045a062c37d103d0306060800d0189453e8a785aca2af1f9c3cc881ca2ab196c26c871ea2770dc489d511f86c2447a406c7e30ed620328a9c34d0d1e1fd28a8c5af229f0e1c8a6c8ef11e2226a401c7e706e2207431583530b36200c3359140a2970744121823ca293165c34290a0a28f1f9c1b8881ea28b16744015143888e1fac372881f066a19d28a0c7e51002200c39186010bc1047e123871882330464007811e813705c40218609051a064204cc09b0016026289fc06d013144f602783b8905313b424a852e904f00244148826a2771f9c3be881ca27316bc4099137a136239a89ac8eb10b724a442d513386f6206a898c5fd076d44be2ff8660a25b05cc16181aaa25717ac0be510987464422894c66b0419449e0b98629035144962fd865ea247099419f512184ba0b4a88fc347070d44764968900a2372cac0598ac4a23303f409d511787420efc26583bca22b180c23d83be921f24b44875113891a149c2c45111a21a240a887c60b00a20eea453c8e5114d44364978860a2171c8c3d151098a46104c1ec4227844e088419f510781662b0a882c5990882133424151038c0a1ae2410c7e7035a18bc3198820a20318cc0d550ff82e606b287ec0e3047943ee2eb8756a1f3038c0e8823ca1ef439c2d750f58fce1bbc40f50e982e618d40d6490d8d5643a2442c921121920de41b8884a1e7166c878c35721df1f9440150ed925e228a875c635035523464a088d0a1d313642424875926a21d2873d09d11d1439646889411261235e47888d691a720c446950e3914e239443250cd86a2433240dc7e710354386451892f1205437e39e834b0fe5437618280891c61436e33586b6a1ab435437e4881910224a449b50d983a208e2333c5c50f3d199633285c50ccd435e315879ea1ab24fc4a0891692371bf4419c8331235434e84d8930a1a30b6c19c8240a19f05d40bb833ea19b074410550cb8fca0d643598804a19318f437f48399072221c15950af86be42ba428d0b3070520d641a8850979f0d1c1a28bcea18f225443fc93510fd43161d283a70b11430e12b8276a18314f42718500a17f138c28b50bd8172060c106509fa13e1c0285dc68703c942e612e90b4a16f0d1c59050b583a20d5419f50b3a13a2252858c4e10b1142be12b82b2a15b181c1de50ab90be42a64968866a14f0e2c1c448f592920e0c44ec8371139209641288f50b85429610e894510fb247443e50a3843a245c43cc94110f1428637e87f5213f246484ec9351265426e4a0893ea1330d5410350978b86240449688f48b670e1c1c5c93f1282224a1c4c38b06320e222d8c5b30ade16c284ac2e906be0e22849c4470941) (ReplayFast.packedGroup 6 0x1202970c377067d4b7e0368090a5bb225c1c452db8b361ff296cc6030d694b5e8b085bca5ab179437d8642a5a70e2c40952d1857604ea455c06511554a061e386f925014b3e8b59198a59b1ca427852cb8bd21edc0ce52c98bce1ed43245269806e49a2963c12907914b1619582daa58701142fe83baa5831b8c25352bf84ba0a6295ec6250f8e198a435c04510d502560378094a4ab18943df9254a57747f41e452b98882120a326c06f23bd192e46288a48b7f19342df864aa56f240432152b58c064a42959c07123454ac63d192af86ea059a222c445014d43461b990d0a55711741d65251a4a20eb294ed0e1250b17a432352838c5a0f6293bd19908fb11f4905526988ba458a927c7dd0e461f6a8f3d1e7233148962c184a2a40717f492251e7916a21bc0cd51df8456471e31781a8819b03340cf51a78c6a0f628d1c62707b145e633986f0a2c315fc25151538c0245828a4d0c524ed44ae31991a2a1bf01e494150bb8fc24522857c0472539250630b9284926b1864901492d869a471a494c051234d20860b98820924b0d3485d492387424aaa490c06b012124761f5926892270a9c49248ff8bf2489247ec3a123cd23ee1cd91de91f301a492748f182da44aa477c7e122a5200e4019146901b169440648e58bfa45e23fbc7e10fed06060b6818082ff05b40bf48e385be42ba0cfc16f033d0f261cd83c8833705bc0cd480f8fc6203a40ac7e3102920463f18810913f1f8486f47f38fc21fca1e5c39b07951fd63f087f490271f8c4094853913e214a421c8f11085233647888ee912323c4466485d91e22172416c891105921264488848908b2244422482b91ca20aa459c8e5116522fe48e88be9177247445d4871923a21c2427c91d109d22e649488b8904724d44114329926a0ca207dc93501f522f649a88bc90ab250442a409f9282027a443c941110d23864898922918b24844624009925a00222e1c8ff0b85237e47e85c291bb23ec2e148db91f2170a2bdc8e30af5223646f857a90ab236c2bd484391c215ea411c8dd0af50ca6446832881f7215407d409f9086027a004c823001120ae4158008905b20b4004523180c648c2956c06d2481482e034920a85b30e8c16c522987da48a20bec5f102f946361d3918ca33301a48cc51458fca45128aec1bd22b944f61d0913ca22b0e8488a5131874244c2884c07b221144be314912e8e5f1fa439741db82ea076a40cc7e7103120763f3881c903f1f9c40f41a982e606a20d3c173034d064e0b88192832305c40c8418d82e206320c7c171031d06960b981a487730e841dc43bf87420efa33ac7eb0ce920063f288008fff1f943ff47fd8fca1ff21ecc3a307b109a60bb826889e30e9c278418b82e2062a402c7e510090eee1d083ba876f0e841db510180f24402930c63124c1482603c9208a45b05d491651f780ea47da8abc37722ad03163f380c4a1d301f4874510f8742443a865c59d21954aae23983baa5530ce419a82d2a50705cc09b81a4878718541cd91f3078545f61d0917c833b185c0b7928303394a9e142833e841f01bc0b9822903510826104832f041d4a962bf84a4a547106c04c52a18dea190a94fc0450822025a94ec115003a02ea94dc66b0d694476037809090cf1854433911d23854a6612890b504a54a5e128825321730dcc85c523d84d6046a908c06f242521be448886e915706dc91e486782de0e6c43388ab033a48441e452958a1204ea949c2b9067d4a462208486a51f01ac049528d808a109c8b2528b8cd6424a944c13b001e0242943c62b0cd61782942c1b70f624674941d1890c9144060b982cf22014a068f68646a2171f04885527f8b0614d293ec173058a18cc0d3527b888212820d5c173035606a415c8226a42705cc909527991d2232649a88c8877b0e841de52658736499293bd15f0b120414278527582de08540cd52738f9e15a2144c289023149c60b7819ca47b05bc30b923ca45b19bc916526f845606b2901c16f24620854901526d81ca023a0d6c07902e60b3c0d6526b8c2a0f1a934c5e70f66470a875c17321d5499e06e8026a4cb14341e450eb858643aa903d2071191498e30a91eea42718cc9094909a1c2470a420c8411212191a899c6ef2265475e03d91d6a4c30e8c03d852b07b10ef602783bc924b06d402d861f0f5a249289cc5a3227124be3858660921724bc485525f8882162292ec6cf10de224448a525b808a024a445c94111160ca292cc39504a5495e1aa829ea4ab1c8c3ce52538bf219ac38186b8a4a316fc1e3524f854a482a926c17321d5492e0208092924b4674390877b124a21ba924c78d05ad491e3c68532a48b0e841de524380820242068c3c701a2211c45752198c4a197a451c8a3125e01a490c5241807e024291fc03f0125486e214921aa47b0a940ce523b8b0614b291cc2110d9d09f6144827d067d48de22084a4a33b05bc8ce52358cd21a4a919c5fd0cbd475e31383a30832475a8fbc229224d11f68fb88b288db11f42368588a46318641e3522f808e02f2916c22303d602940ed522b8efa1782914c05d23fd489e393833ea44b1c4432f5223881e1982492c891124948861ca825091ef24bc47b85c2a2c31ad435c87fb22c1487e0b981aaa43b189c207921b8bfa198a90cc8ad233148162fe9204a42f05bc02d919d8c3e)) (q (ReplayFast.packedGroup 6 0x4852420c05d1081034603180d0a42b11c490a547380ba0f22a38c04d022d51be3359190a8db0e841d18438a8d7180ca3254698c261ebc324546788e20edaa32c4710775518e2149244a8c3173c35e486d90da22cc1e5545f884a1f44331493392660eb2974d2e90759497692e819aa63f18d403e931ea8bb152c2a68a808d2f1a5c35185e0a8b71e3409b8530a583134c1e680e3258122261c28889112d19c63f586710b1151660978135004d515e2b68532a8ab075c11e545387420e9424054518d421a542f0544f8e961d4c2f050978b464e5489b85ac8d1b022407a46818d1a1a0484b544d8ba217143ad544b8d4e12229cac367272951262d880f110a7214c4795447818e12a2a22d27f0951510e2679236a88340cc72a83e320a148563829214a87f0fd41f98e66a87b40ec7238401208d50ee2ca87430fee4604a1b5097a12e191aa1cd361094550de271853f0a014ffe1a293fe847f1e1440e423b847e0cd411d53ad8f0a44ca477c58f275a23baa18c6a709011b863709430a86b1afc7fb53b985ee4ee2a19c76b27ed50c61bd881ea85f0e0ca16c38b102150ae31981a6a853164444f5427839624b2a12c4ed0211508e1a990eea84301d40d2541fa49a129aa0ed261234e0b4a9f7d3ef126d506e31e8ff0925724ac3de5419869205ec17d8278a82f112405354158c0a063aa09c80121de4dee300937b0d7147d62e891f4a823165c3fa540fa6c215a2a06cf7f1fe6502e302818ca813065c10b540788ce15dc2d454058d8e203aa01c58d0a9a16a29cac5a3272950062a68500a7ff072c0f253fd8d1e165c3fb53fb8b2e23ba9fac87510fe4fd29fcc32104ed4fde271853d0a2d4fd60f2832704ed4fce3a78800a7e31b04409492b906e24aa9f7c8cb0a0146ee0d091baa7db20ac46f53eb8d4a1a642f053c38b4a4f0a9f4c36310214f9e25b86fca7530d2c3a187f2a1ab235c28b4919a1aa1bf42bb93a912314f9636390ba918f138c29e876b0a02231c40853cf86b24f3a9f1c2f307054f863638812a7bf097414d53dd8c0649129edc84312754f6642887f2a71f16543dc938f0fe54f5e1c193d5a1661fd29e9c583090d4f461ac859b100122061a588810fe54f3e2cd93aea79b18bc0d353cb91ee22b29e4d09b10254f1e0d88faaa78b227449553c38ed620429e0c205277f18140c853bd8c7a1c0284fd09f0fdd4eee31e9086a7731cfc3dc53b787aa17829dac10b05394ece36390d4a70f17249c353b1896e42ea9d7c6a921dd4eb649d88cd0b514eae14786bea1ab435440953a9917a119a9d3c87d043122064408276a74b165439d87f2a7471a3c5a253a18f724e7e4188942a73b210c4a3539b8ef220429ccc12905654e5e1b393958eda20429c9c6230cc14e4631481a6a71f20c449b48d791ae251a9c6c60903194e2e49c88bf08cd4e2610281d50d694e1e2eb86b49e8b01340c54e138bfe06326fdc18d0316171400581a89be73d146fd806900ce37ca6fdcf451c2601946fd4f4580b2016c02e8f44a70b17fc021818ea567107495952238bfa488a9c1c62103354de625b9378a7031c24330537f8bfe197a984c07526114df6135817ea6f7175c3ad537991460eb29aac04d26a948f62fb923ca6ef1c9c134531f8c16014498f512d80f244b29bac83f24d90a560268609052a06429b9c04b07714dc62069244a6df10341dc536d8c0e0efa420c61507de00bc2f58840a6d7171c0ed833ea4db00ac02b926ca6d303f4145811aa6cf148c20691a6a6cb182c0289244908321040475363a1c20eb29b0c51b0b114d7e1ca816a8917085424552818c224a029aec5bb0ac910862fe842112454d6e02791e29247012c4915359893616229abc7d10b7615b29aac5ff26a70a2c0c8534f84de4d3a9a8c5f70759463e30d802b01ca463a9a7c5f502fd4d361f183c6a55717dc955534b8e2a10843305349888619d29a3c6270cc14b3e12e82d490774b3c41d53458096480a9a1c61b00b603a48c7c215011e463c0cd53418fa210ac332533f8c4e1f4499ec4190cc54c8603c932083574cf40d585c50322063c13d81e7044e0cfc15f81a4a67b07cc143818aa67718d40d4533983ce0cfa99bc5090b7615aa99ac3ad21c2191a999c065054a49c2998c3e100ce47c2997c60903214cb601e83e102fe44448e1530da61a240a995c043012d4ca62e2818ea64f17fc0c7532580864b7a991c04304114c8631485ff263f487c0d481912172063a98ec60b03214c6e19a820aa63310b404c53178e2a198298ac60b031d4c4e0fa818ea6230e54125530f8086062a986d10d02fd4c2e0218090a47b00f491e817e8917185c0dc819a890b12142bf848a921317a44849268a61308d48e3529da53a49a2983c37505a94c161358118a4cb019c932510b8c66442a981c7470bc1442e167910a814707c433780a2a4a30dac1cb48c1806e117446048238b5a208c47448c1898a230c46090ed22d64942980c47f077d4bfe12e8296a5fb18cc0d452fb83b2178297cc583094903561a7829881a7110422480bc800b035400280d2a3e318542f491f0a5ef173c35a52f58ce6028e05181daa5e7188c2fc87030cbd4a5e18a9297062d4bc601f92efa482005405e52ed80e20242975c45b22c54ba632584c4a5cf1c2c8bb52e5808247e68fc80909d170e5474552e38882) (q (ReplayFast.packedGroup 6 0x56e670681b31ccd56ae12e94df21721fa4ad554d786be535aadbc041052d2ff65fe8c50ab6b0ce414f55b3868e1fcaad8c799103543f637190fcab5f1aa4a6955ad9d42039476954058eda5012109c213101d56ae12e90b906e61faca8255a98c561e9aa81c3552a060a5aad3c0e51c6d5696a9a8fb6ab47196c21d51cd8f0e4734400558da7fe0d1443a958c990f12dc64355a1aab614baacfc761103556761e68434ab3719cc05246eba18a45021bdc37b0dd608e43198818ab330df4410d3cd1042206236fc6df103d565e353914497fb2eb40cb8bfcab2b0f34253559391320e02ac8c4a7249a0902ac5c6e32b15563e2be85830911563644a8386ab17038ca21558982ee5582ab3c6ef2acd561e3f581d5067d537e1aa81850ea20a6210cd4df0431561641a80f2aaf306143a8829c85630384abc4213864e084c158526784be42d206fc0df24cd560e7e08f63054a40529c7c73b0aa64e3aac0c079035155fe3358206aafb546c88f557b89e21622ab9d573041955e606d8026904306b44108075298155de2b086dcaaeb01e40b35573808e045aab8c6b12a154bee19c832f25f555be19c832f053155b6130872eaad70a6414d804d031d55a642e889aaacf0dec40c956583a2038ca7491010481558e2238674aac3097c013555f8ea21f52aaec355216a433c13085e0aa5b1e5ca964835906a226aaadc5830941556611c955504794bee86792fb067d4c9e0249326a5eb4bd424255578252145aa8dd51b1129555603a921eaaa7196c38e555184c20cfaaa7c3a1074610caaa6c5c90b8a1e8aaa5c261053d5526a81829eaa8f22144315545867e433c0ea85e0a8f70e94a3d554380f22082aa0c089175554fe0488436aa7b24048b59230a6730d5413d9338aa77007409d55398e521782a9bc06b298154d603781a4aa67039c75040a5814a076aa98c183041154be13d833eaa5b1e442f0552b89964052a7dc68f29f554a63c394d4aa4f02cc078552583aa4d22a91c35f10a1544e1a39513071154861a393fb125a24f4191951f913a0e1aa8ec375067d546e1a39510aa33544ca72531380924c4aa8bc93d2a2b2274a725513912a544684e93a4aa1f160c24054118d0a504284cc1d1213154363608218aa170ebc3065509912a42742ca87f4aa0f0bfc1c455058bc253f40d182d2aa070ce410655018e6e23daa7fc209041a074412854fd8f021e2c2f054fb81660792a7cc08101e93ece0cb8fb2a9ef1b5436d85e0a60f097498354f589a61c72a79c0b30d191b761e685328daf1b5c36e85e0a9af0ba41c053b386d24eca9bcc4bd26f152f61ee926291830f7446051398fc644e2a5ac3e1297952c61f394b0a90b185ca4254018b1a5002940c3e725014cb62fb932c92130f9c484529d87e64a728c7c061231d4b2e1fb92caa3e30f848f853e186d24f8295ac441256952ce2d094d6a543184495054758bce52d2a2fc5f52965512e3149474a69b01749a6543b869650ea9a5c59d28954b462fe945e81a7011c06952ab8bfa4d2a420c1bf1081122e02d848a806b00d4955415f82064b4207dc15d01f5027e0af809ea7370d9c9cd54d386ae534aa65c59929954d4601e9350a70701a49c153a98b2a4ea2911c62724454ff61a693fca21714948855371809e4dc29b3c07b26cd23fe31488fe91f7019c47d40ff850a03faa5dc60729754c560289314a58710a496151a780fa469a943c371228e4a1c40e539b8b4a4e6aa78c5a506c61daca1694e4a9df110426684a4a9db166426d85bca9d70d141c046818d121a02a74c37901c6059aa73c5a30b594ad695a8482a9cb0c0c1c44cdb99b61622a71c137255d53862cc84cd0b79537e84d8813101e15e4155888aa9bb1354252857f0b79536e2d694d9a26e2042a6bc539217d53561be881ca9a71d3c3ff54d18dbe0312a67c3472749533637487831031532e22084cd090d532626a85bca35b01d48d654c78d664512a62c6e50bc1530e2679290a4571e0c91554c186fa059aa5fc043282911ee235847b0b1152f630a85e9297a154c8e154bd920245ac15bc53f28e50ad615b832105691b3633486cc81ff03fc9bb523da21a48f2a5dc04f077d4a862f292a0a3d317f48f454b98c4a1f1433152cb836e4b2aa5bc06d223147ae30091eaa96b184c3d58648a96709cc0bf54b180d24a02a57d0ed28d552b62658758a1c717dc87154ab80d6128a8f3c06923cd438e01e90e2926b01a449a54a9807a17dc8b3519b8036466a871c3ad21c6459a8f3c62123cd529e35a80b90d6d52960898a12a603180c0259300a947044c0bf546b8bd20eb2205c40b28d543de87b87f4840301241004415882a1292a50c6c10951527e0269414a93b0144a0a549b83fa11e406054998f320b6aa4bc7110c525202100c6050402063a90dc625243548663e39218a92b1c442fc86b8a68f1c442fc9346a82b07dca0a54778c0e51daa49d0ab22cd524638a934090c321848b3548f818e128aa46c1b1011d522e30d86f907e606cc94e54898c960eb2a43c63107b152162f281b90c8d4cee03e933aa90718ac16d445588aa2152a40c5f90cc151fe3c2852ca8cb173401344238c0601142119464a8fb490c14d411d80820472a3dc3a3094150ee089943aa8f31d1c3975477883e0eda87dd0fb0d6d51d63e6865ea8cf180ca3352158c06) (ReplayFast.packedGroup 6 0xd3c0c0836f15822b5c5a08b3d03960da4b3d94fb2c8e2cec10e887d128a5014aee880f15fa2cc43b0825d2ba553ee0c08ac1069e53eab3dcad715822cf43f2836f018e059cb3d964716765a3c4a288332d221bf425584bd096e2c6c593859d08821d641e69148ad2319dc3449145164d5a3ea0295dd15fa538c598567b967a2b04a7dd59701822c9c0598aa9060a3a9a852c6c706d242949f050a188b64d425adc3690d8e0872492c08916b521de398818115ae53ecb3d8b3f1582072c9fe8b2715822cfc59d868703960d3439887f1127221dc49280a916760dbc1a787e7219e26845608687069a165406294d50d821b943748723214223f42f084ab0c021212b46c4bd01e95a2e31d8700acf70dbc36f94faac1f0c140ac54fb95ae1cc40c094fb167e2b045a0964716760d340e583690d0e1fc4498893910f221dc419821d2b83249407386fca9f72b5c0c08b3f15822d043f0834d03960da4a7d968b1a6b0dbc1a781612cf62aa457e9421032e0bb4b0782171a6a01ac048924310f60ca402195c0ad171cc40c08ac103964ff45938369069a510c360821d10f621f484e89450fe65a262b78812a9f71cc40e593fd164e26844ce836f018e059ca218441099e128c03d94fb167a2aa404483051c6e405492080e71d4d53ee3a8874929ed4ff61a693fd238a53eab43c13702cd5a16318879ead070f54250568193424f1e9e39146acff18cc3cf567d86e20e5ab3dc25d2bee588416a55a386e21b7a70bc4d32b45384630085fb0e2d38167088e05037a385ab3cc4cf094a1b6c2f086970c0e12029b1c46126c559960758ddcac27188cb0956518c661f52a23c8bd109e119c078843f288d246625b83690d8e24629e3c6e52ca13df692684a89ee73dcc7be93c71c4d3dceb3281b9037e3dcab3bc06b00de08dab3ac3390506081a375c7e529aa031431586eaace7246c44c567186da0e5ab37c62b0a6950161b29404acdb0224b1c566ba482599ab34d2df2b9f573c04856679c523eb40d88f7eac670d5413d9632accb381c0d98e0eacc70efc494804b040959861b68243072d597e159965d824253a2afcc355030657e2b2dc2f116e9596631e8b3c989f0bb4627565789be1282b2ac62f0de1594e40f881d0dca54b2b28c6e9289d593e1aa87530d5e1ffab26c6290cbd592e00a81a4ac931aa438c564796761b1c56b4415882a12a2b22c5950fdd53d632d94f4ac870f3c253418182d60dbc0c056418d56133c38d563f89d61dfc3a4956cac7b4facb1dd5630bc157ce96f8cca830306040b54ecf8cee246a0c0c1811d9e57cc183963b0c5e57b2b1dd12d2aaa059ab1ac3e11c9157ce0c082432be557de12e82d09d9f060412181d12bed0606767818102d60c1cb034181830205aaa9bc56d1fdd43760369536830343740c08aa9011257bc7144fa9827a34527d2ce291e0a04f47a541819d9e4374183963515522bf40ee826b0112060456b4e8f82823d2a0c0c1972c723dcc92180992482024477983db1d1e00a40228fa50bee060443288a709ee00d47d4842d1f4d58e60cb8e0eac6f05046f8563583060244aec8aa8ac6707bc19f563183da56b6ad68e289d9f3b3c0b5562f8562059a767d0dd2be539c68c087ee9bb7376c73880eb1d9d58b62bf84a8ac130d54b04562b995e351c0e08d50aaeb01d4aba56299bb6373c0738e22ac4f110425456238b0e12a2b0ec0892c393b267078ec901ca3a3ab0ec3051c39313e1828c4eab730f34250535fab72386a86ed35f21b958260c285fb053144766b78db70382332a86ed61d04ba4374554911d06aa582409991272c45582612e9608ac4b045c14b5623811238dc7338ccb037a0cfc0f38e0cac4318cc03a81a8ac3f4c24a60561dac0e4372ad3d5a71d4d586e32f91772c27189440d55b78c4a1e7aacfc6c12b3d5316a6694c5103d4376b02825d05a204dcadb96131552159c59e855321b9586680f9617ac1606dc0da8e66ac2b0da49e1561384ba0b44adb82d306aa561ca6f96132c2a2684a7e5615a19e0224665561393a62744a7e5605ac0a2b5a140c281067d584625e80f2ac1f0224b01560d919250da5cbc4cb172d5816554960515f956de1aa806d2b6e0242b05cfb71c3606ec7bc560985aa18cc0d4807502cd44761aa911d2b6f060cadb5607834a5084aba5605832e0bb47db5603832e0bb47085601a0363d940a18e5eabff09743c382d2abfb01b409d55fb8c5647d43cf437b86f644b4aaa94c0abf300fc10255f781c608daafac07923bd57ce1aa8396abe3232442c55ef80da573a944c06d25113146037921e97fb2eb45fe8c5105da5696ad28e369da30dbc1cb4e9d9d3a38940728ed0abdb038c8a555eb82160a7aaf4c7610d82203aaf3c37f02d5547ea8f893cabcb0544af1c4f902b1311e27a900697eb2fd40cb8c46abc302240cb95df9c5254d47d655dd8b4a4f82aedc121298157660448e28a16b0de485a55d7848a074487ec37921f942fe29f90be8247048c08780faabab1e34ae9c13705a95746045855102b5546e1a383632a360e1aae7c06b02cd57361bb86deab774f34add55cb8b2e117c3fa52b7904a4adaae4d27d279a43a40d29421288b01e4a2255c780160692ae2c5511cbd570e912852eab83095414b55bfa85643a40d280790a6556f6044808b171956ee8749421094d)))) (q (q (ReplayFast.packedGroup 6 0xbbc4e9966685df2aa431e8099008a3a847f891b5085e167495c423185de0db411181d906ae1f9413f833f03020c1c060914508f2454c926822f0462129a8a9c223072a07640c0828f2cf20d5c3fc82ef06da1f943a9874b0026433cb52823b175705847d247f98302088c18381d9072a0bbc1b6835728aa1fe4400859d28f91fe611183952ad60c340ec8b3b0ea62cf4554863d0ff2274ea258ff08ff30bbc1b6956b04460e5418681d906ae1f94867828d0e961d4c0719669047645dcb528f7313a5088e17790f50ff207640c082ef2ad60db41ab87e504ba0cfc90790cf22a6089c11282232bee0b4cb43812d24a62eac2e885c50c6213c4b1687e52846162422086b89dbb3b7475780e51ca5494e8ac91c4a2a70d5cb384bab86ae004ca278b978536013414c47f9aad60bbc1b681d906ae06048a9833904c21fe440087ff0afe167406091b52d3e038c7be866b24a61bb4aaf86b88ff30bbc1b681d906ae1d3c5d591530ea6098419c87e5219e0604b4d87f9293602a48da844b01c654ac5cb9590a93707643a7969f03b20bbc1b68357072e454c130874f0ea65a6c19c87e5219e0604a4d80e32c51454e0ec83570302454c49687fead6b1e84813569f97563a9a8a9c2ef06da07641ab83970e9e1f9419f8223044a483cab5969b0ff2454ca748441095216242939148ad372eac0ec83570302451406091b51d4d596e01080130175564622084832b220e84b525629ac52564400996a4ac53028405d959100425a92ab5c2ef03b20d5c123959703025426060947da36a3a8263dc3db26a1313e2a8855318f52eaeb2d8c4f17553df67be824096a70904926962683b3076459f49e186e6277e16189de83b307640b549df8452059a0ecc2ef2a120dcc12e81d903020d3c1838247241e46ecb4d89df167a5a7c59d868720420c1455449df85de09741b9920f0302277c59d8687133a2684aea950528fa39a24efc25d06e6483c4f089df16a658a4a82956b05320a6c2ff9243223a399c71b82272d6706dc70d569baca224b2a84d69b02d544ce1a395092d2d1bbe07194e908821bbc89996a9894a589c2659260a76b1cc49da569babaa07641ca82ef01c62bf40c0952b05da2aa2a95ce371db259e404c8ea7236a039ca9555c181122ea27fbc5ff0bf60a725c1c3cd2b850766b5482dd1fee0c1c18481d912325504a898b8283b35aa47fb818105de0dcc71480e329d20764b3495c1255a010c02286bb1d423dfc7ef8ff303be11845e855bd81c65a6a5cbd5bd01122e5a7fbcff702d50766ac590fd01c653a437181d90476482489687190b8a1af2b4dc6e30475507ea0f823a9fef0bbc87a8ff69d4b1a1c7524ff7967e5aa4186969b1fee1cec59e569bad3654747fc51bb826646eab28c6010d6d591e3279650aabf557cb2387dcad6323d4409541783ae505ab57c17502e608e2b2dcc4f2cb5471614b91c5031d5ab630286b6ad535aa40b556ab8ef22052b54c2ef2d4f0d3cb38550584ba1d443a49504a41f1fac90756a58dce1bb42f056a3826604b4013569981c653a4b4c8079046d5a8614c804d22b15a7e0c08ac0aaa31fa4aa8569d808e012414e569b967a2bf43b68b40ad335a6411e5455814202ec00a81d728aa5a6611b862f243d5a4e1ab93f2a36b46d456056898c9613025c1c089170559e6920803f002a02eab14c08916a52dd60448b749bb758a46ed80e501d23a6aaeac0891551222e0cb8afc82bb057412d888aab8302642658feb1da61d6407383d124823a82177c2ef02d60c1c1ca8ad72baa570457e55d585de0c1c1b796071f5957060cb8aa8aa3b1c8c3338754a7331dbc9cc451391ae144aa4fc4ed0b1151c61a28386a7fb1cc40859436a76f12942538447276d27de1ba95d493eb27d44fb8026a5eb16943bc939b0a7e138c09490d4a38b0a5c304829a9d97111c35e46d58882133c25286d52cf13a961a681e5238a1fda718c25d2a39377604c8e30925b0a64302956a923302245d6487783964ff2177c2ef02d521ce080811685df0604439835705de21dc1b8887a90ef21cc43b83571002167459382ef1676162c3ff867715ae2d040c08ac101662462177c87710e60d5c3ff892d10e621dc1ab87ff0d42060456088010b3a2c9c05980c1134226745a08ddd0e0e1c4c3888aa92ad6098412e945115fa3b2c3ea8b3d0eda0bbc7524ecb8afe18c42504ddd90e60d5c7684d35803a045a496d67d0e0e451a439c16b15ae06044968873122f0dc41a7887b849a0e5a439cac1167e2cec343834d03962d041b486c706de21cc10e887b10fa42744a296890fe921ce36387e1069a072c063887321360864aee8afd2d0e2cc2439c68710e6245cae0421986d221e410c492dab460dbc56b8b4106d20d3c59f87e103022b041a681cb10ee51c46ee825d05320a6c4968b27099e0e5c69a8cf328860cfc98a949f25e9377656b8b4106d21f841a681cb15fa2b5c69a8aa901120bb40cb8ddd2a6a3b2aa38c36f069e21dc06381672d260974096829928e20a6ab49cad715fa5a4c554569786c60e1ab4ac3050112056a109c3652136221c109888aad27022417681972b495a3e94884812d03012c050567b869a4e92b23c7a70a4a059a0a8c08902a1574e32d87dc90ef21dc0b554fb84961c6a43bc34f10ee1f94a7d8371219e5a02a7dc8770e9e) (ReplayFast.packedGroup 6 0xdc41a887e721ea20842ee816702060cfc0f692891d92249471445dd81c24c2caec437b8f4a069c1a882bb06e20e5ca6a87c70f921f9c867823f06162aa40c08ef503a2081c102837b067e08dc2ee8f03250e003c35891a09deb0aec062837110423dcc86e91b5013257f404894c11863011493747a582d60e543d24ad7a18a54e42c447a595ae069c15d8c3103e607dc0b5818106e258143ff86090f4a2072618cad7057653540628f1302d60aec55481812c0a3c4408c8c311dea044c5754ef59dea3c3c0d98eeea4df127c24b84329e2749bcb0f4ad795ae05aa606c493228d2dd6357874d0ffd2b5e1ca82bb2a522aa40d382432b320604606811928fa044c56b8de51dea24965ba819712493c461b883532c3617ec2fc87fe8207040c781c72b04d12fd6300875c967723d49cd4a01a73e1eea15dcb41057651f2445c1b91f590aee0b581a711162cecb7087e50fda0d440c08a0117ea07441b68243072e0cfc15d831297eb2aa47818b3d0c7a0e547f8866517ea24943638f111fe92fd61ca8e29085e2fd47f54f0383022aa46188f032cb2407a781cf03124a1b1c8118f11a5e645dc2fd87fe9e0738dc04c842f202a2fd625b8b26940328045fa488b834e0d440c0888b03a20db412196051aba0cfc78182bb2d853c0e12181d106a23bf61b69698911758144458aa903020224779c39506de55ac714966900863dfc139943491172aa4b02830b072a575444595de9ddb06cc72a4bfd86ce5aaa5fac351298e5c4455481810232044c6068ef9071a2ff45fa8de316ea249436381971e064f347794bf5813254d47798bf5096e3bf421796691e02010c0d98eec9403090c55481810232044cb8a8a01072a2b5c6f28b75124a1b1c0cb8f13279a3bd256bd5351dea222e4458ad694030d44b8a87e506d60c2c5008f10ae2b0be45544f11a98e2aa40448113030204646f2809925e239e459384b71e1610b421787db2cd2004c0228f0708c23c4434e86af29f92f767fa86f91fd52ea65d4817b17b9069eaf381a728f9557eaaf9242aad70e54714956b1e095c4ea268800ad2305ec17c8f8a834f2c340d38ac0a81b046474241a796762aa40c0817b034e0d4c9c68f7f24b25a429c6d38d28161ffa0d3caa902f606040d38395281a2cfab48caa9030205ec17c81192d22044c777940b1e215c461a996c186d65b023f8c6870fe15c3e10a8fac839b0d0c13b40ab839a02ac0f242bb857653a2b86c389112a5c2e84e93a8a7e315bc9f85709826e4922b83c13729d15c161a393b080ff04d41eb807eae070d0c1c35701868e1fd2109d09b042615e49cb56ff89d61622b7ec77f2df713ac29656f99c4a389c1f58e20adef1dfc3c493ea821313b4084833b0b1145ee318917aadeb1d843dc56f389a61592b78c4b101e95bbe08994368653072c1a483288fe31cf43f847f786961fda111c22309495bb60a49436add7158426f56e98ed63fe2b73c041086d5b963a19024adc7457c3ae56e186b2531ab6fc3590e8e2002500d0cf06b22802b6ec359067d222616f8888adb7181c3ad56d98c0a1ad2b6bc69d0d5e54b2375c37d0fce433c37590eeadab0b8c15946eb8d3a1baa943d4d50e564a1a396c72d09da09a2b69c6a91daa1ffab4cd6c12d315b4613282d2ad630d8cb5856cf882e024a277c4ef0e5d17762ee802504d15b3600e800f017922063a1859502262202b2fc8872cbd5b2e393875aad571694b55421384ae084ab64c71f092e1c62b63c34b28215b1624b8166ad870dbc1898396ad830c2c1cb56bf807e02f2b5ec5c50de15aee094888284271f8c3b6821285ef0d8c17b8384ad731a9c3fe56b79126426c9e1522b8d5a48aa9a5c3a1074a596c9a546ad8b3a1ab2ad8c7230f3d1ab6356874d0ff94c0e1bb95b0a28b16748a288010d361ab4981569f8c4e1782b4dc56f27c15a3e2ce86a729855a1e2ce86a708825a3a9dcc53d277159c606394e2ac531c8ca26879eab371cfc13b51a9845a093a119c2332b3515ae216856a924f24dc17e892691070d9c3bc91a92735217642e8882a1f7180487d56078e621f52b02c1a71551576e19790fcab4b0b2411b5591840e54ae02492a98bfe0642110c22125515036343940c843f06fc7e841a7834e0dac0c08aeb05f2575471b96690016044c10f549b8d8e408a10fce3724863c5a10dc21f0646086aa2ac5ff04115076099941ca7cb1cc43eb4c3185f20c1461841a7834e2aa298ed4d5018a1d8411695db0565222644488e2834f05ac0d3839328aa3f525fec1d12d31069e55481a702d52f8e0e883792d31069e0d3836d072e090ca2a947d03025754a4d930f1c6d2466028931c834f069c48c8bfc834f2bf49f294552a562f8c39e8ad7032e3edcad2942b034e18a43ea9540aad7490c020955f802e04525f1c18117c6065c04495a4aa574f94a2a9024a7cb2aa49f28afcaa13091cb3853e583024f949c6947d05c2526e560817b1f1551f60c08aeaa8ab0604606c2ed05f23032a25c5fb0ead4f960b5966106de581cb0251b5801e005c0485153896e4f9276ac20b040e274e024932e8ff30124023829685df3a8c71780e51da908c62f5817e844712a41e684de83b319b4254418182d6060411181d9072a0d5c11888010b3a5422118c7f9030255ac111830d03b22cec1ca828d0ea608c459e8aa90c7a)) (q (ReplayFast.packedGroup 6 0x582c72391a707be3942bd1d7a314fe12b454357a3897612d463557a18cb20262a6cc5a329b15e7e7c781bb200d5e7681d84f520e53f1e25c84bf14f53e7e8108f9f035e3f1aae2c78d24992dae80d8f9b0376397a432cf9b0376406a06ac5fd0bf2195432c87bf0f8a03545b594e110c928a60458a28946b053c1fc9006914f051c72892611c0521963e287bf0f8e19642ff86550bf217f406a8b6b0bc621942a781a71469219683f90410e86406c7cd844b007a05fc43288a726a24234aabc0991cbd42361f18bb7828641649308f64975b152c8204b6b96d62e3c5c48685174b41ec82484f521192dae04c8b6b1466022cae24b6b87560b2e2a8904081ab1efc2fc979b0bfa19643e28b9301aa2e742a88a3b0132022c1d58e3c81ab19643df85f90caa17fc3e387c52f3a5e6c5d6858d1726152c5d884b90ec203545db83710f0e08fc5bd8ba50b42138c2d588e711a2555a06ac76129b657fc7cd907f20360d9c5af826f16f62daca7482cb01a95e763e294e0af370d4c3ff57998ab216c2903c58d0b42481ca1b54e784ae5aeaa01c34729ce536c47488f3213a2274ad987ad0709114e2a6873b0b2e1f8427185a12806239c47488c9213a13f43f987ef063e114c42a5797868e1a1c9ea9470af2b1bf441988ecaf270d4cacb57918b4215042d653efa7521d0c9f7576b80ea449ab24d6212ed557fe1b494daaacb0c24aff545f84925922a0bc3792ac92dd61ac8b7489df00e4a2f40dd81ba505a133c26709dd219e0348866918f169446353f586924fd287bc59121ed5db62d1976d0b595e3e291978097d70d8c1b0835f17d55e3671e83f31cb95e2e1a687f2a8cb51b4a32843caf13388c0d88fa6af0f26d439d89aeaf0b469c25357838b0e1292bc0c07b07b15dfe00a800b01755df631a85e0ac7705dcb1d4a6d880229b2bbdca2f060628e2b1dc33904c258eabbcd1010a595dc60df81b11f7d3f76bb88fdd07de0fec7eb57779c560f847164fdd9fba0f8c7f1553daa7a4a82bbad2a123da4d32bb9c7512ee55526aa483b8aee70614306563d8bc20754b1e574fae9a38f4ba78e5caee3389c70f83e11c415dbe2e283d8847708ec0ed54d9a9b216babb6d3c911cd5dae88092af28555da6199832b05315d9e9e681a906ea04cc0b35765a1d2538c8d35763a47612a2bb0c5a306c60d148a8575f8b625d768a68388ae8301d4ba0575b8b0e1282bacc59116415d1e25a84bb162d5cfe0528e30ae57022c0ac4a8194da5cacb9f974694db2a04542909714d95d5e1fd9030aeab4d940fa8484aea7256c2568956ae8b58acba24555976a15545ca575180964912ba6d74d207a0f8c82b574f87c2392aba6c3ef07f640aaba2cd4b195e3544ba28d48ae970d1cb4b57498c0a1af2ba3ca8d095a2a12ba2c05d23e15d0e94290e128d55d06a1092fd259d5c66313961eaab7556c29a561bae32586c518510fa21e0edc89e860705395cfe256909714dd5cf625a84bb0ab231b2b9dc5fb0bfe0a62b95d72b15015ce6027829cae6f168c1b1914eae6b0d8ca8f5733a1ce1fca448c891113555260289548ae631db457d567586aa59d2a6dc5a329b55cbe2ce8480aaf7097c19d82612af55cb60d6852cae5712b454443bb877600442f054618b8a51823fcc7f901795ca62c8858f16595c9e552972581662a62aa2c3552a895196a3283beae47413c83183ef1ca55c8691d84a0ae3f180c1db571d86660cac14f571b88c22f32b0cc345068e2b1ab0bc043251d54be143952ea5c31f9c12e92e09c0b5864b0b971b036606fc702571b9c1206e47ba5719897612b451957178ab2155c5c8554986aa012c02795489fa318443234fab9fa23e8c7d581c11c1d3f467e88e27036e38727e8c1b9036a3f42b8ac3d90ba213c2adac5ff0bf646941048207008e56d2b55c5a702d555868679561067d5a668598388acb317442e28754ac3f15fc250551f868e547cad94851a99e0d1c4284bef897612d45f7561b896a2e22b02c583095157f617f82e914593bfeac28e2502923bfaaeacf491c4a04f477f55c1919a16c2ad3c5590f7556167e78e1d02963be2ab5c557011612ec2025541ab0a0e22a9dc2f114d5533600a953aa45712bcb4548f586c623d49e15143a99a48ac34d9142a4574514915832b10393bbe1ca8eee9e273c4c0b354c7a71a531aa9cd3152816472424254c782f63dfa8dbd1770c4646daa3ec73110010ae60d38a1e846f0cfc15c8236a1b717e486d543586e22072a0dc6090ead4e7e80a8ea701d638da997c44109961202772cee31dca1edc76c52878c121d72789c103067d3c460728eb09deb159c7f74ef386fa54a411f813a989f0fbc93b4c3187b649da492c2c70621040e16581029113569c76c47a586be22222eec04306f74cbc0c886050ffd0aee01f91a0834f05ac2ee81a705761e941b88351018a53541cb8aa903020dec78896c322ae0b1c2b394c12d8a038424f8925087602246278e24924b026461880908bbb0dec3d282bb06e2069c1a8839703025354b6182c7298203842ee930b124a3b262ff961a924b1e9455489252a82506cae049258f4a38a22eec2bb29aa0dc40d383510f4a0dec55481812d860e5c162966705760dc40d383510f4a0dec0c0839701023bcca3e437b8f4a0aec1b881a706a20e5c5548181061608fc1bd82bb29aa) (q (ReplayFast.packedGroup 6 0x185c3244bad87ba116c2f783c700020eb25d4c6f70cd2077c3494ba5851647225bfc3392b492dae1b1859128052d9e3639138946b0d3434390f681ab199406a86250cc127b61ab859b27e5274e216923e908b0a344e947858f0a27b4728483b8f8a02d441d8845009e0114453c8a71cbe05346f848a7829e052479b4865ac1606d40d78e0c908b0f6c3e2886501322112432c7390a9618941ed86610e2a02d43e28785114e27b49308fdf07f221924f6d02f07f24162453c54b0c4a198438a8e28908b21147238e5f07e2396a422c84507fe0fe481d4845a0820fd4833483b8f8a152c05a873910760f6c4228bb71cbd21960a18f64908b0f6c2a587c5016a1ce441d814f114e02d241dc3db248a1e163c28e5f07c641023c2c3df07da391a39cc3db013102d62a587c70c4a1f1480d8785016a20ec71b91e9201e0f9480a87391fa920ee1ed83ed201e498443240b58f0a1f1c2a580b51c6e0114a3140b58f8a1f1c80d88650f0a1f1c05a900f081e498205ac7c722023edc3c287c70c4a20ec05a88b5233102d602e884502c23b647ea92ab202a03a405a8ea713da1e1c7c549ed805e52324f4c1f5262902d6074802b24da02740d88f8b262a52740ee902108be02d2499c14b1e2d21960a28f528f0f07d499347858f7e1f1c4324739885e4c5a356c621232d152ebd082f38bfa1f1417990410f8a0bcc72f87c50f8e196406a82f3211a406a179c0d50bfa1f1c3df8a3505e613d473642f38f8e17f406a8a351c8d0b9e8b583ca8597410483f84fb1e6d06667e984f51f95035606a8659160e066416585fd0bf219643df87c505ce2e4c5ba86ad169e1ce45c442e78f8a1efc3e386590bf217f4165819913da1e14a69854b17260b9c17994d30ec21e343c3825d18ea3214a6f85a505fe0d8c5e7942e8f0b308c5ba86ad1782306c39cc68917490bce62194d31811066616580d50bfa17e42ff86590bc61f1c3df87c516ce2dac4f4819916ca24cc1738c08833327a43e287bf0f8e19642ff85f90bfa03541658b6716d60d1c2f187610f0a0bcc0cc9007204a40847c5836307321ce4342867902da4f8c9a888931142426c41286c5101d1e165b782df200e40847c586850d0e438a0ccc9e905961f1431287bf0f8e19642ff85f90bfa03545b38b6b0bc60bcc7ea9007204a40847c583990e721a1433c816d26a222848b5882517523edc0cc8b7f0a121e125d4d555249a50ac76c900f045648c48114b7f8362188471b92b3201d27a616587c50f7e1f1c32c85ff0bf217f406a8b6716d61d843c6878716fe27a45ca89ed85e6152a4f4c7610f7e1f1c2f186590bfe17e42fe82cb0f8a03545b38b6b0f1a1e1c5bf834706c62ea45c589e913da0bcc9f19007204a40847c588930e721a1433c909b26a2203c45086c510492ea63e287bf0f8e19642ff85f90bfa03541658b6716d62e163b082e096ff30941708c1c96d7304c5bf82f90a952d9e2f18b6716d630cc5bf826b05da24ca5b5cb7f0f1a097462b94df05322f146ee868720f641747cf850d22023daa5b3c26b0bc624cc17482ff0ec22dbc3c6878717160b845ca4933a00e40847c586850d0e00f449947858f0a1e343c38c768f0b30f43c28c4485c30d8c2d2942d2e950b2e06a86550cb22d9c1658b8f05fe3162165c7c50bfa0b2c5b387c70bfe1efc170829d0cb217f45c28b6b07be0fe427a8ba91c9e382cbd281af0f1a493470c4ba9a49601bc0388fbd035e3e425b5cb8516ce0b843e287bf0f8e17fc32a80d50c4a2dac12e829906625da494c8fee96d73e6c5b581af18a23f0a5c2cb670f8a19642a88b85211a397a5c2c65501aa2e145b387c70f7e17fc1709769053a196402082e917520bfc5bb4ba9812e01b403795f696cf1efc3e385fd10cb1f142a5d01b188e4092170c65505c22d9c06a8c150f8a1f1c32c85ff0bfa152c4328c472035219660f82e7181e1e34615853b20823e6c43284fb035e397c79b8fc31743010404a454b8caa19641708c1f16ce035460a87c50f7e30a41738c0f0f1a2f4c61542e18f8a1efc3e386590bfe19542fc85fd01aa2ea463282e1171e316417996e485c31f143df87c70cb217fc32a85f90bfa03545d48c6505c22e143a1854b16ee0b7c614454b8f1a2f4c5d042e1975a1f143df87c70cb217fc32a85f90bfa03545d48c6517921d0c2a582e1186e1e346308bd38a7641fa2a5d01b0a9653846314bc98f8a1efc3e386550bf217f406a86590bfe2ea46328bc905e6406c1ef83f917a630a63df87c720492f4e71b8f8b201e09cc038924b1e2d2eb63e287bf0f8e19642ff86550bf217f406a8ba918ca1d0c7d08bac97931d0c82090050a760bcc1708c610f1a30da5d6c743170a2e641d59041200a14ec16f8ba10f1a2dda5d4d4d316ea1ab43fe859b1752318c62e8c15179231645c283ab02f6152c7c64ba9963a2aac5d482f3185e30a45d64ba997a63e0c2a58ba89f073e2427a8f8097a73ffc7c18c2902f60eac5e94c29875630a25d4cba9185d3776195832d24c2469c1684c6581aa195432c87c70f8a319463f8bb1011a0bfc2a88ddc9f9306bc70a4e219c3e0f7c7104fa1a0fe3e84812904d0a7606bc1d583df19123f24ae2905e81ab1f143df87c70cb217fc2fe80d501322dacbcf84f51cda3e840dd9024af3f5e7c72357a5af4a38340d78e36af4b) (ReplayFast.packedGroup 6 0x1b3c3f3894b1b6e304c06a89d513b6055c4f7ccc118a25d124edc7e70d9e0e6c30e80871296304c06a89da93ab1f9c367839b0c3a021c4a58c1301aa27544edc28b1b7a314498b40d58dea0354503856113e127561e0808712960204ba2873798a236f20abc42d012d001e0438605000e36f437a8db6800f021c304894b0c0a178c30e86cf000e36bc321890122d623ec9188d2302c233b2003c0870fb218244a585e30c3a0e6c3678669000e35e46bf86430e42240c48088f722d605bc4f789d511f648c469c842d1a3a339c8969581045258aa003c669010e1f64304894b0bc618743b084ab07820e6c3678585000e14d409087610fca1f9c39b85610abe1f546408c7f171e31e416e912d101216542d48d451b6e371c47581b909f6216c0ab47378fca281464d8db71b8e1cdc95b494b9b6e1b363d58dc6800f18242f187d9010e1b3c6db86690c3a0e6c3f38643120245ac48788fb2462001c41287211a4a33bc039894b0ee232043668bb3085a084466281a913af06e46a1494b98e251cc2168cc4800f1874321890122d6001c93547d98c3a1d8404383c107361b3c2c28da11aee14b42f4894b0c0a18246d18da70dea19a439087ab0c86240c48088f722d605bc50288fb1a7a1f648968d1e929717a436787eb0fd21f9c0b885e101aa368c6288d4e81ab1bd4334894b141227ec3b58771256d021e06a842b010e35246a784f709ea33ec14a8d5681a3053c6a7408781aa10ac2ff8c51010e1ce40688dbb1af613d46d140d181aa10ac2ff873927c61c548bb865f0c4a0344307964d073619a47c48d7f1aee34e46c085ed02de48a439093ca92bf06d490b47398fd21f943aa40d19afa369427a84f71b7e0a5468540878e721c5462880d508564f8c2ff86cf0fd61fa43f281710ca617848cd8013031e07d44eb89f5010e03444af89db011227324edc7e50d0a02244ed495f92be1a144ad40d18fd61f9c6dc8cdf23be125c3788d4119da0844310809d01ca03424fac7e50fce27e450586851af6368c27b84f51a120a546dd49d792ba02244eb49f388c2336a043c6190d8210ac02e86c7078e22b487680870f7e1a0e7c48d84810f10ac1e085850a5a10ac2c387e5082a13448fb808713fe280c29c8dac810f009400980211aaa36f4341868513e6256c4fa8539010e0eb46bb4d55a7e6273206ad3e30d9e1f943f380d51aba314438a8739225e35545ca8b93171e2e2436393f38d0a479c6a04d558fca02245418a7f14f61a146de4a7d972a2e3c3638b5881ab17fc7c68d550bfe3e349f183c10d9e161438a873901aa137c6e085bb0a5a36942858b8b011229f29f1cccb085e585c1e085ff1f1a588a9c0c6530bc13e3631193808e734cac2c3858118a21e1c24446cf8e721b3c1ed8f8ca657161c2c08483040212024f4c5870b0252744f484868d9f1b3c1ed8c60a0bf1ea43f487e71aee476482f8d80a3b31ea43d887ab1abe3ef46bf46938cd21bd43494c579af631446a44c15854e2de2367c1710fd21fac1d1932b0bc218b430785810b0e45ec9638c1507e60fdc1fd85e907320f6c8ec8cbd197232b46638cc3092a329410a8061195e05bc62b8c51198219a43678911122a23dc4378721033633140db900519614cae60a83f307ee0fec1ed910923b232e2884c6090c0a17a41cc833706761254884805500f601f40388ca9195a32f46608cc5194a185c2498cc30cd208540cf8cc721c60b4461b419f82de1c8415685c310de067a884c6092212010c0268cc509f6329a884c097199530566758c15197e0f6c8ec4ceb82e217fc7274c1587f20fd41d483db1b2a368460a8c47221234848718db5249a34fc156833d066e124c24a8db1048233ac10a808d16ad4426871833706760b6ca74933a988f148c9ae4c1581020f6c19e8337067635946238c1500f644242918db5250618d4a0e84951b6234fc1208ceb036a0a9c10a8b56986f1fa43f38631186d4c9e24a8cee988f311c6b253179a92355c27d8cfaa62b00c497552c78fd61fa41d1977c9217242ca808690a557142c8b7526d8a4a49b2943d4b500ba05240a18d0519ea442c68787b123e149b63f487e70c660b3c3d351978fd21f9c319879ca2eb01349b450e38fd21f9c3e4905ea11b1fa43f396849f7b1fa43f28fbca0bf18c4290879ca09b35fc3d98d769b1f36343d58d8ea00b1fa43f2828d0f9e506a7ffc7e90fca3f4e14692869f7b0a34a0d4c1587b6498460a4fa18fd21f9c3ce879f0a120a8c76c4f9fa2ea316e62082e918b53e463b58dc89f1b4d946178d929f1336b47c1c4f51b8d3b6623e86ac9c9f1fac3f483a32d3d386602481f52361382e1f7805d24c531463898c509bbb1fac2c385811b0235cc1d1917a98ef1f043aa4c7582923422015c02b01d6023a632d0a922d64b1c9054c6388c20eb2630d3651b0931660a18d2298a31fac3f28c5098af1fac3f286f30dea3304628c1f72d59311e0a18d20986f14843d34c338bca1bd43224c2f9b0a0f8c6654c2b9ade1ec46e44c298ac214b260ec7b10f5e358a60dc62d1aa930566c58d7907c632fa609c5e90bce35fa607c45b0bde52242644c09a142116cb444bd386a620025e7c06f265516d62da936097930c34a844a8b89661a1487b4a8795162a443478a8695171a243438a8a978b17a41f091c29783142c30e877a976f))))) (q (q (q (ReplayFast.packedGroup 6 0x37140dc912b1a851cde30487388e1b185404a80070d9e1cdc65981b91a7235243868c511afa35ec950890122d648a49328d812202347239bc737000e1fa43f288f91fa6001c04a873711f2275c33b860518a21f644f7814b19f5275e6ae800713ae27e627a8dba93af001c04a89f909ea275c66249f9800e1c3466586150d9e13d4bba8dbe91f322ac27a8d6a91570a5427b8cfc8e6f001c04a81c119661cdc14a84f7194d1cde65984f51989025600380870d9e010c04a8609052a1ce404d818f0f521cdc47c85e9115633f40db8cf919f6314432681f51a12342c66792a1006e4d8a47cc6cf010e001c02180950c121ce404d87370c2a1ea46af8c57036e34e46a4864d1afa4a84480916b24ca347488092ab1b0122ae04a809b1ade053400347379aca4b7c0a38d20812b001c04380950e6e22ac9928d209157051c6b2473791f6341c99281411a41025600380430d9e185404a8d7f0e6e499496f8d248e6f1b3c459890709ee343447d8d6b036e1edc6a18d5718a219346dd92a11b7d025604a8737115623e447d89d291f3001c367861524ca22cc4838585078214dc090852f0f661fa419b87e706760b443d3862b11f206dc6b48d47254231446b348f9828e34da455c095008622ac96f8d17036e346a455c043000e22ac99288fb09ee33d239bc0951826001c367873709ea13e46c08d1d19fe45d450148aba5be347239bc0070f66185436792651162238427a8d811a721c841568bc0812b01bc98540078d9e001c4fc873701aa02546bb8d631b521ed445581c1036e32f469e8d4f0c663144326820f1b463694a9e8ce89157358c3da8da90bce18549648901215245ac27d8bcf1a0a32f44558d3d22024cc468f48ab80d222ac0ce86ad1a3e0a8c28494b6812b035439b89f90d9e025421688f9199635bc30a92c9120245ac5e78d8491f3025421689f9010e447204ac0d513f2021c6b788f9036e447404a8d4491f3035439b89f91ade1ed46c285bb0bce185439880070d9e1f943f3833b0c922e4c5ca8b8d12021644aff94db22d62d641b389d3179e2dbc0268ccb2376024a386c70d13f51cde00380870fd21f9439b8da11b6636d43048c768e6f1cdc2f48d848e6f27e45028901215245ac6d68a0b1ad635fc5048bcf198a1cdc69288f9140d2f3e30a934c9417001c30487e90fca1d543e08dc893e7161c2c0858518a227ca502cdad0c2a1b3c3f487e51b8e182450286490f521d52502c60913f2001c3f487e5140a31dc6b64a05838206dc5028295012a331c653910b027e32a2504c1c1036e3314503c0951a8527e600389f91b91281698c8cac93ff1fa43f38633058a1e7a4fccdad13f236b480289d293f31f2404386cf0fd21f9c3ec828b1e8a178c2e2860506261e741628509263227e46bc8cbf1b5e34fc01886ad115a354487681f5075a118466e49f9999635140dc8fa093ab27e4323494197261d0c5b248fb80860a2caaf4007810e0f0400386f31282281447d8da113fe10e247dca051282001c379861d010e1b3c802842d1b0a275465f8cc50bd21eac321890122d613ec47d8ca722ea32a24eac0071b0a021c6db805d0c3a1b3c2f4926313a928164a080070de6187404386cf1b5a40145028d7923b2304c321890122d623ec68e8737141232ca502d0050c3a021c3678a050e6e281c2f49175141633144ea890122d62f3a4eac6f30d9e27543214bcf8c3a2822505c5e90de618743d584fb0c8624048b58ca7141351cc284935c940f021c50290051b6613ec8ba8d06940b1d842c283c10a6a4d724f9cda3262627ca4a0c0070de6187404383c10d9e36145028da11ac630742f489410c8634f4480916b11f6347c5038a0903822f3c65e4a099b4230743b087db1721281e9928438940b03546c28007140e17a4379861d0d9e35bc3d889410382190c480916b11f628146654a078de618743679285120245ac47d8a071a361cdc9a68cb0940f1b3c30e86f3250a24048b588fb0bd22504502934d1995281639b80951a2d280e69c8d5f128301a44a049ff808635dc2f4861d0d9e026c6d387ab0c8624048b584fb11f634149b48d1e93f71fac3f3822b2ca927be6608c51195d1cde021842d22c9001e00380871b6e36b46e18d8513aa357439b8dbd0d9e1fac3f389ef0b8a1bc4108822b1a8a479c0dc9319199527be2f486cf13de4c4c671846128d62284876916b120623ec8e18d2713f627fcafa8d4493ff06e4af949fb8fd61fa40098043232227e666589f5837235124f7c029006e063c4edc1f519c527563b0894b200a30aa39bcc511ab9001e06a80070dea055e39b8d5c800f021c00385c501aa36b4367815713aa40144ed8c7d175e10b488e49d5810e1b3c4a58c7d175e10b44ea911c82af021c00385c50ec2055c3ea89d58fb2274e6e38d8509f634523ecc04d26a5055e3d483c1010e001c2e280d51b5a1d8436086370c3a1b3c3f587e5052a40146c28d151ade17a401d864312062404876916b075a23ec2258d270d6a01e46de846119c6274c88e928719950256021842d012903560438db6800f021c3f587e902e21f6400385e1233627546db90050c3a0e6c36787e713b6055c2f280d493b71d846154157a00a0a5404383c102ae5d144f78c5118ea359a0abc01302ad27560b887e90fd6178400981912336187404383c10736) (ReplayFast.packedGroup 6 0x27ca386cd5f1ac622ac6b546838e1a1cc4341470d9b3e055c422848b0c221f64665867d21da19a42f286cf0fca104c36681c11726270c4e395008d9b055c2f286cf1abe00c406a946b1182335233ec6110dea19a42f286cf120624443239485038219f469b448b908a1f6430881570dea19a42f286cf0e1a240c48090ed2152243c6ae8fff0cfa122c6598cc501aa13ec65186cd194d19f691c933a89173ffc87681570bca1b3c33e848b1a72350c06a84fb19a233e4366c1f5174919f60ab8fff0c2219a436793270cfa05bc0dc805b24e20a8c36686110cd21cc439a90e30d051cd639885e50c721cd439088f7138e276420987d28e6b125467846cd82ae17943d486cd1f7a42346c08dc507321cd447b470d82ae179436786430f523ef41d181570d9e1fac2c3858102e21b3447c87b31b9245ec87189ff1a7a5214386905e91f333146e2948513fe350a366c7a91f7a1b32422c7d90c22055c37a85e5000e1b3c6b98d4b196e23e442290ed120652143218d3b0f5227fc7de8d8e908b1b3c06a8cd703ea21148e48d8d051613ec68048f98062184437a85e50d9e35840e09285120643b406a946b19ae230622581f501811f660038d93008601c4b67470d997a104c884467d892a339214ac7eb0fca5d2204ac09516a226f433e8824812b19fc34789cb1049001e3ec800707821fac2c387e71212025431182950de219e607184a2852b1c2c6ae40959b0a0a5422d845d012a36bc1008cdc812b23044848d85052a116c22e8095000e4cac1e085870e7219e46d78cdf1a8207d498981b7239218246b3828b13a50a564848d85000e4cac14a870d1aa225046d785ef0d9e27ec69f88f91c32275466e470d852a001c99583c10d9e1c3463584370086248447d470d92120a5446089fb000e4cac4a080950782161c37d8d410372330438684a29183001c4eb8908852b2424003932b11820a54100873919ba280c4e68ccc93af0f042c384a3139b4c2469980950372273214ac8c112120254003932b0782161c38f867913ae280c14a8e1919a206e43868ca2852b339466681b9052a3292501c3c10b0e523a4ebc3c10b0e337402481f52362128a460c6f31212361400383c10d9e161c4eb8679118236bc69f89ef8bde275645180d49183161c1e08007121219e46c288c124d243b44818d850bd218543678cf30e1a27524ebc00726561ce46ae49cd8e1a32ba460c06301ce23024a0c7eb0fca5b62484c3c1000e5d6a47dc00711f30f042c384a2898b117c07384c48e731fac3f2860503ee1af2386c043124119e698484a2812b3614003932b07361b3c3f587e90fca1f9c0b8809500761c342f787390bfe1f6422d8b89173a27344e58b9f075a1784450860f0ca6188c312865117362e6437b86791b821d8c41247d9800e367a39cc70d012a00ec00386cf0fb2182447c873909f6366a39cd2eb21c21ce247cc4fb1b651f6638685ef012a00ec003932b07361b3c3f587e90fca1f9c0b888f90fb2365422d8b9d139a272c5cf83ad173219e42f088a10dee183c8548db1104a46443158d3f1b6a1dcc90547d991f21c34003932b0fb2116c37d8b988fb3185438685ef012a00ec003932b07361b3c3f587e90fca1f9c0b888fb26261f6466c86f508c203546cc8b9d139a272c5cf88a121da19e42f08903104a18ac5e287631b3923ee0038d4c91f31c3433b80950076001c36786f311f21f64989871e91f31bcc38685ef012a00ec003932b07821b3c3f481711b2a116c5c489cd075a10dc4528043110a063c0ee923529ee36c23ecc5ef0c2a191c48190ed25d6035466c470d800e367c04a800726561b3c0b887d90e1a182439b87a911f213dc3f587e90fca368c6d086b50c9e196c4e485e091f3161c2c0858509ee24246d1820119b51c3604a800726561c323ecc095000e4cac3ec870d8e1a1174552470d89f61c323ecc7e90fca18243aa87a90f9636dc4848dbd0402338a39cc6150df64a12386cdbb0402338204ac007012a367a14ac1f52395035601b8c62812b345404a845b08ba035402685ff052a08049898d52852b337ca0a8cd281ab117422d829501aa1c3404c873919aa338466e8ca30f6a0174a5e8bc48e7308046b38cc102864804691470d809a001c1e091f9086d0ade9208cde81ab0a5400383c10d9e1f943ec828b0c0a36ec06a8940812b3454003932b07821b3c5c4809526aa035647d8436812b3454003932b139a1f945ce86cf171201341e087eb0fd205c404a873b1736035421b85ff270103562c394ab0121025668a800726561f9436782950fd602546d9861501aa36ec10086050d6a3384379929c81ab17a430a86fb0c8e240c48090ed22d62eb204acd6b139a1fac3f48337067605c42ff85e10c5218941698d431b8a0a9c5b840878cb6553a003c6cf000e021c06a8615012a0a5439b87a9056e456c27b890122d6499467a870d1a1e44048cc8cf88e1b185495542b7812a001c14a8cff056e050468e42b7812a001c14a8cff264a052c659409581aa185404380070a6e1b3c6098095209a1924480916b24ca347499282b71965025600380d5010e52d404a84f509ee331447d8d0c812b03540438007296a185436784f51ad633143db932522b63494480916b24c9021e0438db7012a001c29b83c10fd21f9c2c2870d0f521ecc3d78737198a)) (q (ReplayFast.packedGroup 6 0x282e4d483a111f240ea321c3db07420e8c81786f309b2196c82386150c8624048b0916b02c20f1c0338f589183009400981170a6e162c1d183a10be626d4bc3873b09f63ca42db859f141626841ed8561133616842d688eb10b62e3437984d90cb610dc79e80810c2a190c4608152971b26a426588f91e652d461b4976c94170e8c794801b0026262c1f180931be1282686283a11b0a009400984fb022e3452503c36329b528161ed83a31b260e8400d8013012630ba501c4f51b5927f6b8588e893f70ddcab249f9896a16ba4f9c121027a059c06380ee93d344dc2d449db89ee3d024ecc3a5074250c24e9c3a30036004c1d089d309a21cd24ebc59b0fca43124eac2432199274e3c2898a939b1d743ee49cb86da46124e3c59b0b791e1600983db0036024c3c249c387c23f6a4ded5c1127525067ed83e31fc1247eba683ed08060fe4816490f87be0fac71f478587420e8c3c2490987ee393247dc36b072e5c441a789b5275225da47cc4bf12a11cce4be8025003604ec0b1823f13760d9c0b0858b07460e9447c854f0e6523e629b94a12ed91cce2c583a3004a006c1d3813b12fa14b4399876113760d9ca6d48c180ce47ba455c59928a52296855934e91470f8c72d486187f658d2422c3dd1ca11f661fa83e9205d1d1647485b08e730d3c5e447378b7616dc6cf90c48e6b024421a473387460e9ca3f470d84ae5b52367c5770b5d1b362ac854313f91a463f390c48d0710bc38a8664857f0afc949467d8cd619bc11e45cf8b8a173c35c45e59a6a48ba2e0c05d005e2182286c5eb0c8d13161a686870b221fd2245c3dd1146428215bc66b2d7a1ad214ac58d0b5901462cd8bd2800f4c7c001c00700a2000c49489e91a99055e3c4852c81a314346934051800601443059116800f12ac00180071ab9025625a8c8c800f27a4494400381a212ac0ab8095267601f42e0815719d635440b88157012a4b1c30485e3249a001c675800301020344255932b0d9e1bec6a4845b262a43b44818d57052a58ac1628d590c261eac3214295971216fca3a843d0f6a35648718d46812b055c6758db71b0a1b3c001800701a21bec98a90ed120652146a2400782ae33ac1d1800301a212ac99586cf0fd61fa40b88007012a35ec6d7803108ba337c02482951b7218b42f086091b760adc6a086170372016c6a98e1903ea33b40c580e9011e20fc48384fb259234241458d66856f02540ab82951b7201f48ef8d52852b02546a9809501a2055c14a8d4126761b0425584c4852b025406880071af6117466f815719d636bc001803109564cac36781b9268633b470c8d52812b001c06884ab2656080439c809508ba334a04ac0d109564cac15b400781a212ac995867d02ae33ac06884ab2656122c00180310102055c67580d10956025421e932b0d9e1f9c2f49163114243b48548903000e2e7c14a89410d221bcc7e842958bd2001c0ab80030d9e0a546a0861700b62edc93882a30eda30dc84742958bd2001c0ab80030d9e05c496386091b7651d484790e324da31646b3400782ae000c06884ab26561b3c00381c103721ce46b38d411ffe438c03e91df1b76423c6dc86130f561be4321409582ae33ac00180d109564cac36785871712001c39c8daf0372350499d807d23be08a4252400782ae33ac00181711aa2354c0dc8605258e34ca001c007000633ac04a4003800e000c04accb70086024406884ab0b0e52aa001c0d109564cac00185e5012a330439c8cae812b0a5434180950d22368c0b887e90fd60e8c6dc862d0bc218244fc469187460344255932b0fd61fa40b886050e72306c2f0468387461fac3f481711af635f4302862d0bc10a5606884ab26560a5433ecd7b056f1ce46a442958d9e184406886f90bd2025414a8643120643b4934807109564cac15b82010e72334a14ac3a301a212ac99587e902e21ea439b867d0f661ebc6dd8dc512820a5431893ea8cfb0e8c3f585870b0205c46d18da70c0a1eac8bd8da8812b01c402180948bcb000c06884ab2656122e6d787391aa1000e24580028b83477c262c2292f05025620d80968007131433b83a301a212ac99586cf0fd61fa40b88cbf198632cc2f286fb0c5a0e6422d85e10c12331433e869119461b3496a8903120243b448f92eb09f6000c653890b0b821a0c6568caf03ea4724135828b0e8a32c40db80948d9b32fc30b8613195a331c03e91df242658ac38f8b988d231bec2f2926921da240c3218617195a1a0e03e91df195d19f63d587b30f6a331c65e90e31961131606886cf0cd21bdc2458cbf19661794308845b195e19f4651929d24d2228445290ed110a2314481869125aa13146528683195a08a499d468399660e640b781b7104a32c43998fff1989131637b84c48cfb034436084ab26563864bc1448b80864bb2068c15701a233ac6db40d181a2055e0038d9281a303446cf80d58926370a068cd9f02ae179431c86cf0cd218443ec8845091603546a48caf1a8e58ac1cc867d0286346406887e70826148c5ca89c324c22e2c47b87711ab103566cf848b108a1f6430881570dea179436787e5199619f487686830e1a104c36681c11726318401880d528d61a3c4ed8b4e8e1b055c2f280070d9e05c438681c10c8e240485487351afe18249638ddd12be34e239ac6cf006251ac0a78da70c12) (q (ReplayFast.packedGroup 6 0x1c3c3ff49558e465b424a9c95312aa3abc22d8ea892ab117c230903092a74194759845d207d25460b685f7007a4fb2463c76b27d10e8639d8595118d004e00983a1134123e625f975e804b2274505402186c6168c2c889f08027169c0b58021228e009400983a119622682012c9bb002626a401288f90d8e25c247cc025074226842c6895491570224079478586d6254a33cc3072241174e2d193e0804b009401095ec8b9712fc1d2c36916cd0e8e769970f1fe9064e1b6824321b1006e2a69096802700941a882491da2006c00980910ba600941a8819304925b041d190ff29a2172c18681912cce0b7400d8013012227744e089bf29ce273c1d2867913ae27221d2c56118c10e8e01283512d8200842e9836d03a255620c9c3a1032631644c5435d8b4627e20c9c02107460e9426984a0812f27a49ca402592a225ac04b80252f26264c05983a1134253444dd85a318e222ac25589650a9e1a3442985aa804b0e844d0858d0b960094009835d032604544bb8965022631dc778435d80420d7406289ba86bb0d741d089a10a9e1e121aec09729a60d74b494785804a004c08b83a11342025c1a989af212e25f4183825d238913662a785b0812f22ac25583a11342025c4da896b1352131451a893b0b4623344dd979911f226ba04bc3a11342534445584ab1376168c4b589b50b220d342d788e9213a4fec3f9899309b2262c04b878492a70c1c9674679939219e44a949d78fa21e124e9c5912f15266e9af81b1037e3f124c1c65b0fb5206e1b8881a92b7031ca2448ab874600841d284a08e6f20bc3fa4735867a28122ecc3e7080238e21d0c0210bb251ea061d7891f29021e2ca84e302264fba010c087134200842cc80c309b622ac35583a1074a596c24140218042264a2ecc5bb13a5008639b8735010e26844e980c3002600842db80bd12a21764124895a8bb326d42ec85cb0d7a25ac34780b319be431239ac7351305256e8628331067a000c10247b1886215a239ac73519011cde04389d713411cd639a8951010e26844e989930962262c2ae8563133653c44d74735810e268439b89d2810f1ec439a8c81010e1b046388955a2720da44b847358d82320465e80c3010e256c371895506d2163c4ec976d13ce0e8c00d8013074214dc39a4cbd896a021c4c949e7aea612d425d89e6914740ec45190549903030ca6889ba97930d3c5e449d9818653444dd86c1010e12ac0618c7122720da4371897091f70d9c89c47b18dc6030a3d5c17b1d1119e61d183a10cf1021e0618c81018653444dd85a3010e1b044da8591227216bc18c836306d20d9c474898312e225f484e82470fe65e1c18588fa8cf3022c1d3ce47074e3942043c3a5074212ac33c8481018653444dd858b0956030c36087b112a212ec4c580870dc614dc3d547b18b16030c36089af0a9a1b8c3d5cb5112e119e625580c313b219dc35580c329a21b044dd89b512d6168c2c8834d0dc61fd44b8893106d24f22061c67901851a4634887ab21121eb480f47ab8f561ed48134691a04a42443d89086874f0f84733435d8bb2172c65e86b8818705ac0618371074e268447c881d0ada159c29296c50ba6172c1d1801b00260e841ae467981860e9c2db8690818717642e986f1018619e25d2d7950b612816001820693b740ec82a83e120d91ccea1f943c86bb197ca9f40c3874e16ec1d380c313b60f6c4d084ab0a6e1b042d888e7213626ec2d1881306ba5b1486285650ada04dc39949db93160e9c36084cb085a12ac0108013017a264c29b89a10b6223b441983a1135225444b28089174a1bf248dc6850df9030e2e985d90de20e9c0b589a10fca14dc2ec85cb140a262c26586b50d9a030a1d3c3a70f0a246c265898a9237274c4d089db11f20e9c25586c100260e8401080bd135226bc4c985592f32410475a88ed08c2246a4edc3a70956274c36084df1376274c4d08c710036004c2d185af11da20cc048946d0c721bfc4d4495789ea276a366c003067a0cc41218206874f0e8c1d383a5094605842978cc113a626841d086cd198610d44ab90669987006c00980909983274c4d085d90ba623e4378867987460e9433c49cb8486272a65ec59d0d6d23e6a68837d2d5654a48a3823f004a006c77989a9133625f447c81292d8a3d8a63ac347282127c61a3914e92bb0d3c63a495792ae257425d89f092af12fc25c8956996323e44d44ca9af4612cc7e34ca787de38ea652c7c529a931661ed8c58994745341c24c81adc24d2a63fc35921dd31f61bf96aa98f30df411f4c7782f625aa63ac30d072d31c62c7899298d70d6435487fe98c70d649d749d98b3a2762630c65b28d931662b6878498af056c42d88970709314617a970c983b0e547034c1b8ec24b3a609c6a928452f4e9e287bc85ef0d8c17b4bcf8f961f3c7194bc9860e49425c6c34f17192f163a7835705352f06bbb83ef07f63fea5d6c73b17590bde1a196b705ed2eb61a393d8974b37542308e469737065c0448e1a971b0974183829a8187264c4da85d90b96004c1d0802101861af44b593fb0d1e24ec8248eb9119a11742d84a0b868e535a504c25d060e0dac16848c18cb61c7a321c63d2b4d025e50488c10c86262c00d80130742025c4b2808d1c8d190e1d085b70b3e26d4bc389a10e761d043218a0b085a2544723808912c9) (ReplayFast.packedGroup 6 0x338c0018d311b0a17dc01e81391b921fac2c385810fca112c240935103fa4d1c8768db71206184c99a94750de659446e343bb9b3e36142c38581015203ac22e848314f50a966c282a51b6e0fec15442a59b0a08c46d68055054a332c1fa93571b3d0a963138d85046236b4038924b23ba345427d8dc6846304e46e483370676161429b82311b0a0a9469385310a1e469c6a282db055a30f41fb83f91b6e4acc66542a58462361415283f90553026466542a5802604e46e48231054a36dc31387eb0fd20aa44e285e0855336142fd8f82854b000c6988d8500aa1fa43f286130f5e0fdc27a84f722b6371c68a8903051e03f491e804717ea1222118c139046218d43138db7054a0aa42018ccb059f01148b242a9827208c431a862705520a966e48db70f5e351429b833706761614693853105b6143c1568c4d02821ed43e942318a6e04e46e480031a6216141188db70bd60a94a34890121520b3c693853123a6469c6a242cf827208c415282a98552332c0018d311b9236dc2f5946912064434017817f04d6052c68a804f23650aa603d925a854b04e46e482311b6e1ebc309853700aa161420183fd1996367c0388493084612541ec8dc31b7a33cc2988c3321d624046a290a9042a01840cd4231802614dc3f587e90bfa17841dd94e1138a155c4e8413980aa0b7487181391b6e02d411882a51b5a154c5c842a5a4c2349c02a90e31b5a26bc0a08d148463015409c8db721c636b431882310fd61fa4038919b199617f41fc8d848463004c02a82dd027236dc05a90e31b5a18c43f587e90462332c1fc83ff1b0a367c2fe865d099e0eea118c05505ba04e46db80b521c636b4318921d23b6492c4ab8d8482734984693805521c636b40018d310272332c9088d450366185c032823107fa0fdc6cf8d850926108c24a8dc31b7a33cc33486f5042a4972118d2611a4e015409c8ccb2422351403280031a6206cc03885eb04622edc0ce89030546443484687c31b8e13bc4e7423180aa498469390e31b5a1f943d487b31b8e05049d58d1482734984693805521c605146d640559ade0264665813904620aa46db8055054a364c93089f0854b000c69885eb037600bc1f791c3029e240c6d6910d054901560018d31055236dc2f58139046201546b78099199606ec6e48613059e1eb46c983ef2386050c0a489011a4e34548b580fd252a51ca167c2a91b920b3c3ea8db71ade000c6988099199606ec6a2895f137621a41fd910d1b0a45743dad35b1a291eb61548dc9059e1f6c09c863521d25e3ca7442cf855236dc09c82310132332c6b780031a620b3c6c9924d046235bc0018d31199606ec60a8d44859f17ac0dd802f07de470c62082e326190aa66b7809919960aa40a78dac855304e41548dc90f8a2762154c13900aa35bc0018d310132332c0dd802f05521f2c6e3934f10be42a44af8d450c52487a154c0131ade279c09c82310132000c3f587e906620cec4ee8299184230444f182a70552351469386292f1e17846c985fd185d08c66b787a9046227646e487ad13ba371a118c7a91ade1f943f38db70f6a30aca8e8dc6827304e41188d930c6a02646658d6f0286053c693978f1b5908c6009813902e61fac3f482311b6e18a43e085e0846335bc04c8ccb046227c2152c9d702fd08c60018d310bd6026466583ef027235bc0dd802f059e30ac8e1814912063454886930502fd04e61518d6f000634c404c8ccb037600bc19b87e70676351416982d124c2364c9058869221a4d3c0a78dc71b5a275c292817f24aa17ac6db40559ade000c6988099199606ec01783370fce0cec02a82a3054a27a46a282d1027201ec6c9920b10d244349a7814f1b8e36b492a89d7046236da4f4c3372ae91f066b780031a62026466581bb06620cec2fd85fd2e76371c617826f16c90a9619b833b05a601e416a40559ade0264665805500f227c202ac01300aa00646b787eb0b0e16046a289e91b921f046c9807b186e42348bd8d271b5a152c3ee8607054a36dc9658d848f83351431089e91b9235bc0018d310132332c0dd802f0fd21f9c0a78dad0f82371c9a7885f21524e0c9998d2700e6149467987a7042a18ac6e147c18fca1f9c3e0951c93d3351402a8d6f000634c404c8ccb037600bc153919d10d244349a78dc713f201ec6c989e924ed27e66b78099199627c60a18d2693d342b461749dd8fd21f944ee49e7800634c43f487e504d609bc6e387cb289527762fd875493b31fa43f395b693af000c69887e504d609bc6e387c10d7d273e9258d149393004c0b987eb0fd20fac1ef8db71b0a18a42fe85e08843000c69883e507d60f7c6cf8db71b0a10842118ce302fa36f24e0c62b0fd21f9c86b87a70a120f241f5883b1b6d26fe2e2879c93770cdc19d876105a645a24d7c0031a6226ec6b781bb035e26ba4ddc013000634c43f587e91aba026466581bf036236dc6a291f702e618a4a4b8cf30bc2476c2fe8dc71b0a26d4a488a02936b36146de85870b02367c24080e907ea116c53d49af99962e846a249a9800634c4a4880991b6e06fc66544899b0a36f40018d31067a161c198858119c6083424481df2e3526860ef8bcc93271cfc39d8c22931712fc8a8497d86720cbc14b49778cca1894179866092e325c417e82f5170d25c65b1830316d125ae0898a9c92cb)))) (q (q (ReplayFast.packedGroup 6 0x50469340d19b5a01646db85fd0072364c1f6917d1995023e02c8db70072364c02a8585011e03443e387d101aa14b46d6819d07da0f7c66582cf1b09034604780591b6e00e46c980550fce161406880fd033636b41f683e51996367c961921b0cca2ed42aa84db0a5a151464b419b80b236dc02a80391b26023c07e85fd0fce161495e8dc90336349c29a8511174d03f66c283dd07be367c2118dac81a3023c02c8db70072364c02a858501fa18944ec80d1058e14bc968823081fb023c02c8db70072364c02a858501fa14b429a819b04630a84617419ba51a332c1f484231b3d04e6173885e81fb372409c808f0072364c0cd80fd033b349c6e48337067627246a282db055a2dca0cdc139011e01646db80391b2601549048d4517461db49058869221a15a46d683ed0842332a09cc0591b6e00e46c9850901a2372428580fd8ad236b2068c7e90fce18943ce408f80b236dc01c8d9300aa1f9c068850901aa023c6a29197172a3e445c840d58f8e1f446e4850b1b59023e00980591b6e03546e1862301a2142401c8d9300aa000c69887eb0fd21f943f389c517262e548ed85e11b8e178c2fe8d85011e21a490582a30ef21e9c6e440d580b236dc01c8d930d82357409c91e681a301646db80391b2601545c580d11b86186406a88b510de03f46a280690336357409cc2110b0e1f9c53e8715094103f62c292090a6a14bc3e489fe81ab1ab41e48d4500ce482469340d180262e2c02c8db70072364c02a80031a621fac3f487e50b0a188c4e28b9323b617846e385e30bfa361427d8d15011e22b43568d4524122e8429a82f313fd023e01e910d0e8605fa02cc0391b26000c69885eb011e36b41f580d11b92142c3d780590785034602a80031a6203440d981bf1a8a484466540d18272370c01c8d93011e36b41f580550fce03f44ff8d451f42171406a87a105460b1c0688ed881ab00e46c981391b86023c6d683eb000634c430a85850a1214bc356913f01aa00bc66540fd87d618540018d310bd61ea43e186491b8e240c480910d22d613bc93292311a2a349c67980fd058e01cc433813b1a8a14249089473199504e601c8d93011e36b41f5861500aa000c69887e90fce161409c8d450c5e067489582c524221f0c3d38ccb1b8e14240df947323da24720cec0130fd21fac01c8d93011e36b409c8d4523220fac31c85851b9214b428587af18e61f4c3038d8509ee34544d78b8a82730fac0018d310bd606cc03481391b9251a48f691fe827301a40018d3103660fac30a85eb0c563e843d48bb7033a2404151916b1381023e1548055011e1f244ff8d4500b200e46c98615000634c42f5802f07de3e842e2862b1b8652c46cf80d5266e51ca06ac0031a621fac3f288ad1166443448388f10a1a077437986f50d6e36f2047c0590072364c2c28dc90132332c1f7808f1a4e14d42888b8a811f00e46c9809919960fbc0018d31005e372402c86150bd618e41cd816d0fca1f9c0478d451c16470c3d4894b02720a8c06a920b1db236f4434886f0ed61d9488685c3190a19fc47841398072364c1f780031a6200bc30a85eb0fce04e4152876f046251cc8b69166854b3b643b58c448463077431c894b0f520fbc0018d31005e18542f5839b02da1f943b7876728e622b4459910d11ee241c0bf867f0a1a09ac6de86f321f504e63f287e7190a1db462140d58fd21f943008754811f000c69885eb0072364c02a87e705860fbc30a8b9516de1de43b691f328e501660018d31037e0aa201cc055000634c42c38585027200e402c8db7036606fc6ae8d45199619348d390eb0c6a083c29889a90949016601c89af1a2a015431391db1b8e016427d8d8480b334546e392d109f236b201cc055046236b402c80391b6e189c968403980b2023c01c8d9f080221ac665403980aa08c46d68059000634c42f580d51a2a00e4886890310c6221409c8dc90926370c1dd8473054a338a1ddc613000634c42f586390fd61f94a3b894b0c8a30cc37992d91b790a960018d310bd6112c2388dbd03be1a4a06ac0031a6217ac02c82311b5a161c2c093710c0644f46de844b054a338c24381df02fa218c442869301a90a9602c913d011e11cc6cf8401199601c491f408f800634c42f58059046236b409c8dc900aa161c2c0808f054a349c1dd80391a2a4dc4301913d090e47ec91f8ccb023200bc9be43bb90be4434854890323a651d46a28dc702e6181c9634039800634c401c87e90fca05fc277826b1b8e1f3c8df42a5846236b402c81391b9201540018d312f1e148c2e2927326e2371c68a9475222213ba047c0991996023c6938fa900b204e46e4935b1b8e44f4a3a849508e6241c679937519c5023e02c82311b5a5e3c9b384930b8a351424a8dc3124633cc8c78ce280b308c46d681391b9201546c282a50132332c1dd84231b6e01646238d2680b3116430980031a6217dc01e80590b76023c09e8d150ada1ea4324890321da44341d694a902fe02cc0ee826b215e338a22cc613000634c42fb803d0fca20f441f910d120e05fca3a864904d6371c3d486be884752446ae43bb9aba367c04c8ccb054a361409c8dc919421fac3ef87e50fce0eec6718b93172a108c5c4845908b611346de81fd0d7a1aec5a786010e0e4fec6e38dc312762024279884288470a9404c8ccb0776) (q (ReplayFast.packedGroup 6 0x58ca4d2c003267113d618484f48357000c0d5499d800654ba03fc0e100fd1bae1ac86ea8a1f0ddc28744f9867a13e24cbc78f1039263e1a9837110d1262e132872e92f312ec25f8b8e90d321a48a3423f86e208fa4b9cca30b5925b63f296dc92cf4a0c3ac42df85be095c0e6494d86120a62459c5a327651b761a1898a8b9b160c24c852c82eb05d42e6816a8bbf157436e45d5879a22ca0bac1750b9a25fa0bac9630bbe05cc008801902e205d47db8f8b0362024471b41758baa0dfc0ba87e5062e176c18a46b78122599a2efc5d513e1176e1ab8e308bab27b454345cd8fca2e1a26cc08b080d0e0e14f87cf052d008e29f8952803f007c4db8363004626ac1818c2e803f53444a6837d004626ac3f384d913620c0c1a385db0baa173400885df02ee007c4d2896700261adc1c18895213a50444c780bb2995259e4a689b1004625cc4ff94cf1355253601189ab13620c0c1a3836112da1b844d28389112a4274a0886ef131d13664d8802313560c0c4ce859109b2265cbae979089b326c401189ab133a15645b589b709b230f44bc44d9804626ac1818bb6804726c40b9894d004626944b3899d09b223cc44e8a0b07125d2c4bc82f5136e27ec4b949679362008c501894d0bb61734008801f150e27e41aa89670d6e02eca9094cb131d280e4a689a5068e0dfc2ea85cd05ba0e2444a889b213a2334a08898f09b22674543859912c6022450186610fa224fa501c011003202440b9817702e23dcc1298251216a32fc6558987836632b226cc4bf09b1008e501837f130e004400c8023003e05ac2b184dd29da0244a324987929a05cc008801902e2261c049808b26be258a501ca03002200643e8865b130e024c4b1808d129a0dfc0b594ed131e12c471487151cb5280e00880191406196c4c3809312c6023417f8e369407004400c8091140531361a395230fe5311e8739790988b397c7b2813d1e6d310e44d8c41919a2fd261ec37502e605dc09b9498986f1674b5c4c338a9a0a52617c851136130ae2d1881298471f8c0e586c7043130863e494d4982b168c5fac54f05292f363dc93c507112ede4d8835f10a12e9e2cd94c897470e149e287ba97430d3454543a38d820e8a5c8c8130dee16ba5c5cf7b1c3a06c47d14b8786de0d4c8674b73a2265d8a5a7c4dd2aa52a1e54385cd0022008c2ef875d02362d3c4d88973002200643a1894d0122258c0448dee96df0d8c5b4c9ff27512d3e0898972950f2a1c0088023023625cc2b1855f0b9a004492280190baa0f6404985bb0226261c5a78b691e460fd478c4b6987c60fa478d4b4f9bd2379c1ee8dea950f008c008811512e6044c79b859b0aa224fc4c34a7b89c213fa522c4d70b7928166b790ce940705cc0b88e0512c527fe49e889d2e0527e6008802302ee05c4b1249f1860626aa4f5c695103e0cac19a90ef0afe19d24f4c0b3159101ce039807b22c1279e5438a45148e1a1452549e38b222d124eec9dd1bfa3d3c0a48ee893bb27746f581431e15277609f813d1c5d276607988530b5d275e4878e38817b08f4b5780de802b005400580bc93a30f34a5649cf90a603ca4e4c5430b5921a6434881c938b168414a49c18e7e14023cac4ed025e14c23c7c7950f1e0b124ddc34727aa0e1a4dac5a30b1a20bc9d449af879a14ba4d4d2790a01257e1b1970292af1104b544835906a03d24a5c59b127f13442de492386ae200248ec3cd0945241e2cd881d10d2207a480c6e90dca0b12015c3f5005507fe01781b100b6524c93841ef83de07fc19f48f78c4a1cac16248b3a44a473a442c3e70982461c935487d86b25b7c5ba90ef0d3a0b12434c62b21de19ac16748678cd618b416248638ac6196c3e9483f8d8253ba41ed0b314150a9e80d9081054e3f0a19dc33b0fca0cc400182970eb91e763d192e10f39200e0259301077e181c4024013802655123efc0132c791f06009963a8f6b004cac447af802655823d6c01322851d9e00996d68ecb004cb51473780265bda36bc01322891b5600995048d2f004cb52469380261b5232ec013276d192600994f68bc3004ca624555802658ba2a2c013278d143e00996528563004c15840df8026037a286c0132ab913e600992fa89eb004cad544ef802654b2244c01328dd120600993ea88e7004c36b4459802653f2211c01328b1108600994508793004c34b43bb8026513a179c013233d0b9e0098802859f004c8a042c580261782013c013004d05fe30b805b0bd606ec017817f24e20bc4171930d176d05fe30b85eb037600bc43490a9221a24040bf82fd0c910aa60fe91b0854b0d8443e959284e303a449f426f861244820c8c043032109b6310806926f252f428642318b22168ca6d85ad06325cca0cec5910b461cda0cdc1610a6903f62ca93ee81ab01141dc40d18b2a5cd2047c04f240500d600180351a5634bc1388cf6806b09b4137827319f900ae01a918b005501662e281a880ab000c6998d29036232ba01cc08f00aa36b44d78d15007213dc6c240558072023c02c8db700aa000c69887d10132332c0d88d451aba23fc8fb9491136a33ca01cc08f00b236dc02a80031a6200e496886291a8a06c41544039802600e46c980591b6e023c02a85fd257a37244d78d15000634c43f587e90b0a36b4296850b01a227ac2f086291a8a06c4665804522ca) (ReplayFast.packedGroup 6 0x25660128399073e0e6c4cf85a10b1a271447388e911a2232428a84ff09fa04a408581130e6225ec4ba8b8d02d523961ba8309259d22e63b094d4916f065c15a484d82262132012c169004a2602448c8910a05213639f850288cb044c62b402588ca00944c4446588ca23942db8537109a22dc66888b8916f269c220884d0f52009431d8039281e22da232c46513212396426846529c225642ad8cf4917300944f289b2916f0e641cd8c6120b640bc31188e4909b11944c888b90a6e21344d6855f19f226cca68894f004a262404583470fc20e641cf839b073a16544cc89b906c6169445b888d10aa232c469889309fe145409f838499f300944f2c44109b61664353968f2e5e1ff402591e291732134232802529da27942a8846511722562426c465109a264267ac465117300944f2808b07320e6c45c484d934e253ca708025131212f429b84cd0b32022c42680a9220a4ad48bf8e5a999311042cc94e901c653bc66d86ed2f02149c4b4c0390b11235645d88d49173397c820886b20b122de1cc839b1b22360c4358cc888cb33e445c844b004a0e641cf839d129e164c4c484b1011633d445b88bd1192119427e84ff01661cc4089896912ea27e404c8e3c99f300942a8898899ef022c7294cf587320e6c045840499df0ee41db800b2edd315e0458c5699030edcb8f86070ff922e64a788b9004a0e641cd85bb131240ec82a808b190122e601284b1131121360458399073603d420288b9109932064358e5a8a27044c62b402589a20094289894b1365144e01285630a6e33bc28989ad073226e44d9830306fa23f41a0835712ea1cfc0898503119e236644e88370af74fe41c045138ac626b467783630aba14dc4cc839f073616943b585132785009601285370ac633bc66889ac8a3309744fb402599ea16546408999004a26e42d28cef0a7e1f841cf839d1b5615ea012ccef073e0e6ca94897b18f253544cc87610a7e04a428c802511b133d66778cf513590bae175885099eb154c6684cf38ac65382640c3cd190133c62248433087601142104c818b7a15f46404cef82d22602676d23b2b7133ae1818850948b16645224ce9879a2662668c399073e1cec2ca9183299d15ee668857a99cf022417c815a8a0f0d3c8ca45038a0615c42834ce586ae1d3c8e64ce3a9c64ac24cec1ed13391a362d888530d19338680f8e67036a3f1266fccdf208e0f8c82d4cdf87f60fbc8174c4186ca502207ec54f275203f449d8575188119a617182e9182d17d603b91a28bcb01142149202833f011c2f2405f8c7a022418293bd0dfe056407981c7038a1ef43dd86690d8a017c2fa819e99bb20cc438884f0c7a02243468305277a077c0e3435d8b1e0d72434c37106a616744344cdb899a1d6266cc30d0231335e0a68de299ab01349544cc383a209025c8c89b119a224c84d83630b4616445c88cc293ff1a144ff4c61899a49ea56bc1af1f35265e0898ae483b319ac0ec46d78c0219b40b8401180221b5a434c01110d1263e008898e92c700444cb490780223182433c01110cd240600889008f1f00443c7487d802221f247ec011120d1f7e0088e4e8f5b00443ef476780222b5a3b2c0110f591cde00887668dab00443b246b780221cda34bc0110da91a4e00886968cbb00443494649802219722f0c0110c91155600885e08a8b00442aa450f8022151227ac0110a1d0ac600882b081bf004406f44ef802213d2240c01109dd11ce008848088b30044239442380221162210c01108450f260088420877700441e442e780220eea167c01111f90b1600882e682e70044167417180220b12013c011004d01960f7818e803f01949064019a44e2002008c963003e05cc008801902e21ada669c141029637d2668c89d2e95333e753901508be4082399d43d0e6641b41fd8e5a90cb21947db8f8b036238da666c1af1f89281680f8fb703663e2a4ffc5971375266e4cd935f1ef206e47ce497f8b4628d21c9c6770e2d007e0b9801f072a0e3c1c98a05219e35144ff81af12c5007e00f897e82eb153c0ce401f82ea007a502c38f0726281251ac4bf14692eb61808bac9997216c96e4cc78d0a165c1b189ba998b0234b014cc38b2226ea660c37912d932f6926977897c7090c5f146d786a61b5a658c59d100932b638e866b0e3d28063b593c30a922802655c1830f690b369649111269d0b2616682c9067d328e0b8802703ae0bcc99481a899430bc493b4c9784c650922ebc5d70d7106460c893850bfe05c49598627083a1984331963f0fbd09c61f48270990b1e0413282d49903458463bc1610a5d20ee3eb883b0fb92ea62fd85f90ff924be007800b027517c631185ff125d05f622f85f102fa551c5d44c73869a5a643fa4c71841224642424c618eca53a236ac3090da90cee3f4833a83df000c0f748c78b46231a487c3ed121d21861f9886096ff0ccc5bf4c5985c6539a4f8d30913e123de001932082ef05dc47b4c3d8e06436a617c04125bd2ede1a896608cf30dac33c4b87808e46ca27cc33509f106462ff81908e6b0cc439a4b6b82e64b1a543c69f2a49282e0018caa9407000c69649ff800634c211bc373046d08663f182188dab0dcc36a49fb86c256324fcd71f2a9127c631797668fbf19243ef49b783ee5d523f8c3490fe11e961a187a493630bc49cc49ab8006))) (q (ReplayFast.packedGroup 6 0x331e59a97311671321e2e2875d2c8d0bee31e82fb0f7930b60e096b294f72ccc53d8b3883e7079c0f9833e97b72c940598abe966f12fc6434a7b9662172c56a405f80be2cda122c0991c09017e08f8c2d048a017c5ed86ef157e331c449909b2b162ce41b18b332f2e4fc453d4cc7ae962ce2616cbdb048a345a5b4c30305ea30b2122ca1d023e2f6c02f824521ea29ec36094e902420d1c59c8aa706c6022417f83892d62225c2b7885b2bca547a53dc0e329dd259e3f49122848b017c0e88967048a43f24b3c05f17b6559c5928b33198e2ce202fcbdb023e333c53d805f15aa0d84687836109b61664a6485630b2a26ec33b92e325225dfc02580a112ce53ba53dcccf17b6047c02f8ad506c253442cc84db0d564b8c220911f112a2ce4464909d0b2a533c5b49735166a2ba439894ed06aa55ec29b856300724d94af58a7a99db33b4922405f95aa047c6678bdb06c2017c687cceb1669017e50e84cd00be0d1c88f8b331672225444c85b3213a213c2b797010cee532c05488bf19e62c6202fc59919e616f4a6a95290f922bec5998b1905d212f480a4025804a017a4a8c02512a1242e012890a8d030094340482d804a20b2004c0250011236e01288da8b8700942e148dd804a2372412c0251049209e0128826999f047c5ed8d0f199e345e5928a1d2a422afa68ac1d30da9333e59285971a2a333ca8f873b1669333e59285971a2a28741a384d515aa2da488f8ae91376225433b909d154e022417f8d1706ea0c2412e8ccf1ade07e47ea4d17954e2b5457d95bb032e3f0470d845b2b963eec749804b25dd343e6878bda9a2b0d8456a4d0f943a0d1c6878b3315aa2c948a98b389a1f03143608b332e0a2c925edcbdb161533fe1248cfe9a1b022cb084d0ba9964f7488240ef811203ba683c5632ba5315e1a88c568fef16543a187f69a0319549224c99849259f25fdc03926b12f6e0b4811e863b1b1c34284b721761bf418e83192145137626e88c097731d243a885e094f711049718589075229ea46fc08b2de122fe045968c905f16ec820482b8ac624fa3a0c26301bd1b3e1b08bfa8aab1a3c0598939127622fc46686cf08cd048e01287210e821cec46e88df11c220ac3bd84e70245047e08f816a8277499c85c813a823f2cc42aa90f50aaa2cdc50e811f06de20bc1a881d10486038ca748bb71aba0cfa417cbdb157d047e2aa8b37143a047cac595d716722cd45928abf0b46156425a88ee823f091cade90fd2b16575ca7486e3065e01e4b609509243e4824a30811e8aab2cdc41785552b46287459a8b33097e5e6447688eb106620c45dc87611a0e2a9a5dccb3510321b045b3d0c9154d1e76aa8879c8aab54a42aa8afb15d2220612b82e311011556ad18b33143a0314360836f061a0d3c25f913b286a15542a587510fba14dc5d286770d0e2afca6f9579030a0ce412f9572905f2cdc50e8b6717722ce42d18d0b1932164459a8d010ab220ba685c5a3166a2afc682c34d186534066808b34993316441248b350ab2425c5e48afa96cf28745b38bb8991312fc25a8c8897af0d2c5454bb9977212fc5994bb98b222ce459983a515a92d9e5b38351143a0924b608ad5154e578457d4b67943a16445b38bdb177212fc5eb4bdb9a0a168c59c4b67943a2d9c59c8c99095612ec2d1859115aa2afc5ed8b18993316442d185af11d242749d48ae896cf0dbc5b384bf193234245994c9996ce12fc6858c9917ae168c6824d0b96ce12ec2558ad50b222ce458c8abf0b462f6e1b4865b069a2fd41c9c8e711d2426c84e88130fea1b041c94bb997b62ee41d28bd696cf16441b78ad516720da42d18b670b5e44e459988ed0d82213c4ae8aa70492022455f80f3284e031ca218b249a1309244ae4d07860a190a682ca351665340644f8ae8838b071410a90c899ff1aac8aa4cfd8e76427a495c63d28320bec4954cfb86b223f267ccb7519d133d62ce90cb08821acc2c487252b1e4a44303911719db003c2784ce9903a1df42aa49c1822627022d9c3630b664f82668c37921f105d6347817498674e948738c32976f2edc4e5807902bd32ee63586a92c9e1d2c2f087ad0ca21c5a65ac65b234531ce1ec801709e12e465c8974a98af0924b604c47830a542a620c3592dc227ae1db971f0c0e1ffa4f2c6e512c526e63ea8655131605c24d3c26528f1267e3c4877f02e126665cb86d48cdb19b487746d38da627aa4c8c3cd0882132c250432582c2129a012c025064a267a4c4c5a52d6125be210816692b30f3440988110d821d84676494f8d0e31ca192c54f064922468c0850490470f3c1dd439fadfa10cc1d785e0873b4d6429a439b86861cfc448838487331e6498184990a690c96012899f0b1a253c012899f1372168c3f1895907320e7c1cd839d104616b419288e711da5db4a6d909b11761b043b0956b131226644b793e1134e33a4269927b1b0e12d44c8499993320e641cd8ce901c658142968d71083e129a4dcc9b913ca00940b549e593ca568c4d349e5929e2564012899f07320e6c25f85b111da22ecab5898913ca530467480c5092e41524f2c95913320e6c4d9d4d50a4a14ac82c49ad8b22311c44f4981839631024bdc7cf100125d64ba8d89084e32d24bac40d082232ea214c429081a10442078e5c885310a472584251c9910a6213842920ad) (q (ReplayFast.packedGroup 6 0x2d342e98adc8cdb19b40b94d6da6ca08226b5c3590afa13ac40086af21dd33060e88cc09ad317442e287890eba1f4a6b3c441099e12826b2cfeb1da603a47144d4f80924682631ca671a9d0e7e2b0839e8c6f575c6318b7518d615f43a387ad0bc21e2432783d50c6e437c29a4d63868e2d321cfc4cf079a196c1cf899098e302e46384d61826a31a2542d06d0dea41ba53fc49926c1294e5298a85074a29fa6afd0151e66052472d4d5d9dc6397c0728eb498d30ac463449018882128495a8900876b0ed40c3860c98d331a405b80269ab307541054d57836a3b6261cca9501fa299260cc3032a7530462d384df1952419a334cc110cd2306461c4095897e0252608c66906060bd46084c67a612353260cc2fd180d305e60c8c170e86319a60cc73f0e76306228cc3090a313556533907e9aa715f42984d4f952a1d0c532466985e219a26a6c25d05b5352e358869f02e131a663480269a93246421c4d47933621943e887c70a6535162f594b0985b30b46704d43aa663faa6a0c0eb1d4134f67f78e8f1e0934ee14f87c3052d273e4e785b09a731cec2804d379e663d8c09f90149a6b02640294d33a9be004a697d5870d690a060018280994f51044308ca7205134b62a78fee95ab1bc415b8ad4814f04d421082f3014d348615884ed26b214ba637c4bb096a31ba649d1f519261bc268bc6530cb205c2671c3d50f1214ca66fc6a50d6e14c427584730eba193c3e940fd822603f2429c5b110a603d264ac2292491324e1349586874f337c1d34c8b8b8a1d72644ce5b1e223b7a634c2f3088930a62c28c2900712f660898ce696d33aac75b91f11d592d9e6548fea966f1bc40b896fd2dd6129a56ac1d504191cbe275872e8eb7581429746af8d5e1d6a544c58d06860d8c2d182f512e7153c4b947698ac21da240dd3cd2856206a53dca8909662a3a4cac2f3067d1da62698958857f028415f82490a9a197602f82bf014231ac3a38b752b5e0924354835306de0e5c76a87cd03aa517c36d8170857f028415f82430ed215362d38d1c857f28742d3854d00be5b8415f454d943a017c3b480c50d82169cb70865d166a2ccc2a685b111da20cc5b347698ed2028402f8a1d0b4e5b8469089952e22090c53d49958ed228742d3805f2dc234840508be314f51da602f8b750ed2028215fcd2114f508e615f896708b208e208dc0170016046a3b4c37119d11d8e09e8f168d9f229c80d46b3827e3d92340d13519cd197659b8c89192507862a785531929028602f816b0b3602849e781e10d4e1ff426d94c30cba09b6b4092e283c305ac050805f0b3613542de853704da28749e78bdb01822c2c3598c6916d2345c3fe90ef0e620cac19781e101c61b8c6718bd883c32f6c5928b691a5a1b3c55f8c8b0702225444c8897132a2b5459a8ae9167221d442788310396078446f8bcd0f7a05ec3b187690d01345e02f816b014228749e780c104da13542cd85bd16161acc634867716d22f6c2b48c8b19c7038c37184a708360c5c7518e7301d23742645cd2d0d9e2afc1c0889515aa21d49ff4c6982d60284136805f279e2c2c359859b09aa16f41ab880121de15a43a9874b0792178432896430e3a038c12546b380be166c26a85bd279e27b42b186b2984f4b6c3a687470f96178438b46b3943a309c5ed80c10d65309e6138c8b18d20d8c69746b3943a1acc7584bd9af0a0902359c4b1163109b6a6880a0820b00f42fb826c81432ccc5858a1d00be05ac68b80a119c62ce41b186b3166a0414a74812117b2225c42d83030aa605645adc089154d04165858ce300be05ac68b80a10d662ce4220859b0fca162459a94e51126426c43c8abf15aa072ca028b5b15f6031c1ba94ef02ce47d408246b38882166c3f2858909c2133486586b30e624b8c1d4914929d22ce459a94e51126225484d88c90aa62b54b4d84fc99c7017c0b58d17099a28742cd89ed10565b84664824f02323fac78284bd132d0286220859b0fca1624266876529aa03144e386eb0e521ba4480918d09e21e8c67192b5001e0282698c73f0f79345e5998b251a66287402f816b1616345c108859b096e34d459a94e51132225c4278871117620cc42d88311a622c6449f8537004a2a9a69ad0f5167134ce50e805f02d62c2c68b90f50b3620ac4f68b3906c62ba46978b189a6312dc31d855b2456022c45f8461081134be1a182f502260e04ab495d09a2f2ccc5928a1d1616017c0b5859b096e34cc6988b351a2e0d6456a90ef0d8e19dc6974d33943a017c0b58b0b096e166c4f68d2d1a660d8c68b838706b22b5444c90ef0d8e3b3a699ca1d096e2ce402f816b143a166ca6a80c506fa1baca948ce9049e03045ed95990e9a152c74d92db1d3e1344b6285bb0926125c90a8605125e459474e8e991d2e3dcca5a8dce9a63017c0b5859b1a2e1bac59c4d17849e345a697d67329c90e6e17a855302260e6a32ec44122be19725ecd47107120c0c5ec4d2d86862ba24e0c553138134ae08981549a531cfc089940083cb02cc34481e49a4b022c7124d238e52041608284f09a43163c59241c785fa022431e8ce7038e09cc3de4d1f8d5e1a740b84d1d8a9e3bd268dc73f02260732623cce9103a152c3588751188d1b3e1b186ce9a3312d434288b29a2f28740608bdb1d41343e25e968a999f16442d790e727f5) (ReplayFast.packedGroup 6 0x58411194230d8207bc2c683b515620e8c6e240c3818621f424781611aa512463bf89ae891f059c952812f1925030e67183d502c248940ab407fad560d440a78ed100fe053c5af80c28417564410540c3891e1f1cb558351029e5b0418687cd00fe193c32a87ad0e5e13ac298816106725bf43f495bf047e169c06184cf0b3e444a061c0991bb654ac10386ab1a4a2fbc061448fad5602640a7807f061a0d44b6085a706de1244267859f091e058466f96c8891f0dbc1868d69047e059c692848f0e321adc23987e916e5123e1a896c12b7e0dbc1868705091e1cd42c48dc31b4912466b4871d0e3e1aac35286b708e6167c6d085cd0fd2162203fd6ab06a2053c03f8ed0821330443ee407f987e053cb5583512d8256fc03f84cb079a0f6c1b7830d0f5214242d381190b3e2654248816101c2036cabb8109004e1f1c6ce81870bc61d8a4cad6ab061a053c1a896c12b7e30fc03f83cd2dfa132c1ed836f047e1ea428485a702ce04bc09a82692b0e345c6b486f1166e088c2f18587132a061c3b1c1190ec60ed67d68ff103663dfa03fd6ab06de169c26f809900fe372424b849502c22a1cb7e8ce3105214cc6a5817118d21f0c3e383b49b93059c0978c69017256b261fd6ab029e30fc1e6830d06a25b041b78dc8987f5aac1a8814f2d8256fc04c8feb17e312fc25d897917e259b461f4dc99b9237d63e386529b9310cc21d80452cd126be3c487c3135d30462198c11087537063ed8dc10fb936d66a38f949b671c9c141875c9a8f351c71781b11f61351e0dd8fc899c30e3c1404cd58f12152c33046538cb2194c6d091ce982301149b64a05940a30440db81bd1ef130b66708c2d1c6e06e47db4ad59f2a2b540de81af1f7d2b5680881b31f6111de141833e829f5aac124835106de369c23b8933029d26be68f87fe92670f34b7e89330ca621f468f857d0ffe1efc6d9493396ea1f6c3ee878d0f12267c3a795871b42040c4d7428599aa079c140414f88ee5aac1b78351079a5bf41428d17029e105622381d52cd210bc01f8043225256e20a7c477079a5bf41428d170fd6053c26589d12b3a05841d889af0afa34820a7c477050a0f34b7e8d17088e053c4f891f70829053eb558351047e092423b82850cb20f34b7e8d17088e1fac2d3859f0b12527c2c6836f12661e3405a8d9d0a52059c2a280c70306351c6e48143029e3d92499d6ab06a2092423b82850cb20f34b7e836f1b4e169c3eb875d1b6a229e4538e371266406a142c477079a5aac6d3828506de59a402284330956020456a80c71bdf153c4e74ad5ad5609246d38477050a0dbc1a89669008600fc3ed8789047e0f34022843309962b5402087dd2c925bf41ed87a90a12169c25484470dae2cdcbb985e30ec636ee2a78ccd9f862b5c80d4c11999a3e724e6d0230dea407a3b1c96b1e7a0f0c79442858fb659243c687dd079a1634124823f0b4e10e421d84cb29760a1449480c702c238146e488a70d9f1d8c7a94477ad560dbc1a88da70492169c04c84772dc2137c5ba86cf12ee19846dd816119c51b3e5ba87e50fb61f74927878d0f12267c3a78d1f03aa561c6d08f132ac6040c24f852e88ef369cb55836f08ee14644aa4477ad5602641b78da70492169cadf807f08ee058406d8ce30d9e25dc33085fb0fad1b3e92787dd013200e4367875100260ce43da854f1822352c6c746cf8232153c367447781320dbc1248167050a25dc3eb8dbb1b6617ec26f8f8d0a4e589a142c36f02ce56fc03f8249047e1f6c3c4852b0a520a142c085870ce212a2142c36f02ce1f6c294852b0f12493c3ee8351139a1d440098285133e0a0c22381d90b12128ca8184770b3d273692787dd0fb60dbc0b3812f023227347818995030e181c0fc80529bbb5c1c5f14dcfa61608126e4cb9901e6213c47685af0b462ac26e2c8fb16ad335e77f9585029e335a6dfcdc5234a180c6df4dc580960ecc6e24dc78b8a4bda4cac35106de059c0978269132936ae551855719ed1fe619c81d30ff134962a78d248cfb0db40e8835113aa36ac33e86b49b8b4e2410443a386d20e8a6e1d63113352d7e2b0865b09a60f3438e871f2dfa1b6c23941a5a1d250849e681a5285651121d1c3a322712d565af93a916a9273692789cc9a4b34945b2cb65172a26d45c94bef896a12ecb0d8bef2cda30ea6e0c609133d36fe0ec86b48ce319c43784db38fae1f6c2fd8db29b7b46e48fa875d27261f526ddc7d70fb617542fd86610c4617443244db9a02a05840a18f629b6f10e42a78c10850b1d441429587133d36d6b1f87d70fb61d441428db32b0e160c0b88d1707aa188cb2b4db38fb614b48e783d50cc125563c689549b6359dc9204dab8416181410249558fae1f6c2fd875d0ba22554ac08c849b53229c05a4da7872a5aaa6acd1f50de2352c6ac4da58b0a1cb419f4da38b0e56e401c4da189d61cb46cfd58702e136764cf8f032b0d2e6625f84b517311a06089854f0d0216aa41bc40307ee38ea13ac54f022616ac13a883711e5366e439846c9b3312cc1d24d958e9e5a845e24d938866011421d4d8f86aa42f26c6c57d2a1d361e86f839c9b0b1a145104d838f5a17841ea8d669b0302e46344d7faaa205c24fcc3b70c0e27e26bec421284922ce25f88b29aef425c54f4d73830a1d4432c95709ae312fc25a8b289adf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369c0c896ab2612092424f8497018e0b3c040809900d602449858045086614dc4f78b99139d0b3e6d381912d564c24124849f092e0b3c21b89291c0a2e640b0958313c90b3e2d38191092e127cb559309059e09248fa8da700b232a438482a313cb396c8368fc120aa30b46274709893e435c21cc16128ad0b3e6d381912d564c24124849f092e247421c84370c1638145cc82ce88735aac1248ca9059f36e472d4191859e0164b5583511da2538c18984390c464bccada91770e12064221cc2cf13ca10e404c8ad5885a34b221cc9e509260b3cb5583511da2016456a94e3034a0c4c21c84d30e0a2ddc8d2804b074e266c551443995aa0b3cb5583511da20164189843916ef0e344ce443980b2169c16796ab06a23b4418981a513ca137c24984ab0872258e2c6899b15620e8c54d443986a20dc440e86e512c6593c0b38dbf0a4a10e256ac2cf2b59279616789e50f1f1e3c2444a879f4e06cc7f449e5859e35924b3c1d52afd24761b889e48f1f0054b5f803f0892247404941918322359404c9241086201b45c1419194fa376c104866312f2064421895c28eab0dac4b34691acc610da244cd431da50b3eb55824900b20d443c782cf03ea07f400a924123be46e497391f529c60e5486b8e0517321224877858b150e2aaa244caad0eaa1a42167d6ab071e5aac124878f23ea0b3c1a884890006538c0b380a7067e04bc0c1826889130164b5582490f1e46e497391f5059e1b041a8820d0cee1224b55824900b2538c1ca8a05173216342a78b37174a2ecc84b8b768f1f0b3cb5583510fce0dc48ab881d10361b943c78f13030a2b54b558015248201640b383950a4a14ac4328aad0ab2397c80d8fc320b2022c6504ad58dca5aac1b8881d0f1e0d4402c82cf0fce3c4c0c2820d25e6180430196ab04920e5414e816725ca14942958db68e4f169c26f8ca915a90b3e0f381e903a6075419a83392d560924360805906a21c9c1678baf23721bc4973862b0cf225bc1ca8297008216347028b99166e2e644448ab105e244e41b48b56975f075419a8963103a079c0e983392d5609241a8896f02ce0e54292852b052e58240278c2f1b6d1c9e0d291572ca90b3e0f581d52d56092402c8351059e46e48fa86f125ce0f54315875703ce07a4b55824900b2538c1ca87268eaf51343ff47278eae1c9c4f7869115591c9e2d3852d0e4e489256ac66515a927be43282a114090b3eb55833506a2016440e86e903ce07ac0f481d303aa09242d3896f02ce14942958baf131e1ffc8b082cf09be0f6c292854f1f8641ec82089b313de3ad25d7d1570b4e35c45d7872789be0c4c5f7842f140a2ab42ac872720352fbe189888910ca1c9c5564bafa2ae0c4c7ca8baf008a1afc5dad79d20cd2ebe4898edd1a8e5c5a0a7c24303a20d440a741a18342272a5b2c2bd1b3d2d7e3f3858896bb513432f4b558a6e02244e74b37976a2ebc1d28b5c950f2a6c1d28ab0814f059c097896f0892029a53ec5f928a90f4e1e986250a6526dea718a9e935f490c985829c932b10ec21a85fd22ed25e6956932325bd244e1e6843b2b3a584c919477fa6765884a2b46678b92199a3b1d4e32b8e25ba397d429155d1c9e17882fd16c11ade25f84b5012a312484b8c8e89b3155c26c46538b6216bc2ac85570b46320a31bc4eb0f3d147e28f8ada8b9b13ac3aa451f95ba227c565449193a215b21ccc48f094e128c912853507321e6c338448f879a4582098c131192d07be25a84bb2e7a31bc61d909718d90166b55835100b207441218efc829f27546a7820680ff18a4330405980fe158402c96e12d56169c1a881ef1da2092426f8b75029e1f2c33088010c465c620a7c1ef00b22dd40a794d30e9e1a744cf87d4829f01fc2b080592dc25aac2d3835103de3b441248ca9029d101eb84937683df01fc2b096ab00b25b8418687cf18d632a42d3814f89be02640614059ad5601fc1a880590fa23b440a791f729c606920a7d6ab00fe01642d383510fa23b442b08099029e08fc29b8639049212ac26f840703de1f14432844103ee07d49b285f12b1e066c2544407955616c4476884f117620cc37f86c114fa022c6868407018e11be1e0962683df148c24a838f02cd053e03f85612d560d4402c87d11da2026412487c50f9614240a781ef013209241a8886502fe079c67041ef92f2405472d8fc120ea244c839414f80fe1584b55835100b21f447688099049204640a7817f90ca357c4db8ca8829f25e4061405980fe1584b55835100b209247688099061a14dc11f81192bb2123a02cc0590a32169c03f856102fe137cb55814f013206940f78537185a16c4476884f08de031c079808b154511be01c844106de059c291851f08de0e9c551417fad5601fc2b0814f06a23b4404c81a503de06942b0809920da405472d8fc1071e36e4644816703ea148c7ca905507de05fa02cc14f09221e343ea94e3026e27dc39380e1249201643ae449180fe1584b55814f013214dc11f81a5023230b4247cb6512d6022c6f841ef985a25e20a7cda700fe1584b558099061a0c2c29b823f2b922fc42c685b111d24274aec8aab15620e945aa40c38232396c799808b132d01feb55814f06a23b4403f86372d560d44248814f2d8256fc18696e1047e169c1b780c30956137c1e691cf2aee194c91d857d0e5a) (ReplayFast.packedGroup 6 0x4c2c1d88483041215f43588535123a18ac4868d5884cb0d441b796e129c6059cb61813525be4ab461789792bf24c2c24486b108d211d419c833d0b12173414f4205832203bc02c96ab0b4e0994355873506a20dbc1cb8205099e590436d96c902c2127c4f8828b0d22195cb618d8304f613ac104846d1fd60f4e7d68fe51fe63f7c2458f7e851715b4331852f0bfa3632132c19101de016413242859f5a599c0dc8ff126820f4c9bf42658d6e132caec8aab097e3faa102c1672b5a04bc09a8d8083ff455c40d8c2d1d9221920f7cc2d050a21920c8c19101de26444e883cd09965aac12481ef124202e41d892b9090a15f434f86b1123a1bc4315819a83df0644077899113a20f3426583db2d56092402c8509132a14dc1ca9309018e0dbc0b081ef097e2aac61688651d9246da0f7d055139e3f0480a95831aad0646b5580990492016433280ef0b4e15b40c88da702c21dfc61697172c0106462d3856d06de092433294e302ce06941ca812f026a30b4634971701723572077c20502c20a2cb55835103fe06448a3805901de07bc5e4826500d6490498592430412134c36f871c84cb0814b5581ff00b20644145816101de07bc1b7835109a61c7438d8feb0ca211ccaa881f11a8238a20f7c35106de0e5cb6184d30e3a1c6cbb585f90ca218dc132847281df08140b0828b2d5607fc0c880590b4e03bc60986a90afa1c6c24a856d0a5d03be0ff96ab0132169c02c820502c21dfc1a8836f072e0b740c891472e5203bc5e4827b03de3fac329849511d6515c41887610e1253641b3836916ae2f945f486412b4d1c26558899b011218e4ad3870881df5aacb9481ff0b4e01641028161018e0a2c1a8836f072e0b740c891472d865d1c7f5849528ae30ec3b0879b0c6e11cc329871911da23ac31c8a7d109e20c4ad380a901de2ab236fc6510862107423986df2df51c26601963918a9081614581ff040a134c02c86b78b4e15b469646378f261e6c5b2459f8c6e14ca145c6b7018e0a2c0408709095637ba145c6b702c25aac1a881ff06de0e5c0c8914700b21c242cf872704f7060c13d828b284a0ac22cfc1610b3e2f24393459f89565084b33858d166e153c2cf472782323e92384c1ff1ae23faa35bc1ff0b4e081426f8ad50322169c11181ff2d56081426f836f089225bca7191472b5a01240d284ab0a9e3fbc2158962840b1e3c6b241878fca0d440fb81e708ee1ffc19f818703065b2a0ffd6ab03fe081404c806b0322016498586b68dbf1e7cad8954a8d6f0f348a3839502c21b7c35b84310d06568235bc36f0492281435b46df879a5924167842d0a65197e6b5853488ef1f940fb81e708ee0dea102d6ab00b208140ff819101b603841b7824923ee451c1a8839502c2197c43286b68cbf19941e6800303ee079c2ff9563067e197c0bb8cab07a61b7c29a46b797321ada36fc51d05ae1cb2102c1ff02c25aac1ca836f018e06448a3824900b2081425584950d6e30b4b248b550a651ade2c680c70a9e2cdc4e7859f0d6e5d0450446b7823225ac77581431e2d167e6bb8ab0840b081461682cfac924cecaad420597323d8c72d8143202907feb558191228e092402c85a70446160c0ff8665079a129c215852d0c4a197c2e494e30f3d07fe0ff96ab049206442d382230b06451c02c8099079a129c255842d0a5e14b403681ad261616341ed8395140a2cdc2a78ee51f86416449a907c83ff5aac12481910b4e088c02c81ff09560dbc1ca84490ec6451c124858d040a07d40fe8e05166e26dc55582f1139a4082102c395049230b459b89b705e222220ffd6ab072a09240c885a7044611241b7876302ce016425383cd0a4632a464481f50e4e36aa0eac66b0c461c0c3784191859e064424e849f092e0164b5583512612075404c806b248202449858041008a259c104820506de4bcc19c8161086614dc0ff859f05b61e4c3cd84730de1167e1a881ff0b1a169cb61829f0d6e1b6c35484730b3e457a0ffd157123a5b0c300829e83ab0b3c0c8849d092e0164b5583510b4e07fc36f81d50e123b420eac49d093e125c0ea86db0d221c7c35489128d230dac98486570bc205843c9826584ca0b6a0eac36b26120d448db91b90d220ce40ea816129061bc2384d6ab00b2064424b849d059e07fc36f83130e1232ec0ff96ab00b2064424b849d059e1b7c38486db0b4e244c97986570e6a2ed42f0491397de1c7a384c191059e127c24b8059132a14dc2c686b78d6e3faa36fc3510b4e0dc48ab86df103a247448983970626593c4f241ff83220b3c24b80592d560d442d38b6703fe0e5c1b58bae83ff064424b849f059e4c2402c85a70e121b6c5f882a3187611cc0ff4c3b8f2610e20ffc1dd2d92198c2f185ff03fe599cb0d41ff9f2a396c7e090550c4207fa5f8c0590322125c1678b670b4e2eba384c191092e127c1678b6700b25aac2d391f50e122fc43f282b70e692fc61a8816128ae1e6c8de81d50de12d9eb5583710dbe2d9a5f7c4730fd22ed6275859f0b112ece799903b09f641ca5d7c161093e1c242b684eb0a5d2dde7998f63027a396a23bc4770ffd0b3e0c896ab0492125c02c82cf25ce19942fe85fb16ee10c46b88bb496ef5aac1a88059059e4bcc97385fb0ffe092433291b706e206442d3881d093a127c24b899513cb14742cf8b5e859f)) (q (ReplayFast.packedGroup 6 0x2b61e6829107b6263c1b8881d22ae451c1a987e50a123f042478eb120aa05bc03486ad01c2036c11988b5067e143c08c8f031e6603dc01994a5015a20b2287c37106a61f9428783d30f5e17e430196e71765136625d84d8812b025453d477f8606346a032c60500c90b360de82cc8d23019c34841efa3ea07ba3b1ccd50cc90a4648e914685030a44140465d80b21972399c53913891cb62a9884c8a0f0dac28340878a7e021a15fc059057d1c9e3c089a68e13104443546f180d6490236fc2432d4d1a7e2f6890a8d23188463246838a86481a05ec379017919c636d878907aa5c82102d595040a18ac2ea465f86c20d8c52e4657868e2cb2329c36106c62fda2eec561079a196c70b85dd0ca3364c49045f1ac7e534cb4986a1079215fc2f096828bbb0f342b0865b094633c45c145cd8ab25db22bbc35705ce200229ac2e3218511de4b287d4880f28fc52a840714b911b666793fb0d1e15dc9c544698116273a20ac2331c61101e2d18cce87330e6458a43d386ae1d4c3ff43b18d121bf21cccaf516220e362ac80978b46025a1bdc55711be163c425884f117a23b4a03431391d2511c476428597be1a145f041f5ac7e1d440b841efa372219a02cc0592e0e01645f196aa83371db450a407fa8ba2a02036d0e908d214ba02cc0592d5601b4124858d0b4e066c5e481ef0a9e01fc513953703ea5db4a6d86c10ec2134c1e6827b850a129a0fac3670ca107beb55806d036f09241a8830d1da1066e08c819a836b508432b419bad5601b4124805904c901060218040832357bc4d741878b060e72020c04112fa57e203fd6ab2b4601b203ac1bf1efd01b603696ab00ea01fc0d2836b2676061cb248657026e5d0432f4187834a0c1c6b581a5267649f4161853480ff01d402c96ab00da06941b591570b9a01fc0c38191026e5d020c8c06d2d5606941b58656830f1afc61c8a67060a409203fc0752d5601b40d28059060e0ec203ad6ab00da06941b591572676169c02c8351061601d4b708b750b1a07d404c8c411952137c529807f194d01d603681a52d560c2c3c683512d820dac99d85a7185214640d2878d22ae4cec4aa81870ac236f4b13807523ee47540d48c8b0fa9061e0d2878d22ae4cec4aa856109be36f4b0f84a1094e160c6c3417f8d8e5db2036c1872d560d4476896ab02fe01b41c6819b00b2153cb7081ef030e0d440538fef04f64c642188191179217741da4191adc216342a78313032206dc0da427b80b2153cb7080a71fde0f34b55819b0b1a0d4413d842b236e3facb0f819110022ea45e48b5c84f70d444cd81b706f60134132d4a51e0906de4d5828d0ffd066e8ab819b103d029e2d3826480db061cb5583511da205fc0c381ef1a5a5aac1c680a7263234b42d3856d086247940db83b5261601ac03684a7244a59bc10241b7ad56455c40f891d062606141da41b5950e3e52053d6ab0b4e05fc0c381ef1a5a47942b680a71322274426581b5236e266c21b891902c209ea0dac4cb1fd626448ab891d06260ebc358818507a5029eb5585a702fe061c0f78d2d23ca15b40da81b7014e10ac2ff91b72b2a4864142d5b902c249fa053d6ab071a05fc0c381ef00b206dc49485a71a5a47942b6854f1c5210dc25585b111d242741cc899d0306029c0b0828487331afc2c68c3914ce4eec32941b7830e599c0f741b5871a0d448ab881f062624740c2899b25e656d20cdc3132c9e24720c3c17f2d560e540cd838f030e06dc0da41ff808a0efa0dbc9ef1b7506d6b7080592d5628e43389157103e28b448e82f12c9e0464a528f1683375aac1ca838f02fe0d440cd81ef03fe153c1e681b5036e4c644f7930b00d601b4aca9225073257ec29a41b79f86406c0db81af20f23e6c34191b7261601ac25341b5879a30b443291b7000607dc0f385ff2ac60cfc0bb81b508560a2eadc84a72c3e160c0b0839c836b397c7e181b5203507fe02c96ab06a21f9c8ab881d103e07fc48e91b5080e27bc145440783ce06148d7428b8a9e0a2c7e1901b030a2b5a0f7c0591419066e02c8665013230b4506417f833602642b0817f1a59066eb55817f08da0d44b60819b1da215841e68351061a0e346fa8d491335066eb55846d06a23b4402c96ab047e153c7f7858d0fa2266c7149365033612ac0468a5283371ccc50c417fad560e3c1ca846d06a205fc04c83cd0ac25bf4499819b082a345a0cdc7dd140a37043048db32b0d05feb55838f072a11b41a8817f2dc2066c0f781f58ac224ca0f7c5a71952137c6da419b83ee079c23b87ff29a625b4007840682ff5aac1c7839508da0d444328c2d03de000c0f385ff067e36cc0bf85611b521f5a0bfd6ab06a20e3c1ca88650b4e30b42ff81f503ee07bc33085f126ca33541ea817f09be589cac7819a88db5aac11f80590b99064653d8191212e11b42598a6e8b9b16342e64671946e28ac5198a3d0b1e366232bd4e32c961d8a329ca63113e2a42328c369149d173651b8a2b147a120e2a784758d8e2d42236ca711526425c54743b1823252941d84469a1d25cb21d8c6bf1872299c7a0428b98721afc6aa42659952137c2b69066840b0f34aca848f244a19c20c8ca9309662a3202cd6ab1bba0162077c1d12cee07446d88dce80b3064407780592d5608141a8809904ca01ac49081610882264426583cd2482) (q (ReplayFast.packedGroup 6 0x1a249d1425b8d1e327210bc1191e6d069650784b50159061e5098a15141a0d2412b82e302f609d2056ca0f15321a0455a40a58466424c0524095815a2b4c2c6809482bb12fc4de84c4812b057405696ab012a08fc597854f030d02562a780ad02ba0254b558a1b034a0dbc5978d7116522cac59685b122ae451c4758af90d82207441882f1174a1d8433b87b90e625e6a0d2c059157a06944748d710b61069684e84c5165102560c38559191a02541d2418786d25db43638b288247048c12d882c82bb5aacad180ad034a2cbc2d1836902ba286c596854f17ea2a94aff88e70ec2426c189876915ce5d1c340415dad5602b40d28187042e05742ab83a3162d05763d4898d069a072c1b485a30fc21424aff85ad2eda067447388e911da1b24365868b21364274427876913a62c5cba38721011603cc2e188dd01ea032c06488e1015e20b40ae877a842f02b450d41a5ab462cbc3f185a306d2061c0e58b2b0ab2425caff85ad15f21d8447388e906d621e409b94e30f0a031c5738217032a0b6c16b8255072a356c194418780b22af20bac1370f0905be05481cb1d49043e36385cc815b043c25984b51442043c25a8a11021e12d4b5580ad2b46289a056c187021e12d425684ab015a163c0ba8a8302de177454a416f879a0da42ac85cd2bfe425c360876102de29d20bac34d02e9061e08784b5096612b4255858f2d56016451f8a43148e568c52681870bba29220c3c369079a01642ac85cd2bfe425c3608761148205be6d195952b72587c09b8186821f02b42c796ab02de06941b88407016610b45ff868908720dec6008bf3047e30141ae88ed10660f3408786fc88732ffc2c785a70ab25e64a2488e9174a031c45e86c108ce10fc111442d8b1e11b2203c371034a016405696ab14b6101c11f850e86e3069402c8ab2834b05bc05696ab034a125c1b8823f08720ec611f805915910dc6b5580ad02de125c2169427034a016435d80c106e215645a443718166509c2d8944911da031c4198b4d168a0dc4a6094e307621a24aa182151d2110b602c8ac7085a15562ac8ac4885b16c4474909d158a2b0c342842c892f069402c89e7092e08fc5134497892e2894287d3fb12762334bcc8a22892f01645258a492f3223a484e842d8e7645c20d2c0590b1e168c1d285af11d242740d282919586509c5a241a595224fec523416f80b202b42c796ab0522125c0b7823f085a30140d28555177d10b6b5580ad00b20a4424b835d11d2427455993fb15b905be1488059015a5aac21695a302de26f40d24497ab46101a216c29100b202b42c785a30b5e23a484e842d0ab202b402c829108ef168c55988ef15b910b660093fb1779101e2038a5a8747134c2ee42918a9e5aac1d1823f00b202b42d888ed109e0a4421680c1019e2b2475a8561091d10b62d888ed109e239c84d85a306d21da4247842d08ed123ea1380b311be2c8223bc36f00b211dc18681b501322aec55b8a990116580a23bcac7136a2ad2216c36f061604dc28c94e3190a49240708c8703510a4602c823f05210e8e2a796ab2b4602b402c83a3085a2b2421cd427169910b62d888ed109e23a42c795ff0ec210b404b94271606425c5a4442d826e538c3c280c72a4e2b1c84e8ac528522ad204bc58f158a025c55b43a380b20a4651385a30517283c13dc8ef1449069660293fb177d05be2ac8c0281ff2f5c56540f797ae2bfa061c5eb07de1702056c54f01fe09ec14596ab015a03fc0b780f700b20d4c0608291019e3ac40d2871329a6030a0d2c059019e5b0458281a51562065c749429181fe5aac0b780f70516163c04c95ff0ec201641488313018504c61ca886481870d4c1b7938d0232026406083a301861c4c38a979b0e9a0edc0298131034a266c4b597251d0904c609b81310a890e8e08c8099143252947998e851de237c4389808d1e7e077c514431386a61d3c2f8830d08ed0a461a996c11da2069466c8bab07450a2e02c85b111da213c5088ab329e62a6a07bc54f01fe03dc13dc4ad096a286207bc0ff0b4e15b4b5580ad01fe03dc02c80c10fca163c2d390671d6a033c1b795ff06d25db43b086c104f6538c0b38ee316e608542be806d1f8509ee24a843881ef03fc2d3805901ee03042b68eb482df03fc65480ff015a169c02c84df0b1e03040b78eb104f60e94067427ba20e28820b7c0c101ee3ac207fc16f01fe02b42a784b509a60f343f2858f04f628441b495ff2eda1d84360828a84f712d4513416f81fe134c1e680ad0b1e01640608eb1019e03dc1b494d922721d84360827a81ff02c42a7858f0522168c2d78059079a03fc56c8a1101ee2acc344816e81ff0164b5580c106de163c14885a30b5e23a445e83cd06a61f942d38369074a57fc89c87610d820c4c5109107091e10b420f895b0fca538c0b382232c5a04bc09a843f088e1124013846703b619dc19f880501fe4ddc1418052891f0f348e7853302c25812189c3cd05150a460568059019e030402c824d1d4105be5d2810f8d820c4a07bca1101662aca067c9e9144d02b6b55823f015a568c2a780a6815b5aac8ab95992b460164060854f015a02c625984b5144102b602c83db06e220748a380ad092e5b1429281210a1216c4475885b13663f0c75a8ee302de01a4356809d115a22bc42380cf01620394413810f02a5) (ReplayFast.packedGroup 6 0x3bc1ae8193006a04542d185430b1e16a4475883110b623b44198871109e0d441b78207074a0854565830704ba2a6c01288ab15b6031c6ca8166842b0e942d186811535081e2d185430b52239c84d835115b25854aff8b430ec20c2c555868115da053e12e82d4822b168c2a1858f0b52239c84d939b0a3e285412185a30a86163c2d488e721365c44511823d101900d60c980b106ba168c2a1858f0b52239c84d939b032600d40a78b030486168c2c785a911ce426c9cd88e915fe1a1408a414f8b1e03be57f83a5159900d62d1835d0a86163c2d488e7213623a40c9835106de0db410a81d104860dc43aa80ef0616012433b811515e2334407194e90d2619f44e58b870c0200d41644115a13a168c2c785350fe901261b8824303a20d441b786cd13aa053c103833f002a5b348a5804926162edc08a96c513b914d618c8813047b1b0466840ef86e2090c29a85a30a86163c2d488e721360d44077823d2bb22aba11ec2430b4608f45778bd7168508561ae81930a6a168c2a1858f0b52239c84d85c10c8608546b78b448c870c2c475885b06a20dbc12e94df2b0e108c35a9307024204cc09682730bba042c0a980891536172c55545dd84ba0c2ca6f835105360a5c19d81e71c6109ce39a8e310ff254c417942158b46163c10a80ff15b108562e5808715d9070e2d488eb10b623b4438808919ce0be44ec8273042a070a2e0c5a30a86163c2d488eb1062216c476883310e2213c473909b0bba172cb0a85c11935177656c8adb0b9b009454d45c19a3258545a145358b4614d41b88a21144a2f5c50945358b1e147e51083a51421064e0c9835d0a8612d42d1858f0b5a239c84d939b2bae14d462b8a1483270d742a1836d0b4e064c04d824906a23b4463585a30a86163c2d488e721364e6c28f87cf1fdd147e2a185a70f42159c84082378ed62c0204dc24906a23b4463586a918ae2f242b396d30232074c79b94a512d6022472f96bf013608220c9c35d0326575c11b423d83a24f0c40683190d82067411e8677029d08de2d185430b1e16a4473909b2736092411b8acd153e0da404488132bbe08544e74237a73628520c9c3510a3e07443aa82370d4a11cc22c81a3032508de0e8824906a21b340a782371da1147e62b85a306ba150c2c785a911d24274473909b049214d45e4851f2c2a2ab40448fef1fd64c6471445558e624f7c0859695153514d6508961514450d761b68a1d096a0d7415f88ed01822f6c42794f916b63752295c319278513ce5dd93fb17fd119e3b5864288c70c243a794df172e108c36a92ce871b2c0c6678ab685ab365498342d38fb60b54169864f2b01025617a809486db01fcb55409585d2302a03fc463047e01fc5978463012a0e3403f85a300b20db42c680c108ce16bc475885b143653a4b83812115f22a942a784ad81120bb40ac4467895632a407180dd079a1584aca896f2dfa364c3738d1688c70e3403f8463165212fc02c8b2b157a5e644768cdd1549118e03f8a1a885b439c262438d871a12ac04a82472e0e10b21c6c38d012a01fc3708b2f0e7216342d1843f14350e3604a86e1071a01fc597438d812a091c03f85a30b1a286c1c6858d179210fe573868115490e36595838d15f110e687393a4885b038c21c4407a9c604dcb88830b1929078e29585230fa5061e39883490a69025e1718d2a80ff025487a8c7d00fe02c403f81e3012e02cc02c80c10b4e061c75884df0ac2153c75a41878166061c5a58559045f1a3455841878166163c2d3835d11d223b445e884f106653cc2338aaa812f078c04b807f0b4e05ac02c822f1592025402c87e506f2163c2d181a51532061c186874f01122adc0c883b185da38da117c0591592016404a835d11da23ac42788711066216c4188ac304222b142aa8223804a2a620f1c09700fe08bc04a83b1144e163c2d385a30b5e23a44768875106628843448a0d03c61bf450986c104465a4a1d8c58f144e168c2d788ed106628843448a23063f4ef4506422f80b2283a111c57f01c6088a0c3d4e3026e141c1178a08812f01fc02c86bb0182061c04b826581660c4c75c409780b201fc0c380971572016404a83b104ca10b4563835d11d2427445e88e70b461f8c02c858f0b4e1fd48b88407063e23ec36080e3044610fc23184f310a910b602c8ac704f71a1456142658b4601642c785190349061e50781870b46033c2168a96830f333c512409780fe016435d858f012a030404b8187016610b475c86892e0e314c64e838d1935061e5138a230b46156413d409780b20254b83809680ff02540c384ad096a01fc2e082470e72046413245c1874629da03fc4b50b1e0254b8392c100fd143e07183d509510e66178834904ae044cacd41878b82016404a85a701820e642e681870b46033c2ee816a830f169c0b5858f0b5e23b442787390232143c0c345cd80b22b2402c85a702d6168c2c7873903490e6602c80c10b8202542c78399012e173406785dc8b9b163c2e680b30bb917c61c68a9e8bbb091c75045cd94460e3450a40979592155404b45c1ae0e0252287c0b329e625ac74244978c06181cbcd44678d12119c07886fd087e031c360822284eb28540598ab683c70d240bd82f903c60c9c13a446d92e20be43af44398dc6507a203caff17422ada1b8c3070dbd0ca60df95de8627)))) (q (q (ReplayFast.packedGroup 6 0x150c25a85a10b5623ac42d837d040e08bc11e8265169209ce0d28aae84cb163c15f8543096a16842d588eb10b6239c443837d15160c6418d8265034a26c454f42659602033c556423d95fe033c555422f857e12d411182090e62042c3414207ab46163c15f8543096a16842d588e9040e163c15f8543096a16842d588ed106623a484e837d045e2d2457881a50e5d08be34296c70e022bbc31e8a9c84130d44104830725fd088e1a88209060e4afa0e3c0892c1d053e50b8223038e00d43f3858f069e053c2d085430b5a239c468914729aa1d84a5981210252530420a8a148447071c2c7836d143a03042d085430b5a239c47488c9023252946898e851a22138c22a84fe842b044c5744207a13a2d1457694291685071e0e382072d5600d4ab3836d006a163c50e85430b4216b4475883110b6239c4438a1502525354506876105da0ad40ac821503720c3405a901e842b065c0dc95a714b1081e0e380350b1e0db41038a1d0b42150c2d688e7110e29ac52f821506ca559c5284215825222e43864207806a43d41b68035038e28742c785430b4216b44738887142650d45088a15141a1d8409482e3116d071e10381c706da2c2c2c785430b4216b401a83772b9a08546728b0f16222a8425981a4842b57342c785430b4216b4474909d04ba0d541048b0f09662c4c34284530fde2c44398894c84131f9c1aa8e3103a60ddc12e9587030a060c24086d51032319ca604207806a071c0a782072c9e13d2103c03506aa0c1c64c858f0a8616842d688e9213a09741bb87e706da169ca948e310ff22f240f581e705320a5c39885672976254c25582071b0a1fba103ca91152a28ec0d2c3050349071e01a836d143a150c2d39529023252942b38f3683871cfcb7741a591d620c447688330c7a4324acf95a682a709741ba896d03a60d54ac38462822b0de4071811529d1053e1b68a1c82773454983413385ea0d0c4b9412d9c620c2433791032add04560e882411efa01e42c3813a806b00d4b5540b186ea0c2412e94df06aa561c21192cf025a04cc09091210112054c08593df052e0cec0c18ca31c6100d601a80b0819f04a425640b186da289c05880cf096a2ce42a1822e8163289c25a858f057e16842a185ab11d6216c08a814f0162289c15f85a1034a2ac4185825d29be0dac2c782bf0a8612d42d085ab11d6216c476884f06a2022445580c72b0e059c0908133025a054c08585dd178a1ad413941a5956212d42c7868115e5053e2c78a27057e150c25a85a10b5623ac42d81a5156202245a58305029d0696058858f144e0afc2a184b50b4216ac475883110b60694558808916965a54182810b02b22e3409087312dea1e120d2c58f057e150c25a85a10b5623ac418885b11da21c45a58ab1168e071c57940b18b1e289c15f8543096a16842d588eb10b60d4412480b118ae3b4455882dd0112053e0ac8129160902c61b782490b1e289c15f8543096a16842d588ed109e23a4464835106da169c05886a918d63b442b3809b029e0a341478209234a3cdc054892f13e63d920a7cb4b09c634a457940b18b1e289c15f8543096a16842d588eb10b602c408acb05025212b455840b1944e0afc2a184b5169602c4124836d0b4e0c1c55883051f9e58742b58fcc81632d344d68af2815b1de486a403581620d4c01a835d0a86168c2c785ad11ce426c9cd80ad096612d45108a15029e284412394e92a120b0cade40ad86ba163c2d185430b5a239c84d939b006a045405682750d1a2a7a056c1150b1e168c2a185ad11da213c06085a7015a069405994f303863ac475a84df01ea10ac209841f01062da20e1c8e910ea239c84d93c306460c640f28aaa834b163c2d185430b5a23ac418885b11da20cc438884f06a62b0c1d28ab329d2088c562830b042a0692056c58f0b46150c2d688ed109e02b405994f31d623ad498c8dd50116134c55140ad86a6168c2c780ad158a0c2c0d2825d29a61d3c49640ad8b46150c2d688e7213658545598247179202b208ac58f0b46150c2d688e721364e6c1a98a0f142a070c510851f0d1253a41038a230616045410ac25d1b29081e4768833063d070e2c785a30a8616b4473909b273628545078353141a053c50882471792531c509414f86a6168c2a185ad11ce426c9cd8a152c2a57fc51187610616053c08aca0d141e284c9c69690816300d41ae85430b46163c2d688e9213a02c425a8a0f01df4fec51240b186ba163c2d185430b5a239c84d939b11d2427401a80c105160e3405886bb01de11dc0c98ccf022a2b0c13d830b28222f5c3f78341156a1cc4a7480dd04ba26620c9c265158d04562d18ccf15862b14295941081df163c2e5829081630db41ae8035018202c412380ef2bb65b02077c5a30a860a2c0778ac701661a3455740ef8b46333c2298ac48163168c2a1858f0b5a239c84d939b051611dcb0a80ef01622c0ca138ab6816311dc2c785a30b5a239c84d836910261b04aff876106de169c18580b1022a0974983867905a6058499d96f3094d045655a942715e103be5629427169102c62c785a30b5a23b442788e721360da440980b1158e02cc24784d31d6102c62c785ad11d24274a13834b0fe6070c54c4035832602c401a836f06da03bc0e8896d01c62edca7440ef86ba064c2d185430b1e16a4473909b2736) (q (ReplayFast.packedGroup 6 0x538c9818799026e319a222c5d315fe4e6c59941d383a611122b5c76b29b514d61ab95968a572b249cd8ab68a3f172c459858b0cee43c2279c59d2d25137e7bf8e13261e37ec262cff1111638a225ac1b91d8112ce7178e3307e638aa240c497090112b619692c4892f125c41b823c892f0fc41fe83ff1c7d123e72a972307d63922240d78d1ca511de09e8f2e88cf081c46b8bfc88c757546698ee7028a378a22ac62b02e1045e183825d171a2e5c8ac811714121e1400b92fc870b0b6c2fd8636841b5c7c106428d86860a341c2445389fa0ea497142078b4a081a21fcfad28563fe2215c85d02a910562a98d30882757a42ea43d3860a18f4500437b8a920dea1e1d3a712890e36224896e86ef0ba41bb437b8ed64e84b0a437786c62cea1b8c5a50ed64fdc87293a486d7165c342873b1ce243021aec4e31a710ceeae5845127b50ad62c982b486470d5c47e431f8caa1162173c64f0e310b562fa84a4859b1954352871e8597117c4dd42c38e960f2215ac7e309c64e749e142918b3615da147ccad0d790a3686382788517097414f420d92520832132d6751da908f6819906307f23952117d74f123e275a0c9cfdf1d4211747f541539f963f3422e8e94825b401c753845d202901262688958806b00942c694d50ec200d411e85a1014e04a411788e6806b00d457c8025006a0db40249529025a064c1328b29164a2cac58485430606054a132c6d3018a535436c879109020f241e941938fce0d5c7189147060e5354339879709020b9c1e986052add04b601295290259054e47c8a1a825b00d41b685a70a9e159c08c8f37022b044c5734095ab460092024d6ab2e52009401a836d00be029c47488c9213a54a40248095165a2cac2628abd04460824398810b21810256ad18b2880930094a94836d006a099402f4025806a2cbc0c98025009200d41b680a1015a312461a858d006a150c056809506c60db4053976d11e61b04363889d17ce51c408a4095812a23e45374115822a2f0a056c5430b460d9c3bc80ad0ae2536a024c23d025a150c0128049006a0dd40a9835704ba0c24584858d1b2a306c5034153806a163405388f3113a2c244af8ae6825b009401a858d014e239c84d8b2b118e2c22012c36d006a009459285430b4604b42b880ad15f104b601a80a711ce426c9cd8af8804b08f4024819306a61f942d180351652009414581530e9e04b4a69428b8b1a286c25f843e804b163401a8b29014e239c84d85d311d620c442d88ed106621c442785431656286c25f8025154909ee182846684eb434c26240498b1a0db401a819300be150c0248b2d04ea2e44584427598ba195cb9b41c38e6203fa024c36d006a017c05388e721364e6c57c803503260db402f8b2d006a029c474909d11ce426c2d18b290ba613140e1830b00922af42778ad28093427401a8b29098a0db455e8a1b097e2b4c024867715ce0d2c87b41c384ca0c1c55e86df15a502b69cd81290159064e2c68193006a0db40e18b25165e150c0538363140e23cc3b58779113a2cac57c970315ce053ead7814e83872c945978b2d0a8600820c9c58d038608f42a1803506da169c05388eb10b609d413d95af03262c2213dca1b15ce2f645524275847a070c01a82751612029c474909d11ce426c2a1836f069e0c3439c8d09165e2cb45698abd273657fcbc58af90ec21cc412e87850cf21f545cb88f7053109d611e8543006a2cbc59689b515cd070e01a823d03862c2405388e7213600d45978b2b2736585457c8ad3048e2f220e1cb2b014e23a446481c315cd09965958b2d135a2b9a11ec36d006a2c92117c8d1217d081e0948779217d064e1b783530e9e0c34a69895d125a1c44389825f04c21f543ee81910792159431884371252464c14e414f86ae1d3ca69830904ba24b209dc7432ddd03fe1aa8375061209749ef8b970532561ca6f8281084604ea053c5a1139100d663e803481370d547184035ad56029c04d803506fa053c25a836d0b4e54a4a1a80c1018a1b0407f94d121ea33a4acc874d092e152cbcd86770c0a064c2a1820701663ac47498ebb1d563adc7468eb509be185c01e87c907b60b347534207896a2e945614193806a0df40538ce906da053c04d80ff0e9a5e6c3028677286a152c2f1952921ea566406280c10f5212d45ed8eb11d263adc1bd8e8d092606cc1e18eac81ff031436080c1096a163c02f85a10a8616ac47488ed213a20cca6890f50d76064c10340a7ad56163c01a814f013603fc2a184b50b4216ac47388d106fa0db42d3914729aa159c3b09067014e5b120c9c91b0325081e14884f283b71e7411981db299a530207fc36d0b4e2f6c060854f01ef159c75a409b81365aaa053c1212965026e0a7803506fa12d407b8cf9228e53543158351057e150c1be836d0b4e159c833809b014e5b1460683db20b203fcab381ac81ff03fc3d1954d125e1c8c1df9159059503fe7e182a309ea1cdc16392770ffe1824666409b86a23264635809b23a103de01a9567006a568c2c7814f057e150c25a85a10b5623b4419837d040e54a4a1a80c519d220843b086c10a9608bc07b8ad901fe2b72117c30d030a2814555891b155d03de2c78543096a16842d588eb10b6239c443822f01ee2c0a117c129019e0d943868a9c81ef03dc5704207806a568c2c7814f057e) (ReplayFast.packedGroup 6 0x20040cb85d10fca0dbc22080c90b122b9426583cf295a029419f8107056213c42b08d9281930034b55836f00e60d4c3f280110b3a11042e888010b12065c03f818b0aae16c447388eb2136216c0c68179018e059c064812105ba5caa064c167019246343ed41978f9a093476841798aae062c2d888e7213611a40c640c982ce255c31591791e2502bebc58ab480e701cc03f96ab001a093454e80af06160322039c07f001a00942d380730f8e1f441268fef0aae150c0bc811f2aee05844e84179aeb205e20c6ca690ba6298a0c5c4b90976298a0bccc2514c2172c60f41498d9e05240a18eea80e7093454e8e1300e5032626f8ff103660ca2057cff109be06f47ea40739efe3f540d781bb1f5a38a40379126801b01fcb55800d06a20dbc1248397004a33fc35584cf2c820b34638871f257a178492287cd0416099c97182f300e61512006c07f2d5602bc185836f072a009454e80c9001a0ed4b33865b013102be03f8025019202bc54e40c9a67627c46b3400d82f2062c0c684df001a003c2e4839104d203220bfce031c6e04fc6f840c980064dac0c640af815e4c3c04c865b140902be4328e13185901fe03f80af2d5603242c682bf29a200d409180a711d223240bf82bf0b1a029c47388d10a8616845118a1509c605d2064d6ab00fe02bc06494d1006a048c43482bf0a8616841be8b45169212fc1398580819301fc15f85a10b22150c2d688e9119202bcb5580c902ff08249fe822281930afc2a194d1006a01642d39599019105d6094876f0a2d032609180c529aa1ba4aa687a322ee1c8c2b38fc320fe41e406481b90366397c0bf8f9a82470df4186913b286a311c3c18ce9013225dc6a594df2af25dcc12f919280ff02bcb5594d1038a0d3c06294d50dca1d8413a82dd060e49640ce807f10d2048c507819714ea05d451d4197869a4e3c5114123a9aa1d840e581970a9e048a0e5c4bf1fd6132c35b41979762314c0bac197087d048e1be81cb03b6048c25f8175034a16c2091c123158509d6b5580af29a2245a137c4bf0e89076e55b815d15fd072e562815d168507161a7837d061a21ea0cec62b06fa076a0bfd0dd261505d60ae8a988247072c1a683650fc20bc4619938f274a15e43b08931127a223c40c887905565432065c5410ad5032639d8aac815f31f406480af06ae00d42ce97932d26032c5a58b47024600d42208b390b3a5a4c5a58a272f262d1c25f979911da213c2ac836f0fca169c2b3957b02ea432c67a8731229202a40fc85a90d0505d62ce9793168e289cb498b4b159233745584123944e12fcbcc88ed106623a446485590b3a1f94220858909c2163409186c1174a1bfc33b863b19622c8c39884cb08a5048e25f979911da22ec42789911646343431d80c708de1362065c0af019200d42ce96932f260da40658a230b1a043c51040cb806a1674b4997930196048c2ac85431669048ebc9859d2d26032c2c685cb2bfe2d0c3b58b328197153c2c685cb2bfe2d0c3b0876d02ea2bfa064cb15006a02bc50b851f0a6a2c3a057d6ab038a0e4c0bf851900b200d418680af04ea28541cf84cf14320264add8cc5141902beb1f851900b200d4057854f06d2168c1cf84cf0b1a5db42d686c111ce23b4a218d6710f222ec06383c107aa0eec38b863909b22bdc55d8981154502be2a780590a120da42d1858111ce23a484d909d0ba620446158aff168a268c56187770ee61b043648591069a5e2c4c8819d0bda2c742e1808b0976273c42980c9019602bc091417f80be150c1c98369006a0c3413784390b1a0da40bf8a2084df017c2a1839306d200d4186826f0873169c2c6976d29b61b043b094431ace038465a87db0faa16ac2b2426f80be150c1b485a3006a0dbc2c088e72136204461584450ec21b04137878502c21104252962709965d921c9c393169a00d45138519160a0164564836f0a9e05745a3839f156206d404c8b9a8727017c5138b4d0b22029c475885b0a8610e45648ab101620e4a21cc591014e23ac42d88e9213a150c1a7978b0e622ac408b8393819e2c1213dc76b0b1a57fa0e2c27b038a0e4c02c824900be2f2405687a12dd22c021c9c0350b4e0e4c08f85d50a9e0da401a85c1087117562d18a251446341450745c189560da42d184bb08821634bb685ad2bfe1b0447387612b72426c0ba8af7272e2c7a21cc0350b4e16c4473909b18561b042678d6723ca419a1c9c369015a1ccc2d188e721364f0c4088c2b158a2d2458087610d82133c2c8834d07262f2433c91f7288509ee0e285c10b46016402f85430872250c4a38831119a16045108a2304f628322e0c5a30b822fd22c0c5810b6109d65108a25141e09d42e945c191ce23a484d909d0ba62d0c5a28ac30e76274a2c0c4bf13c616b221cc3690ba64f0c5a141c5838a169c21c80590492347221cc035069e0dbc2ea854f1696289c5a68ac90b1a17041a684cf08721cec2ba93a5097624c449b8b2310f2232c4e8899109fa031c11986c10db60ea48e0955107760d949718b050b02141a21ccac916962d341a684390b61175602f85a1159217065a58d05169907165a58b47144e12fcbcc88ed109e21c441981c5156116ae32d84cf0e922ee493d88230e2d16a64f98f48838b22ac044863d060a07122c7c8e911921406a3e85008aef026472d457186fa))) (q (ReplayFast.packedGroup 6 0x44c2c688c90531089e2ce835328fa044c11342998a9e140214ac18d144d09962c684831689078600681e115b908fe2c484e10a01089e2c6873309c614e44d4418dad5643d4113818c8413288c1048a0c844f21a401a418d801a03f40068227031a017c11f8b4902321afc089873f1e81063600695a30a86099456e818d2a5250d42d88b030ec2239c12b82e306ca04a441c426584ca2d22149c2f511b10a160c58cc684f71f8c3f08c9e84eb0d240bd82f904f109ce465813a8317062c5a5876f160909962d08bf50b1a1cfc93c96ee849b4274b63420da6e60832121c2fd082908e619c8264846f16541ae42318b4a50ca117c537092d07ce00181f284571bb4287413b8b2a04ea113c26b0019074e05b81d2844b0dcc11c42238b1a1a02110d4e9059d08462bf866c80331fa400c40af815e284a088c73f09ce0444a00420b8d0e3242104c73f05f507864fe873283b7133cb4341cba7522c0a0e2d2f903de48920dbd11b144506965e38685179506765138a13142e0bdc511419786c20d8c56f4191962a4e6c57a418f95e64e6c570418d968a12fc512418b8ef208da0bfd1732f1505e625f8b4682eb0a145ea415d85264a9a098d74f045e247c487890880f301e401a40f7925203da083c9292e7101e6135800d2b1601e2066c3e920ad029e2be93d280f309ac00690f504d60034053807906f2169c184825d09de05ac1a78397241e1a5c083829900060332091c7cb053901e60538079061a5aaa03acff100ea38a208fc14902fd01e6135800d0b4e01e436f816a80f309ac00680e304d60034a7485a702d60d3c135800d06f2047c03c810706722d4a03cc26b001a0de40c880790c72169c0b5834f072e029c27986c1044a08ac61e95510d263fdc2ff85fd240204c4242854f095616c447688330dfe2aaa08fc07904d60034053811f06f22d4c3a4875109f2189cb13411f814e1d243a8826b0d26003203cc26b001a038c135800d29d2169c0b5834f014e09ac006837900f21f743ea8525220224bc929833904c256a41204079823e01e4926921f0c5e589a08fc0a70e921d44135800d06f2047c8ac818f12fa1a4c120411f8e921d441bc892f08821a4c5a9850f09f1041e5cb925281ef013c14f40a7806a029c135958b0019029e135800d01c600d4135800d21ea09ac00680a729d1033612e834f044e2822053c107014e1424135800d0b4e159c2a780cd1b5a42e42d3816b24b2141c11289570441033605385090a9e169c2b3810704d600343d094cd125e3b8c108816b25120d3c12183951cbe02ec07b8eb500f203940664107814e14242a640f78f6a494a053d6ab01ee029c135800d01ee562c1b640f78b4e0afc083836d143a03045ed81e101ed041eb55834f04d60034083805f0b3a2004a1187530e96038c02f869b02e2183c2d3856703c22874771811f0d2648da08fc44b08e211e48208eb5006e039472f8099085e105c1ed907920b251ac03192ba820f09ac00680e329c609ac006810721ea16342d3854f13a215b404c86651dc6419c72f907901d229b2083c26b001a038cb55826b001a0de40b3813529c6047c87a854f020e0e547f741078956041c80d812320f227443324123838206f472f930b1f35047e2d38490820f163408341178ca210ea087c59f0a5d041e55885f1155903367718eb521023f0c153809d00c2187c06640c9aada1782058c5c90b8a1e9a056c7e724bd029e00d805e812b4d240b8407f8e361c7432783ba80e7133c971401baf260252006c00d15965aac039800d014e0094508801b09e601fc32e8543019223ac42d854315be02b456680b1153501fe2a7807e819f2b7c56c8ab312fe2b72053c035001a01ccb55801b0246071400dc0a7004a029c00d8a11019e032456d88eb1062216c476883310e2213c56f8ad9097e1732067c5590a862fe2064c5b1097e2b6200dca110a9e03243f2805915be2b6c56c85a30b1a0a5400d88ed159a213c28394e3018e08cc686899115a1029e01a85a710d2032408f85a10a86033c0838591014e239c47488d111922b6c271835d02ea042c1048acc820f21a456e40cf8b4e047c0678a5714b2296c51f858d085a5e42067c5a7023e150c03f40c980b2153c508807f95ba2b640ae8ab280e75344006807f15960094bc98add0b4e5e4c039811f0192164405388eb10b6150c1a78a1115be2b6c056876b159a08c4183855480e75e4c0648add00b22acc56f807315b503262d397930192047c0db854f0b1a2b742d085ad11d242741a78ab315be5e2c0568731022e2b32064c519061a0e7c04c8a1115362b3404483b080ff003463e8ace80e7168c682400d80fe284c064807f001a00d403980cf06fa0afc01a96e1020e2bbc57684bf034a2a72067c2bf2dc2041c475885b2a52150c54e80cf15c1041e053859115e1032603f8a13006a01fc00696ab10d201cc55a8af10a9e057457640af95e22ad451a8aec80e75344006c07f001a01cc15f8af30a8609ec5774073801a01fc0398af306d202bc2c68a63021e2992057caed097e174c4a388cd2f322bba039c00d00fe31f403980252f262b8a039caf30a9e2bc42c88aef0b4616b4474909d0e7602ba006c07f001a01cc32e8543019229a42c6847514c5032657684bf0b1a2bb41d28af280e701fcb55800d00e60d4c01280110b3a) (q (ReplayFast.packedGroup 6 0xd8c2cc958b088220ac5598039223e26ec2c488950cee363446483a926ca04ca14fcac504da283c113855f29da2af41d184d515761544258906684db089c50782fb1572095c5648ab513da2b1cb0c8363158627fc55e974b1126226484d884f053e2afc28c8ab705d216549eb867704da532c4e880a9117e2aea14fc22704ae2b242d283071026058441f4207956e095c564852b1286234c1034257844e05a455c829f158a0c0ca6a876104ae2b1cb0c938e84af0a7c5628ab906060e24a6a8761112e20c41be822706462ad412b915727722afa12bcab529a22ae414f8ac506060e244498887156e0d7c18882571faa4c74127429fa9a22b0c55c8a0f044e31e4a948abf018a535455b86c10ec204a417490950f4a225c55a885b13da2b1cb0c93b1157a33cc14f8aba8463235c118430d8c7a2f4ca83430795861694113816929d22ae455985b329e258641a18ac513da2ad2165c22709aa2af42c980c105f62ae41b18abf0a7e0c1c55d8563138e2b1c75a82cb20cd0c1e0b08121044e135455e8abf0b4a283c29f84e30756022c258830d0782129c18386c108ce2ada186c51511aa1012183c227141e2af4258808b0756058426a84a308921b5481d80451cb50bee0b4822683df110426681ee85e74d8427841ef99b607bc252426d899a166413694ca85cb1664971425b9ebe404409f8f2c841702042dd87d9114505d60ba825b0d12082a12dc25b191d0b3e55e868716590b3656183131651016e02d82bf836200aa15cc5a527650aae2fe86030e3d008601081a6854f371ca40420f8c6a083a14cc3f505310a7e2a3972a801b00344424299801a303a14ac00d181109d600682b884df00342614265801a2cfa131c00d099108fe00684c6847b003457e422f801a2cc2115c00d17a1089e0068ac0844700345864215801a2d02109c00d163508260068b2683c3003457541cb801a2cf20d3c00d143d068e0068aa8834300342604191801a2bf40c8816915e906460c8836303422c120c8c19116060d1c44b838683430644581889721ea447c5664191801a068457a81a715fa166c44b81a303962c040c894710dd62ada0e5c00d112e068457a81a715fa27b4b818ae0834f0d841b18acd21ea2c120d1c00d15ea2bf4a728b0113da2b84b818c7906c62c120d0c00d02d22bf20c8cb0529e22bea0c7cd51037e32ba0c6d03d29523e5a06cc0d90da9061e5978b09165a2dbc57341819e5a0f8479141798bf24a6a099c4ff276a13f2088c7e90fd605c207ec65906fa33a205ac0b527ca56ca06fd5fd05da29aa067c59b10f902de195931a815f01c41ec409789364d82042c481045e021411e83f5207902162009756810738747e680eb1d2901e600681a680b31e044c540358e7e14f449540258a7a533c8c08236804300340c0401b85ca084a008c5950e861f84008888d10aa232c498850508b61fda008c5950e86113c22688910fed003603c800d031a025c00885910fda020c2d1801b001a06345098aed015e12fc15f85af0a72239c476909b109e063c0108ae3004a00d44e580c711562a72008c01b15e2153c041801b15da021400d858d142612fc02c8ab52ec22b8c0c68025001a1104b83822b15c2004484b8aee810b0634012800d2d560d4c2ce87e5088253a48a488008107006c0c68af28037153c00d403583a20d443aa81a31a961b34041401b8036163401a85a30b5a23ac42d89b5144a044c6738aae81070dcc0e8835113aa0cfc05c80b704c6037c0d08026806b006c0c680fd1699006e2c696ab06a600d406785a30b5a23ac42d88e910fe020c04282bf0b3a0034089801b19ce200454f81871531006e00d8a14810b2a242ce818d0e66239c474909b119206441a9858d0265020e2d395e70b1a05e415f80cf0b4600d42ce800d0b5a23a4475887510fe232442d883103965aac1a980831002101c3988abf042a09d45534083806a112c15f811319ce2ab40898ce705fa090c39f8d290e5a0444ae8815b0f72184c2f484e501060214ba1946b12c22a6445088a9105a0d24412867b0155072e0bc8035001a287450b97931442101c4758831041105e6b55858d006a033c2d1859d0b5a23a44648353026751f4b7740cf98fa00d40c68b152f26289c5a3826f031a289c5a38299097e15d41118ab081970de436a81a321a21d0416d4097ab16009200dd65d012d0036b5580cf0036032c00680fd15b9033e0c681790b46009422081330396063401280cb03c20afc06782270fca16748584227831a00942ce83530b1a00342a781130b1e2fd20f0c18d004a032c006822703c1072e0658a10826705e42d180cb001a163411f81cb17da0d8c099423f82f2168c065800d14a2310c4af41cb819616340068acf0b460d8c36e40cb8a9e5aac11f801b031a00942c6829502f20da42d1800d0b5a5db4aff88e90d821d84464909d2886359c06380e10196017c4c880fd164212ec23440cb8036163462c80cb039603f42848b49022650dc65a830b2c0d08fe0bc8c15031a0094b55844102f2003447488c90a9e163407e811304ca1f941a9859d047d0a5600682952d56006c07e8a24852b05e42c68483144105e600680fd2d56063401281792f262d320bcc18d169a0a54b55818d004a16743f2800d08821624270829911d2153c0bc85b085330d4c0c680250b3a) (ReplayFast.packedGroup 6 0x2b920a3c6bf023252946318f40825f04640a08d36820704bc08181470116050404c8e2e828f1afc08c89971e2a264c58f41418962061a081c6bf023252946318f1480db0cfc03681612b4214cc414872b020609a408c91bd021d04be17e82f51621040e0368161039656842dc8d21067e135426880e302d231847188103025e041e08381410fba026412883a72c023e7c0cc41418ec614ca097c27d01320944231410382ba09fc087406d839605a400c833f18c2538c25484a72c0a059c22484472476134426a812f026a009c081872b018a033c03681390b8a1e2431283b7062a5964b4e809904a230b41d395ad146104e63cf81710312152c04c8251044e3dcc55140cf82ce538c031ccbd048100660e5859b0032038c12084a9094e581422385bb0a5a18cc0b94019867e006412f95511c62072c4f688fd02d2166c6308509019e07749e78063094e128484980db01c20584158858319565684014839d04da593c148855d2cfe05dc0ae827f13f2183c122813906263e7c0a6825b0282051a0a6c4b1097a2ca20a3cf1b027e3d520a0c3e107e6060409f8f5a827304e480781411ffa400c7c08d451f5d05061f0916f115a44344788f8a827340447a8900b20023ed47c283dd06ba52a2031c1cb0032033c0ee95511c6227b413581690b360cfc63085090b76134413690ef2c9e08340ae827f0506347c34e860f028212a4b028167089248ec036842102ee00a4122813900c6051c8059001203a3ed40ec8ed6828f403c1f5916f115a44344788ec31eea24d47c34063a02e018c8044139828e04e482c806380c63b1476d8ee52659018e03183cb115a22d4886886f11e23ddc93a8f9882733b8482b818d00c604e20a3c14d028e3cec75e8f1f1dee3c9c0ecc3df1269051e0a687b718b60fac1fb8f1882830584087c10f0282051c0a68eea82831acc79b410fa0363c5c0a08f52819f38c40e589ed11fa166c63080cf069616ec13690ef0ea6173c35c810f02c207621a5c1cb0b36318425384a1212605842c1839d21de199c35c40cf8396318419f8e3113da05a42cd84d50b7a129c250826d21de14dc2ae81610b061cc413f971f073a1d8411c80ce8627306453c82e914e508e611c8313162108e618182f115e9033e060812d16122f3459540198396166c19f80cf04720d2c20384d50942200487780190dad101e0e5859b18c2504a1cfc0c1023219a41888ef91d2a529417381148697072c2cd880121de006435742398396166cb8940cf8396166c630855f073e2004877874d0472033c3c48ce304ef05845b942398396157ca6496fd0b9e1ae436b81d9293e0584923826883c70edc30381e2839708e401081e10696101c09b816b034e072c185878d13ee044cabb82550e86084c13b842d85f2068a13bc27710ba57420e5c02103c208e43f681cb0e7a046408986bf1e81105625b86c71235101e1c28239110208f2202d40b1a690e1601081e08473069c1328239070a08221d8c12f1ac10e1603c836faf2605aa11cc1a7047201e2173c0b3026508e601081e10447579c010822304ca0d4c1d882490d5231ac76882e70eae5b0c12495d706de538c09b80e12d9208e40d4838487630d4c22581a7004204cc06080b303464e3417c817b1d161eaa1d2c47304950b9e3548b7518d61d1c3d685e105cd0e7e2af89c6872f164cb06889487273da4733813d1e790e461c88ddf1d9a06c47634391872237640d98dd6872306fc25a438386da0f9c72e43739f2a5dc47768e1486db0d9406683fd07ca3932066c40107fe03321b2c48f2e46100c1f6905086bb1a4442f428b86aa0a2a17dc2fb194e21842ec435187ae0f442b4434f8a421034a434349a6c25c52194c32905fe0bb461a432997020ba45b8431385fe0ba45bc4297852e0e0c18a43078b2a2eb217dcca705f60fd41ee8e4c85f738fc1f4902c85ef422c84286fb20e10b2e0fd8d2e816b02d43ee423184624f0a152c11315d90a7e1b1942e84db166c491421d864e0c6c152821c84af095c7108e2484af25041fc83ed1fad089eb7c82271fc2100c7f1422787da0fbc7f64217ae3e35b2103c56309ae271a099c13304ae2b241138169141e2ae41b1834305ea081c55f82f7158a085c29b8563053d085e0998207157e09ac08c81130a7e3cda103c227040e2b1c1368ab7026e538c1658217158a271c24a9246842f0b2c099826b0226154c10b42cb8266089c0b48ab905ea0d0c12b8ac906c6283c29b855d053f119455d426d840e2b1c099822702d22ae417a826b05460464089826d0abe0c4478b426d8266089c089826b023205a455c82f504da2b1418885531e1909b60998227022609ac08c859b1e6e15444158aba840f04cc11381691572095c5b78ac88267283c17d8ab904ae2b240998ab5044e09b45618207158e166c1ab880121de1cc433b83030aa65394a788bcd11322afc3b0876d10662adc68781370bbe2aea136c26d040e2b1a136c22709aa0bec55c8257159204cc55a87e50b360d5c40085bd21de1cc43a9874b0a6e1a542f0830329e22f3455f876d0c922adc071973e840f0bec55c82571592546c099c2fb15722ad412b8ac9044e2b144f68ac704da0a7c55f820706ea0c2409982cb170a4b3a099cab5158a0bec55c822713da2b1c136829f157e081c184853f09c6165426a82571592))))) (q (q (q (ReplayFast.packedGroup 6 0x13542688169065e3184127812b06b61aec0519563026e06b40bb81472dfa1e2409c41479622156c7f7412b839605a41ab81190256058404c84628257072c63094e309520e7c223899f0e9a2ea43fe971f019f2c1c2a8814680db0064198804d020e072c2dd832f29d2038cb8382410a5232f2033c0190662013408380cf282e072c00c80670662013408380c50b761354268816918c201b4095814d0f1a055e41d8176829b04ac0e58019019e0d5408c8067009a16ec26a8157029a34f20abc0c5039605a408c8c61026e19a40c38f16829b072c02684d502d20942095c1cb0032033c1aa8169062e072c00c80cf06aa0cc4026810702d21e34187406d8032033c1aa80670662013408386bf0f8601b2083c1cb0b7616e413b853280db019c00c80cf06aa072c02685bb0d7e5bf43ae86070bf6046406284d509a205a41968c6113ee05dc0c3806c819f019c0e5804d018a16ec26a84d102d200641978c6101820d6c0518121026e0584b028107019e093c095809919ad04ae5f5834105ba0a1c1c0889710b604ac0299131044e05da095c2dd010205642a88176820f00640e5804d0b76028c0b09605026e0cbc63084d502d20314268800b2496013c067824f04ae05da051c019065e072c630804d09aa05a41ad85bb09a2002c19894e9049e34f40ae924b009e0a2412b81070a3206047f74067839601342dd84d502d20064197832d06ae25b408c806700320cc40268357065a0cbc4b680a3039616ec2dc8169026e05842548b73088e267c3a68ba9061e1f72051c1cb18c2046406285bb0b7213540b48067026e05842548b73088e199cb1486b90ff9019ea74824f1a7901360e581690032318428484a7018e038c0b095a1018a157c02680a3029a3d8c838905500ce18641e588b110ae04ac1aa80c11d6206dc181901505123ccc09e954082573d8c08c8f331a6e03e418882a3025505360a6815706aa046435f8c1702823cc20abc0c102623ac20a6c32f065a0d5c4b68119018204c473e814182262b8a098c2e71611028e098835702325294799404d894e058400c83312c3e12842c1839d0ec2072cad0855d0abe14dc06280e302d201340518131944604be50b83030cbe02964288a2481470d041ab8119294a28645118a170606197c79483e717450136253816100320cc4b0f84a10b060e743b081cb2b4215742af8537018a038c0b4832f06820cb4630804d06ae25b405184b116562c24181865317460fcc1cd8ae6814704644cb80c11d0a0b9c58b404d8396129c0b095a10aba157c06280190662587c2508583073a038c849816918c201343cd879302e202940518b1f025e0d5408c86bf132e264c7a0412f86b6030412786bb03123a847f98f7f05ce2682051c1cb094e0584ad0855f018a05a42ae80190662587c2508583073a318484980e3009a1e6c3c980a302e10296253816100320cc4b0f84a10b060e740e58c6102d2424c07180c52b42157c2ae804d0f361e4c0b8814d0147028c38b871d0d4a092a051c1cb02d20cb42fc82210e360b441258355062d0136333804d06aa1af405187170c4a198a051c14d02ed013608c83110cd205044cb8f16803303140978019067a072c2af80a3031a58b40528b732dfa58140ab84a9088e05c42a5844912de08440b484d509a204d409b833918c20134098818703b22bb45878b4716de2d120ecc1e703b22b9a0f3c1e903ce285c5128b6f144d07a65908b0716de2c8a0f3c06d011601146f84187830e0a9408981d995c62b845798af106ce27fa0dace690dea39aa036c06d1e323c9c1fb8f2483330b9c50c406d80da3cd41ef8f1e80db0fac0364131831234ea026c54b2496013c0268119026207d430686bb03a205da0c6c161014505de58b8173963a2c1c5f589ff164104be0e580a3026e04bc0b48314825f02940518019025e072c26a813702d205842dd82530952581465e8449088e08ea097c1cb014a134426a86650132028c09b801903a206d40b485bb04a23eac1138b8f1f3e2e54a4d8b58814b0c94051c019067a072c63094e902ce03140bb961f0942568405285830aba0e7405187630aba44c42af85090de604bc38d81e903ce47dc04c94b91be6199c151815302e606347e08f9520aa06c476c418d831a3e4c817829520b906361e288af118a08fc04480eb1db23a4a0b9ce691c8e396c7068e510916386a0a9c20b11462114723412f8aba17e4a5c40a381461c5c916871c81470cf4b0f84a10b060e740e595a10aba157ca7480a5212603140b48c61031a028c1dc971f008a04bc5108b1d0116053472d40a3814607ac0978a21163a05344ed412f85ee2a1437b86f92105028e09790ef02e6028c3cd8099062a0bec5c48f9f02a504be063809905f604ba0c6d4e9039605a404c822104a213120bbc1cb02d253a40b380e109a213542dd825102ed06062a98b1e82ef3fbc7a58d3d028a492c71441479fda270c7f04019839600642c285872eb612a42dd8c76825f2e545188b8f17262d6418e8b88820712dc1738e7c80db0f8478e4019867e072c0b4806d0abe16ec2db84a7094205842c1839d00320af418a4019867e072c03685bb094e05842db84a10b060e7439580e3018a15742af8169003231840818e31221e46b43cf862501320bec08f8281048a2a8a081c0c5039631840818147025e) (ReplayFast.packedGroup 6 0x1aa40a781690d421a5421187db0ac6157cb8f87d50fb60464a05809902ba52946f8801b011a28320b9c0c11cf237947878f0700cf0fec033415d8132030408c815302ba25ac73c8de50116019a0aec0c1011209145e78dd1234e2f04033415382a60bfc17c8ae282a72a7417a8aa08127032435486a70125032606493cf02b9032603180c92f26025438b84db02d503260a990ef0b3603220a9c06302a61c5c1a984d502d5058e17c8a5e82a7054c38a816302d6166c96d87cb0b79058e32a864f02c605c40a9806328465e6c123838f061615fc3e587bf05a60ce433a41638e8e1c9c2be87fc82a75c440a9816a812b193c32a8063186e565c3a3832f0129054e03184d50e35018e3f686f300c601e40a9815d98ae05aa0a9c06306de03263f686f300f2024e0a7806d0232069c06080931d0901b608981e080c7166ca6480630e061f2c96d40638ac64f3c4f6859b00da30dc96d880102321c1c19580c900c6265c03380c11ced032624f862d2f1e059a031c56300da30dc96d971f00c6026417d40b988c2117c78d40b589aa01e2031c06300db1d1c3a685e080c71c14013d79b25b605aa00dc0271642084c00d8b1f13da04645728113143202646f880891545006e10980631646006c58c816929e22c1a00dc0271642006c1ab82130b3601b458e826d21de1d4c3a583c90bc20f5400c406d8426009c590801b0aa601b4398826c80db084c0b48b0706060c34551401b80c62c8c1098169160e0d8c57297031126225484d88c900da2c7400d8af72e0e2b449f0856f0aea2702036cae50426009c59093cf0266006c57b94e303b6030403689972819006e0318b23042605a458383632e06224c44383430eda006c471965d15a1018e0138b2104260b14583830329aa0df43b0832315ca0e2444b883100c62bdc8ab93b91631018e0138b2104260b1458383030b361bac0998389112a21fc1be832307322b92013c027160e05a410940278172009c591806306be455c57b4063804e2c8c05c806315a231e4abe8b1e80c7009c59180b9275a0572013c36302a62bdc01382eb163d009e013815315ee0d8c10980b90fda42dc2af806315a2447c449889521364274408880f0ade1b0436382e9189a1fd458e87310cee1354a6494dd016a1c5c2be81610f8e14c2031c02702a62bdc1b180b914321fb485b821306f2535c449909b101e3324a7480e30d822c5c03195210265009e0a98af7107a02e4109815315ee1db458f855f0ec2201c1bf87ed02ee2b440c08abb0192009c58b81732992058c6a94027866a084c2af879529da07a40b1816515ca14cc0e981ef07ae363c01341819432447c44980b90426157c0a98af70fda42dca908c23162e53b458e40c9817205dc568911f11261d84109815315ee1db458f855f0f2a201c3f690b706fe032458b94ed163a07a4363859515ca08643fa81c90cee363c1d885448193054c57b80b902ee0ba4109876d163e157c3b08039100e1fb485b837f0b2e05cc62687f509aa532439886770ce207a42be80b50fa62b94ab6865501921f0400941779432084c6648b172a4231d455d95d71639054e05c81532e0e2b420a9c0b906c6447c44a909d02a61e340aecceb163d054e05c8137100e0dfc3f681e9299e2b944728b1e817305740a98b2306c62c6405c8b170b2e0b84a8f876b0ef21cc458f8af701fe1d0c57240b9842605dc58e84db02ba1aac2cc8b1902a62c8c2d2836319924b8ca658ad10172447c17088930ed6426c58f88130d82340438b41779632054c59185a506c61fb485b82130b6627fc5688cc9162d057658c81531646169450c87ed216e084c0999521162e057458e85b319922b420aec2131432054c5918b190266548458b84db05c21bcc1b185a528e2224c84d88130d82225484e87750fda42dc1bf89850b2a1fd4ad986770cfe1a7ca7d89112471054ea688b190fce28643f690b704262c741be81532a52031457b94d50d8218ac1af812929ae0ba43b0877d2762224c3d28b17110e2b94159825502ae2aec6998c2129c1055e2ca894e82a71fb485b9519163d05363a692da824b03046ed410d81220264038843281f7049412c810d09d203ea0a3d3c1016d04e61b483c31029032618783150f8e1954064407980f205aa097c5492031024e1738093045504ae3bc96bb06360a7a03cc265004201e411e979303c20824ad18223042a3164117407980f22882066c36506da03341c18e4a820f1cfc5a440e18b9226fa067c59924bd028e089853f19cd024e0d380b3041101b60ee806783322c5a01bc03708ba0fd407592e880c7006429394e303a2018a026c61b24e900660e58019009a129c0b185bb0eb501360b280198396318400c832d009a01b406d80e101c60ac4033842109da14bc0b4922f018a157c2ae85bb227a0464144809306ae028c0a98b1f025e0c0c9cf40a3960e16ec0a9406d809a0e34254406781b635f4158404d80320cc4197832d039631840b4804d09a213542dc85bb018a041c033806d01460d541ac81390f1a04ac2e384470cea5b8c1658203019e1f1c0ab413982321afc60b8f4120fe265c2ad8b1082570064198804d020e267c2a580a30f1a072c1aa811906b2019c06285bb09aa13440b48c61030e076458740cf842e033a051c06d00ce0064198804d020e072c06285bb0b72)) (q (ReplayFast.packedGroup 6 0x964144902e870739441178e46846f08dc82c4381892641f2196c47706590dbe1b790311c760964814436f86de0a2411b904e86df39241178e5286db29fc2b44367965209fc5104365869a38dc80a8247044a403c90e901e86bb40ec72d828320d90d6e6f6823d1bd10d4e1ad835304da09a4719435b9ffa38bc141901086a738ac1129000869b38dc803826d20290d2e7af826d1ead0d0604682871ca90cf6181832f11e9048e3e8812286770cec11582471c8d0cee728826d205d0ce613482831cad077e0ef8700820f041c5784335866a40fc1139042866b0a0c14490768663050408c8c171e290bb61988aa105da2bd2198c2ff05d22a7a167d0131c6a091c80642cd859a04cc34482ce865f0d1409941b5836a035408a94a5011609fc72d432da0ca414cbc78f60836b0354898832d1cce01b42dd832d01aa5c7c898806d0b72532415281b509260be2196c08b29490c9683c822520cd0c8e2be945a863f0c7c820906704da397a18fc31f20760994723431f83b20a2472d426b84d63f6c7f3826d1c490c760458158844309f4110431385f20c4c12c825b20f10c6e72d823720a90c6639196da81b71f9c2cc84410b120314a6a851d093e18ac39487a30b32133427a80db120215a41d792cd265e003c6a580ba8627394482a905b0b76089c82c430d8ac653b2171c41b08323812155c55d29c104ee30181fe8147028caf8813a831b37dc3e88dfe80ff01fc18f818c8127024c5b682e316c506360c6871d05561162180ce670502391a17cce5f1cce095c72842c385860832135c26b04ca076470f426b9c460a247ec423f847e0a4a006c6fb0019060631081808493019c297423fa30e08fa104d1630343192c0d041e1a30e09ba0d3d5151291068e1a18512823b04740b481a6821b0434042411d82d204720bdc549038d04760d1811d070a05ec1248132823b0e1413581e104920824a9c830d060246d408e81a305f201b4777430d8112068a180c385183a10b47044209899e07861248209018205a41ca802105ce068c0f082f91d4d0bee2ae83cd03a508260b4820885370bec14d42fd87b2036217dc8732ad90bde5a785631a0e137433582cb13050bae34482ea844308843dd42eb82ee0baa177c62d2f010bae10c870085a70d3409942d188fa0a4a165c72308a90b1641a8388857b27fc55742b5896e1a149de42b38b262cba0a3c3350656051a14cc3db0c8d09be1ed826e84c70f6c131423f87b608fa14ac3db07590a4e1ed83c685230f6c2df41a187b6068200dc40900350a261fc801a850f18fc00d428387f6006a140c3f7003509fe258801a84fb156c00d4277897a006a136c3f5003509a61f9801a84cb0ffc00d425f8a76006a12dc3ef003509661f6801a84af0fac00d424787d2006a11ec3e7003508ee1f2801a846f0f8c00d423187c2006a117c3df003508ae1ee801a844f100c00d42258802006a111c3fd00350886320801a843318ec00d421786860a4a0ccc53d033100061f3800082a30bfc0a8421586020c32082c3e70209084e0188298818706fc061406186c608c2026c061009905e63818178842314a4691420d84da0082105c3230041080e4f6802083eb165c19d41ef8b4a0ad2024c55d009104160d981048027044400941e982221d9a0f3c1110a19076e17f82f505d22d8205ccf2f017239f20ecc3f10035075e2a8801a83a713448b0893e8397006c04c84b10aa233da045c08b003506b6343859519f906661d082370e76165418c88cb126e1fca04bc5b7012d063606c849f0e39062604b83d881bf0bbc06f96651ce5061e2888df6830301a44364085810a10f400d4177895e006a0b9c11315e50576301917e8003068400688c3000252ba0a9d2892b9d0536351814d0775053e7168f4d027a3c220a6c1112dfd037e07480e71ba10236046801a819b10ec066801a81b310dc17d801a81970eac00d40c9907a31d205ac7f10e7a249a04ac6c10031020eb8380a080f31a249f340678afa16f2031c3b72e3e0532028c7ed0de6019c03c859b00c602540418050812b1fb4379806700f227b4187806281071f3ca64406380c61fb437980670169018e04a87ed0de6019c03c93cf13da03242b1809902d2032c0318153010502f606f8a2e810704640b994a5132e022c25940638fda1bcc0338079279e025406080c90196158c4f68119029e10142cd81690132018c32787cb0f8a1c441e4880104ce0cbc05e80d902a6020a0a7c7ed0de6019c6138078812b018c35380950e2d032e3f686f300ce01e42b18063076e5c7c70892da81931fb43798067174e01e2049c2f905da301a033c0930b360324350869508461aa4353814f00c60dd408c80c100ce196c387864f292a44c42de83c9080a1f2c3e882672da232144009581065e02f2033c0c90d4e024c0a7811902d21aa4031940b0196092c38e8b4f28ce0264033899712d63f7499d8f7280cf03047808e771df6019c6f140d9823252940bb40cb82ba024c06486a70d5203040a781190d421a54211806301b21c745a79467080a032c2dd87d28197036406486a10d2a108c03187e50e8e1fec1e4822503ae032a06cc0c9029e1aa4a0580930d4e030408c83750b361a8434a842300c61c4c2de856312f60264b8f805313be0cbc1ba84ad01b209020bbc24b1e09057604980c90d4e) (q (ReplayFast.packedGroup 6 0x113e4ee84459bce09a46f64437886e3d7221dc2a504ee5292211c3ad03210a6e5cb829a873b0ec41cf435b93ba091c0a7433f86b60cfc79382471e590cfe1ad843b044a3c8a129c25319860942146c46b2e3d01ee03d928d076e148c177815f19dd08ae146822b04d2416a118d03b046241b214bc39d084501ee89f80d90a460bbc03d815f82c20f5a03dc0d90a460bbc9308819234e01ecbc08445087205dc2b480510e3a1c5c08e867728c207ac0fb81fb089e38140af833f06ea446414b830e889f283413f8b81173a44cc5cf44458aee02340458a0c887310e465f8269196510e6112826d1af10d2e0bb8e5a86730ce41a58283044a3d52204d77b060a0bfc53c43db823a1c721dbc3db08720edc1238e6687b741b482a825b1cb50ede11e8438866b283404597271ba10a3681d902f047a411a118c23120a9052e0a5828d04b3052c734816b20ba096483d414b9cd2052c19a828902d641ea1c6c45d08110cd6734814b04da41ba196c20b07424b8a0a5c32d066a0edc0a583a1078a008402583db24060e321edc3a1004211041059361087d052e196814b076f36bc6bd85fd0fbd052e19a832d076e4124677848d07b644f4898907702963ce21dbd04919de0cd419683d5076e5e3c89e91311e7204f47b343b7a2620e361c69068866b0cb47208e610bfa0edc2fe975107890cb67348225066a113c196844519dd0cb611282270782146c196816b1b2e033a196d13d076e17140b5832c889f089c83d444d8a36033a222c16b1b2e10fe1e280cf009649142e485c518e50cd61128639066a05ac81a443d808a4dba1cec39d047a09a478c439d9e4e08ac78f435b86b637aa14ed2050f964d9414e94a4870b189c1ce83848877096c11e8dea8873416c1128e5087070c5c6a68314840f0a4c01041df83be081c83c8283208108de1c19041046e397a21bcf5904563d8a1c9c08116ee08941c9442d9e3e08946f3442b8b9e5e3cb8f80d88847108c79643399bfa37e41348e008313398c19c8e4280ef01dc0c444239e4608c478d4407ac3e0f8a172c40705c90dbe94783e6839b0dbc0e6836f084638f41158e4a88470dbc123826d205510260738a1a880f102411184068813102411d81d920591026204903288430a0482d422f846208bc83c425784ae411a204c22f20a1101e1728257050240a2202c32f2d2d100e50b9735144d10065849735165d0e461b9839101ce03a46e98dcb036637321ffc04f22290b961729031205608f481e42e585ca413c118906285cb08ac134905680430b9401043fda1e60082036c06d0041013602680208493092401042f785ee0082189c31300410bee17d802087f74b5c01043f99296008206dc0db0041025e04b802087ef291401041d383a60082033c0670041033e067802080c7018c0104049809200821faccfb00410fce417802087e3341c01043ef99e600821f6cd0b00410fae664802087d3318401043e799b600821f2c5df00410f8ea64802087c3218c01043df927e00821eec9c700410f6e2da802087af53bc01043cba9ba00821e4d4ed00410f1ea708020878b532c01043c3a7a200821ddd3cf00410ee68d58020876b157c01043b18aba00821d6c563004105a60b480208757135c01043a789aa00821d0c4cd00410e7e2de8020873b16e4010439b8b6e00821ccc59b0041082e2cc802080cb082c0104043876a131402193bf04ba01921c6c26520ed0d9e0108c6129de17d42af8664864f18640f0431b86360c9c72c82691cc90c9e141826d20d50c6e8228e45044a40e2186c021251e00fc38491048603008418685990e0601cc9a294ca845b00842668759045a3182155c2ab00410bf6010856300710be62688020828b31140a296371c0505160a581451dd505de1c6817714350b7e01085bb0f8a158c17e42d190560082159ca0b130e32fa14fd105004106be7bf8b8b035e06ec707406f80de471a149c44102990a36734906f048e417213ad39121d254d4066427389a6230210bc08b04ee03d20f0c1e1052503be09980ef143505de0bb83668417077c103882f050641e2103c2270512411a0efc3011cbd0736132823b03b238e20c8c33b063505ae2dd80208227032c51940fb86fa082a04fc2f91cbe44c41c1408780d20b42036c55d127d008613a802100da04640b5811d1e0900bea6f8012800b579c017853f0226073417a809f2a52021c5a68005168a085c46794370b262cb41868a250116077c0ad409f832209cc581402f813e14fc08981cd005e014407d853f0226073401782f5042e233ca1b859303be056c045820715f254a415941df8686216442d887f112e15ea0e6c2f5025210ac16f40fb8226085c46794370b260bd429f8363000a5c0c594889719e6216c045815a813f014413a402f80a2288450a80052a52289a002c34302260bd41b1853f0b4a16ccb8196b1051a0a7c0d18893112a226444b86c30d8a05b4017877110fe232407d883310b60734a1b850302aa0c9c2b985930bee049c41288db12a2217c4508847052a0234045826d0506459c00281df013d006e27d801a83b7117c59440f781ee0efa05ed5fd0179024e0ed8092871f00ec481910d29450e3613b827f165100f66f0803d1c350e16889978086370c6c81d404d8b76406a01ece371cd639b47238e0d009a00f445243838706) (ReplayFast.packedGroup 6 0x3a02011c1b7060604c2008cc8901ce03a46ea4005a9a202c4002811d061609cc1f8860105ed0016058802f0b92171400283f107c20b1c160865b002e134c0b3839f022e196c269849f01ee53d41d28716800b00bc08480110162134c00b80670cb601443988c110c021d44303808500e24904a2d839f00be162c0028023080100be017801102ca02c4269801700ce196c02882d10b160c8c02f81891b260f3c3d680590e921cc4002816315e6028c5584005800a2bc20c4c3b9021900be084865b00a2005c269839f01ee092c14782728023059405884d3002e019c0288b1516260dd4a2d83c9073e017c58485a509c614fc017814102322b8c68180111e5500be58480511626196c00b84d3061209741f887db249e1cc43c5802f01ee04cc43b8ace82cb285c0848a2700a2286c2c980b106c628940b289ba82c75d2c859816282cb286c5128a270d1e165c5b781330806070c50940b18162289c0288a1525ea0e8c02f412582d2285a084c017078d02c632d801709a60b441e380f701621f6c92781090c620f343d340f78dc6038c95240b182d2134c1d18017078e196c18781650db62ee41f087a7016209840c481d307a203dc04292e525124c2cb8e816681ef07fc07b83550249062600b83c70cb649bc24f81ff1c2d059626982d10cb6005ca7a8717254a101c12581eb03f61a940b283cf0d3235fa092c24b0249061e1a38b4882c7196c1a384d30fe61fd4398867707e21c5c16e86c11311053e0a79059084240ba0a7c22f029d057e2fa815f07961c2c135415f878e33ba0a7c2572081051e5568ceb155d0386b938a0c81270384ae6954c80c7418483a82471cdd00f616183fc803f0f7400bc16b002e1f3c3e487d1075a0ed43d480630de6051c04991a701320c6c01e815f029e0ce40b1822505063ee40dc801e82c7061c72d415f8bd2179c0c48225206d007e30986452312007a01ec147002e1f4401e9046829f0eb40b580170fa201ea01ec0170fa20eb404c803d002e1f440b5906c828f05ac00b83ad0fa2026422983b68237046c12382251b15046e65f823d196d044623d93dd051a003c0058348815f0d24067406382d6005c3e787d1075a04443f283990406009c0a780af00c6180c8bf8147054a046c1a0896a828f4f74005800f0c0645fc146833f069211ea08dc203075a10ea057c0170f9e04440a780270786080c0b587d1075a0ed408d8147015e10ec14b40af815e02f42e74147828e10ec2224147810209b421d842c8237005c08887cf029e009c1e1816b0fa20eb41da81470102046c06c833905de057c215414782d60eb42bb41118222024c0c6801702d60ed41d6814727ba058c3e8835c831b0eb41da81110126051c9ee8163002e1f440c6826d014d06360c683ad076a04440498163002e1f44733418d875a0ed40888093028e4f740b180170fa2061e13480a682c702bc05e8dc6828f0eb41da800f00165c541ec92831b8e0f5c10583ad17f5046e09e8f2d05063c6a088c16b002e1f441d683b50072024c0b1811b20da396c14181112075046e01c803d014e044621f8cee807b09b401e40a79c8e08948234093802e0eb40b587d101320eda03fc3b722fe024a00bc16b002e01fc1d683b5014e0cb408d81110eca0fac0ea4111814e005c03f832d0bf20ed41d6811b0c4604443358301053e1f143e58c3d294e352c13380cf056232941f581c48237110416a83e8814f005c03f83ad076a029c06c835300f60ce409f818d0286113c06791fb02025c5205ec07125060c341eb40a7802e029c038806b07cd029e1d6923f00fe005c10592b8812708ac1184017873605ac0498017017a0eb40c3807f014e0d4c0a1834a817b0eb405e8187012601c40bb924b1a6d024e00b8187075a0ed405e91a700a2534404982d70faa02643988187014e05a41da80a1025201fc1d6835315ea0bfc5b88b7d16f6164cb9a4093830e029c05e807f075a0ed416c863105be0d4c8fd8143027e113a01ec2691ccd005e0c380a7075a0ed405e91a700fe1f2c3e292b30bea189c8d1801705aa4be4223803d02e255b408d811e807b17fc1a68865028600f200bc0bd075a0ed48d18017030e0bf424c827f0b1213c40498ca529d247d2049c32b066602f41d683b52346002c8d381870f8a0b5c95987cb02d21c2c14d801501264aa40a381af066909fe1d683b5017a061c2fa8166831b0d4c21c81431971061e1d680bd02d6475c03d40a784fe05ac1d683b5017a469c3e282d72566061c0b48537053a277413680a703190a761da827f075a02f48fd91a284ff05ac0c383ad036b3d8c1348f68830f01fc7ac4163875a02620a7c2030231048e2fc82a70cc20f0c2e740bd875a02640b5807f0845029e194827f017901fe1d6845302d601fc06a9131221e44f40da833e80ff05ac22983ad00fe0edc022836e80ff0eb4901804b194a01fc1f5836703aa0f1203fc64f02d20ed41d69203009648149b281230bca1f143e5839b02d601fc4978161014e1c446ed829d141a053c0468de4814f121c05384431371053e50682ff02c501fe0b483b5014248141d69365024617943e2816b08a6053c049837505ae059c642976b23ee01fa0a7c35b059e061c0a74453876a0eb4677845300164f7422ac039087d114e1da83ad19de082c1ec92830ba217141eb8ced17f5)))) (q (q (ReplayFast.packedGroup 6 0x3a1c22e81a124d1009e01d84ab036a0ea4013843280770ea414f803b095606d47b480010de61bec37c8f6b1e963db40fe83c7007e1d640b491a8807f127c20d8ebf01d2380a01dc03f0076000201fc3a9053d00ee7b48f4b0df63dac2f484ab036a349c0fe80c10896033c137810111863bac876803a800312ac0da8f69007e112c0008e0300620822000c03f078e00fc2258f69095606d420d80011eb900fe0138037007e12ac0da83a925da10ca01bce03006e3a1c02580e91d7e478401381448097380c50d845b1ed600dc74380c103fa3d2a01bc0eb08ba286a016c02709560e7c96185fd00960ee2013c027005a380c112826d1ed200ce8988f58805b0264013c01709560ec40068f59005a10c420d8f691eba009c000845b08ba3dac743803f1e9607f415480bf0892128a013cf5d0c2a12ac37986fb0df23dac7a58f6d251652fc3268f431e8e06cc0828069010e47c450e82a30ede3dc431587a30f4201d4aa69387102e009a016c00d1eb2380c01684191ed200dc37d86f91ed63d2c7b6849f1d7e03a450d845d00663a1a01bc5e91c0600dc74380471dd63d2c2f480371d0e02bc07480891d7e127c70c8f6d1e8618441c78298815f17a401b8e870426016e7b5803383fa0302016ce03001a12ac7ae80d9005a3d2c0198ebf094e03a43858a20806700b402e801723ee3d1c310823f01d60224743808702d247841518315029100b63798f4b02ee00b47b58033001a10642188f591eba380c22d85ef0062286c9bc80e91e8e47dc75f403380663d6496185fd077e012e027814480671bcc7a58177005a3dac37b8f6d0752116c2f78a1b009610743268f5d03a64b947a382bb1dd64de40198e86809712ac701818d01d2127c75f402d82ee12ac016839f0afe0e640bc86bb254a12840fe81f723ee103c20e8e871e863d1c7ac805b1c0500b62fc81770956005c0068419086223fc7ac928b1c0637cc7a386b903fa07dc74382bf1e8500362138e03081a3d7402e841f1ec610947b4802d0896012c0758e87260200347b5404b805a10342138425083e112c7018f5d00ba3da430a80ba805b109c70180f71dd600b41cd840d1eba01742128f690c2a107c7b183b11a4e24a47a181bf0bd609c49408ebf1eda12742c4804b015e2104061800f07661bcc37d81dd09e2175c7b5404b9c0603ac743804b234103de20f8f63081a3d742128f69009e03dc05780eb01d23a1c8f08ebe81ef013c20f8f631a4e03dc0758d9b1d0d03de225840d1eba01742128f690c2a107c05dc1e11ec502be49483bf1e86180c42086fb1ed5011e0238d2701ee067a051c16b1ec901f60df81c103723d0c7a98f471e9601f40d5408f81323d947018289044e3d647b4808f028901d6335818880e7060490540598ed60dc40cc813f271d015600b8568807700ec14a401d856627d450181b11a7d004e1d383da800f0f1c00b8007074200741f4801300e64bcc02a815d0c064d9470283730236033c05885e10d26488402c4073878e005c0098569003a0f9c00383a10882082c948832d00961bc49a2936506e6046ca4f82b0802700741f383c7000e0e84105801300e64a4419686f1084a1312039c3c7003a004c1f48017000e4bcc02a8427098901561f383a104164ae437880d8802700741f483a1041608b4009805502ca182ca4e931325210156116805502d2094202ac3e907ce001c10587070e16530c3788e0480270f1c00b820b072a0c5418b824b04a2097435586db298601cc1ba81f9075e1fa4009401d878e005c00383a10882082c1a8801d00aa0cb495c816503fa01d417192592b164c4203ac20b08820e8400383c7002e0d4400e8055065a4ae40fe81650ad24d1c12283d5029a496202ac017243a10341a7856900f64d949b08245066e0e541c1401d878e005c1a880070882082c00e8075253e103402a80ae80eb0f1c00b8351000e0e8410592b902ca59aa00ec3c7000e46d402a80cf0146106426240078742082c1cf81cd00fa007494f86350376071400381d526761104105840d031e4d840b1401d839a082c1d0807d037618d40e292b90176110400e8b6b26c2469c20d800703aa01d205dd2410109007619686b10b920e8410592b903d6007400780ba83d70e8410592b9039a18d40dd81c5000e075403e84412482063c17980ce831f063c7bf41c5878e4cfc96885f9065906ee0e68635041606ec0e285fd244606f41f141c58376073431a832d0bf20f1c0dec017267906ee00381d5039a01f41d0820b03764a7c92092b8800f07340038164837707147bf81bb037a389a0eac1cd267601f41d091df045248da0e2c1c51efd07361f3930907d1071610f8e1c838709f418e41b7802e0f220d7c017073d063621a81cc82bf10c420e81d2822f005c2848099031a44c40af8116831b021467780cc804f009c1fa86b8831318041654165865a080414f4163a34e0f9c11a83e882470e646404107820e1d0c39d8aee822f001400b83a701320732080c10110e6464c023829e81ef21cc06740458e12011494783e701a902061d3808101ee0e645d486610c4e045c0918026822f0e645d480170f9a229c1de823681ef020450d83a7144228ec15386850295039e51282e71659035e42480d68163005c27585688147005c276856880b34d947b94051873629fa017ce7b08b6) (q (ReplayFast.packedGroup 6 0xc0c023404b85ae4cec2994045807e0c0c1c488971062224c84d94d1032e1ea41d3803b07ba0c540228147005a011c3b68ceb1605011e110880f079a0252022c7a901421e84142812e807f2b3ca688b1515420c1401383a700760f7458987a90aa6165439d837b014200fc09b80070802072c021c3cd049100fe5678aa1074e0c5413a8fb315e900ee01d94d1162a2a8400b8b11060a2b3c0218b130e760dec01f4043804e02241d383bb0086092c0b08e292cf21222021c0270112005c1d383bb049600347148fd507621ec418a871d0e3e0dd40378042807700ec01fc0a10762008201dc0170a6e009ca68819700762d2c55687e30b4a0224a8382ff0346138c97a88931132225c44d8aef1602426c427885b04ba0dd49f481590ec214440908007255e0b6c59580c72676164c07980ed1b221144421403b8606142402a94d1032e005c29b8027074e53c40168ab1077602240d1824b15e638a429a84272cf2064c5974027942e28341d394d10042001401383dd1446197c1838a24804f00840028a2329a200841d880a1142e53c4513402181320e9c013800d002e015409b831504720d92007d1d70041002e00b803b0016003c066804505c9003e00b803b0016003c022814e801f005c01d800b09560c4a005c03f0132003c005403f807e002c1d08cee801f00ec00b80648017005c023820b00760264042803f009611fc235896907da003c0059714809700fc02380990076005c22a8084808f005c01d8099010a33bc01fc03b002e0f1c04c81df03c6003201dc03f0076026400b83c7011600e40068385013d00fe04c8017004d00ee04c8017004e042401d81d71cbd00ee046808080370c0c1c48899112e22ec42d88310aa6022c13b821902b6006c3de4037873201b41a2800d0242289c0458137160a0ba4a6b889710b600ce0eb8158806313bc099402d969a2d2c1838ab0801300340048d93124200240e9800c801300240389243021d002601680710012490c69e8395005314fc0504009801a107483c84112082105c833802d00e20004921810d2616490479b80291f363ad407c816d24d2228469e83950142049c004809d1dc6127c107907d29163f0a016c3cd001b0264006816b0043003401c80210c720edc0188e5b04d2391c016839b002e15a4b8f8a7f0e2e05da016c639005900c600b863900720a0c112903b006611342b44021800200c472d8e670042189c01b803a8043003402a80311cce003400b866500421c4471440218062399c0108e5b001a00fc728803900a200340188e670042012c72d80170cca00fc728871b023a011c02784a501a6047c18b91dd062a0a2c060404f8072025a025ce5b007e39448988e47007237541c680971bc1011e2ff8662807f0f0401dd131067500860188e67001a396c01c8021067617f401d4021801a005c0188e670cca00e401f8020806f18a43138625000e386c7288063055a14440394031801a00c48368037240a2dda01fc20b0c4e00fc03b9236806f003400b81910cca40ec010808d0116044a018c00d000200c401b8191002e189c332826d0072023409e81431e420d349aa839b1f1e01dc1b684a52096011c0a5817d01a63aaa023c7111fbd0086313820b00421104381829305a900de00680390bfa44c401b803b802e0fa406786650162178201bd131002e19941058039007e00dc388803a807f005c332820b0e0600ee9a29290806309b40538031006744f41c94031801a00b600b8569076e00e4226400d801a009e18f8027005a00c483682651ccd00c611382231cb500b618f8027064a397a013c39f041644c2006c00d03be051402781d703be0e9c72f907904b6022c82c8a210816096437a8380801b075c1d386651cbe023404583a1010100060008f63074200047b182f900023d8c051800d1ed20a041138f5901aa380a006c0011ec60034217808f000205ac7b1400d80023d8c0b580011ec60be47018f65051200ca000c0011eb2009c0168031007e00140008f59001a12ac033803b0a5e03347ae8f65004e0fe40ff805f0126142c7b8403f80023d64018800d095600ec6c980cd1ed2009c1fd813b234200fa01dc03100023d64208800d1ed2051401880011eb2003401d83df004e011c1ff803f9d0e3dac37d81da807700c40008f590822380c0068f65004e12ac3798145009e52ec023807d1ede3a1c3d980eb052224144628263073e117c88a8f6a8063009c0008f5900623da4112823d0446380c7ae843d1ec900c60138001005a3d62013c0011eb2009c01885fd00763d7411d82471eca45fc701403b8062189c0008f590bfa009c8f48e0304ca06f47b240378416044438d4031804e00047ac8f69044a08f4701886b1eb9009e0008f59001a0f1a000c031004e082c00083a90956076413684371eca380c3138017017a081c3324031804e082c2258001075212ac69380371c0600c401d84191eba00fc7b686230042110406785f9251605c40f487251ee23dbc30e85f3269a47f414a403f80ba009c22580010c320c9c9a680eb115a3d2c74390ed0f0e31ec7a1403b878e009a01bc027000210c41e34027806e0004013815f00d610c47b2924309ee3baa013c099006d00067b4803b1e96009c75f838d1d0e000437d805a804f00ec01b84ab036a009c20d8f69075249bc7b686f90576) (ReplayFast.packedGroup 6 0x2c007801702d20be402180c5021203f40d78009093e0f44a608ef32d9a00fc04f4009a2c20584004404385f2003c00b8043079a015c0b082488087003c17c801f02d202840218077159e2c4c58a95dd128a20cc0558b09008b001c5504043832e003c17c801f0086019c59780071561010e0b480a10b4a065c00782f9003e0354021807500fa034439880ff18a201ea021c16901421694021889321360be400f93e115ba27fc56980071535010e17c801f2a0e5d2c557400f81ae003ca838aac801f003c5a5806f01ae036c595801100862b6c363836313fe2d2404488991066011437e40a987ca058402b40118112030405784051132213c00880c2808753a409080e300de035c06d8b2b001e2d2c1b189ff16921f94044816919820954065834315de42e458082e9212a220c55683151126225c050807f017a426c443885b026a056405482af0a6e03740ca80131956010c12240cb80de035c06d8b2b001e2d2c1b189ff1692330412a81d106b253a4090837901c61f9404481692d2e224c44c909b110e20cc0658b0105d20abc1bb81950142090436086ff155a0a1c1d88012819707441bc94e901c65c1c1648b7f0142032c36080d8801f036c59580d700de003c5a4808f13fe04cc1b0956715b5003e1be880701b62cac03780d721ea0fd456d813306c2003a06dc007155903661b196970b4a4b4a06bc1691621011633b804481ab0ba409540d386be27fc597402da13206140f3400f801e00b2002c005252d006e00d802c819f070c01640cd800a10ea065c00504a5030e10b802c817f00140bb40bd858a00b205dc17b005902de15a802c80f301e401640b384ee00b2058c103005902be173802c815b001415240ab882a00b2053c0050599029600281748147071c0164057800a015a04fc4890059027600294fe813300149bd4097ad2a00b204ac005056d024eaa0802c811f5484016408d800a47aa045c0f30059022625b802c810f03d40164085800a1aea040c0e5005901fe044802c80fb001457f407b800a2bb203bc005161d01d60028b4480e700145a3406f800a2d0a036c005049d01ae0028b2880d31a240d24067800a2d1c4ff8b4c807727ac01d402d82d200b450b406181ce3ae201cc121001900b603083990072286c016801707be048c033402d805a288a01dc0cb03ae00ea033c0cb03ae4102030c005144200e450d8a2518ea24f444e9507141900b6002803914362884018802c80770fcc81d402d80ce04cc016837d07ea2892016c067026600b4513800506ea0c0c510836300c2059c06380e314221b1c01d83891126225484d887910fe203c10d877f0ec206546a68a1280c3048409b8061143900b6513806906060d8c052802d142a330412a83630712597c4494069800a0c0c5108a27142a2844853940480cf001451080391436077418187a906fe28940338a2706c60cf4a7580a11126226484d887910660bac1d883cd0026006406380e30d824704508406781f60464a52805480bb00fc05b403980720f1a02ac005018a53547828f1723522494a604039800a0e8422080170416019c01c805507d64d84a1c83e90cca016c8dc805c80cf0ec450e84410416019c5af805b29aa0844a604067944e005c09294f114450196155800c80c71f942ed405d80aa0034291805c80bf1afc198405d82d601fa02dc01701b5015e17c820480a70e644014051800a4492027c20b0159012e1cc86ea808f00145554045873231fa021c0050cc900fe0028250807b001494c403b86420872019c131142d00c6a8b8c748013002406640279436009c17c825f01160be4aab4027800a009c0bb825f20cd009e17c801f21ea2cb40138b2f25ea2be2013c0051652165462880272f2e00c4573402786c643d4597402387120e1cb81909506060cbc5738af909de2caa010d65d21362c2432b90f5165e0d8c00b970701c62be41c382e9112e216c0098a1b011600ca009c2f90041004617c8eb0801f1a2405989fb096e0d14a388895113221d4427883303ca02ac07880f50e0201e40e780570c221b4406b8914800b0014ac580052bae00140718005001e009c1d3801100f653a2008c3a7000a1b8c01384a72546003c38b84a50892004c00b8537076210341e780a1018253a4090803b007a3b2c302802305ba0c54875890700a6042c0aa8859213a03bc06083a7072203840084023801e001437183a7004e129c9518013002e0304206803f01be008c008c0111ce900fe1d38a1b081204b201dc0c1002e001437083a7062e11b406f819c801f009c00286e3074e0a8401d84a70832003a01dc0e3000900b60cd8a26804f001437180e3079500160b480048043104caca4005800a00b40138aac800b00140104027804e022401694d1074e00ec1ee8b111692065ca8382ff112e216c0038b2b0b2e547c01f81212bc6054201fc3a70076009c01f81cb074e010a01fc02d29a20e9c01d83dd004e02840228b11155a2d245a5827b030e00fca83808905fe2dbc2d282e10a7e138c090851111322bbc3b0884f000e2cac142837502ce3534063933b2a8203b46c481f4808b0e9c00281b7022d00fe044950705fe225c42d853f02b100b60228375007e0c0c1c488971062224c84d94d1032e1ea41d3803b07ba051c01694f1014204dc02387610a66012c99d8382808f))) (q (ReplayFast.packedGroup 6 0xaac050833d00122d32007c007000604cc002800d0606055a006c007000604cc005800500022c4c2a982d32cf61cec2ca8937119600340448b0905560284271805909fa2c541d486ef053e05bc567400d800e04cc589967b127220cc498909b0d0e1bf4006800716261cec2a98595026605fc1788af5016a2b8c343967b127220cc37e86c1109e24dc465800f0ae20284b76808b010e031c1eb8032801f001c58982d30aa62c540118059010601b2006c0070d821d8440c8b150ed6202440580490141002e0038005000202cc10c800b035a2c4a005c01b000d0016003800100ee01d418196992cf5000e00380050606000c66580168007001c00283030006000400582ab01420e24a788895169a358ca88400b8012000a002c0450007001c00080050606003c1c48553112e216c001810b0019000e005800700020014181800f00ea2cb404485530006006c1d88011020e001c3988fef060600640098375134a0a2a009c00b000e0c0c18a80188023001c00080050606003c03a8553042a2aba007d513000d0016003800100ee2c2458986850e76591449c8833016e2a82001c00700020284001810b000a01dc584836b162500160038005004a001c1818b2d072e0e22002c007060615241c4889710b60014006c097155d001639d80068007002c00380a10a920004002830500fe000c08386bf062e017c7a082150159000e0058003062a00642558e3725120034a74803f008100360a992f112420244038837d06f2017404a84a680070dd412e800d0006060c0f9809b1fde07b4714816b1242027a006c00b06ea0d5412e958724ae4bfcb2c808d00a2027400a9241001a06a44f0802c801b007401e8f72800b001c5508047154a00c45574001800e003400280fb162a003c05092f515ea018c0008b0900ee02242a983570fca00ec17c8013003e004406081f107f9007e0038077011202bc85c8acf06d20ae422b84611aea07ba009c007000200341ab8005161201dc044803b01f62c5400780a125ea2bd403181c90ed616942a987e500a6004405790b9159e0da436382b9214a04e41e98457010230c44ba81ee801f001c00280011612003403b80890aa60d5c01d83b1003d00160058007001a000418180fb0aa60014039800f00320c5402394f100fe0284b388092801f001c1b180bf001e069c0034005800e154c00680fb060600043f283890036226444b884f1066216c4188013165e022400280a10016001c0448019062a2ac41ba825d00fe18f49de80a3007a021c01084611fbd0016003800b0606154c00c87e5076200147f74019809a4052009c00706060e24449909b0036003407d8363001f53c405083b1001d0036003800b00020464006804b29aa03040098019015a01ec03585530e7e02bc7418e7f063202640b5802f01710066003800b02660c0c06286c102320e2402a8899022a20cc03c4013800e030408c807702822c240198553016205ac73f400f879a004c07180192bd202a2006c0070732003429b83df04f900360038001004e0c0c08c800d0142003c0908029255e031c0158f3702d63ccca78807301122cba015c00706060454056813d0112024a014c00b01420c440c596b4801b001c005830302320034188901b009a3c5c1d880cd20290036003800b06061f941cc8137001a0e74255804d000a008a013c007023201dc0a08b090aa60224799816b1e6d003e0038303199653c40b981548003011400480070aa60c0cb708133065e003c0398389003600dc44a88970756028443f88c910b620c401380010252049c58292af00522bcc0b98119048600d439f872d02b63ccc37d827900564fd2014c007041a0ff40318731046648b45ee87bc804f001c050812101762ac2007c007060653c4b4b80a1112e216c00740239fde05ac7f54021800e1eec2888428803f0be483340178072033a007c0070556003c03240119d6205ac75a400f8242033a005c7a9000d0026a6a83c700b6013ca6087292319001e0078009000e002c87a80e3002e05a417c801f00420044584802701425c1c01180291659008e1b180230716004a008c2f9003e03040578043002201dc04280691d71004617c801f00ae004403a4057811e04ca021c0af010a03040528eb880430be400f90f502d200845a690f5005213bcb838af30142010c58a82f5071201cc1268894808743d400b802718bd00a687a802900d6317c0698c4a80532c5403980c91609008617c801f002e05a4021802100fe53a409080e300522c4a010c16905f2010c00f801700ae2c24a83802711260084050405780fe05a4a74812101c6005c02b8029aa0e0d8c17f8893112e426c42d80130052056202bc07f01c605a417d807701121a1417c94e90142015ca1d8ae280af028409084ef05da2bd494488831972095485a4043803e2a840238aa506c60af2003c009001e43d41bc80e302d20e8400383eb07ce0f5c00f82ab079e1b0437380a10086011402b8ab101b20d0c1a38af080af35cc0f3404382d200241f580e307ce0f0400794e9024243d4021813300ee05a415580a10742007c58a85a516260b4c34385950a7e138c3fa90e50a29010e0b480e307ae1b041f582ab01420cbc06c800721ea2ac2004c00f00860fbc007804302d2002417c801f010a01b40538ff28087002c0074009801e) (q (ReplayFast.packedGroup 1 0xfdc053808501820182004c007000604cc000800d0012154c011806d00160ec4050833d21ea2d32004c007001a000c09980050002002c044800f165a) (ReplayFast.packedGroup 0 0x2d2001c0018133000a003418181570012000c09980010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37443 : (runProg 6 (evenMask 217) (s37443,get4 s37443 0) p37443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3207 u128 128),Z7691,(R u1 Z3 1)⟩,⟨Z1140,Z4702,Z1140,Z1140⟩,⟨Z1837,Z5584,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6773,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z141,Z3566,(R (R Z7832 u64 64) u128 128),Z141⟩,⟨Z1341,(R Z4865 u72 72),Z1341,Z1341⟩,⟨Z1971,Z5785,Z1971,Z1971⟩,⟨Z2744,Z6912,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z441 65),Z3793,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1431,(R (R Z5135 u14 14) u78 78),Z1431,Z1431⟩,⟨(R u42 Z2159 42),Z6200,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7232 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z908,(R (R Z4147 u14 14) u78 78),Z908,Z908⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5364 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,Z7512,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3263 u111 111),(R (R Z7726 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1175,(R (R (R Z4764 u14 14) u72 72) u78 78),Z1175,Z1175⟩,⟨Z1856,Z5614,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z6820 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1359,Z1359⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5950 u64 64) u128 128),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2771,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,Z6272,Z2223,Z2223⟩,⟨(R u49 Z2895 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z979,(R (R Z4172 u14 14) u78 78),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5404 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2383 45),Z6632,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3048,(R (R Z7565 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R (R Z7753 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1200,(R Z4801 u72 72),Z1200,Z1200⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5669,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2648,Z6843,Z2648,Z2648⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3689,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1393,(R (R Z5097 u14 14) u78 78),Z1393,Z1393⟩,⟨(R Z2051 u39 39),Z6012,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2787,Z7082,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z569 12),Z3881,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1500,(R (R Z5186 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2248,Z6432,Z2248,Z2248⟩,⟨(R u42 Z2963 42),(R (R Z7291 u64 64) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z1009,(R Z4268 u84 84),Z1009,Z1009⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u49 Z2499 49),Z6696,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3081,(R (R Z7611 u64 64) u128 128),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R (R Z7796 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z4828 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1943,Z5739,Z1943,Z1943⟩,⟨(R Z2677 u84 84),Z6869,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3739,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1415,(R (R Z5115 u14 14) u78 78),Z1415,Z1415⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨Z2822,Z7152,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1555 29),(R Z5340 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2276,Z6500,Z2276,Z2276⟩,⟨Z2999,Z7372,Z2999,Z2999⟩⟩,⟨⟨(R Z1116 u24 24),Z4352,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,Z5508,Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7653 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3228,Z7698,(R u1 Z18 1)⟩,⟨Z1144,Z4720,Z1144,Z1144⟩,⟨Z1844,Z5588,Z1844,Z1844⟩,⟨(R u113 Z2557 113),Z6795,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3575,(R (R Z7842 u64 64) u128 128),(R u12 Z158 12)⟩,⟨Z1345,(R Z4873 u72 72),Z1345,Z1345⟩,⟨Z1975,Z5803,Z1975,Z1975⟩,⟨Z2750,(R Z6947 u24 24),Z2750,Z2750⟩⟩,⟨⟨(R Z455 u77 77),Z3800,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1443,(R (R Z5139 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2189,Z6216,Z2189,Z2189⟩,⟨Z2872,Z7239,Z2872,Z2872⟩⟩,⟨⟨Z929,(R (R Z4151 u14 14) u78 78),Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5373 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6573,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3033,Z7519,Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z7733,Z35⟩,⟨Z1180,(R (R Z4784 u72 72) u84 84),Z1180,Z1180⟩,⟨Z1860,Z5621,Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨Z1370,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1370,Z1370⟩,⟨(R (R u103 Z2029 103) u111 111),Z5968,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2775,Z6994,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z522 12),Z3861,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2231,(R Z6356 u24 24),Z2231,Z2231⟩,⟨(R u113 Z2933 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4176 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,(R Z5408 u84 84),Z1712,Z1712⟩,⟨(R Z2456 u64 64),Z6648,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3052,(R Z7571 u24 24),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R (R Z7762 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1242,(R Z4810 u72 72),Z1242,Z1242⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5676,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2652,Z6848,Z2652,Z2652⟩⟩,⟨⟨Z303,Z3708,Z303,Z303⟩,⟨Z1400,(R (R Z5101 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2056,(R (R Z6025 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2802,(R Z7095 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z579 12),Z3886,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1505 29),(R (R Z5190 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2252 12),(R Z6456 u24 24),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2976,(R Z7336 u24 24),Z2976,Z2976⟩⟩,⟨⟨Z1042,(R Z4276 u84 84),Z1042,Z1042⟩,⟨Z1789,Z5460,Z1789,Z1789⟩,⟨(R u113 Z2508 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3088,(R (R Z7631 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,Z7803,(R u1 Z104 1)⟩,⟨Z1304,(R Z4837 u72 72),Z1304,Z1304⟩,⟨Z1953,Z5755,Z1953,Z1953⟩,⟨(R u49 Z2682 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z3759,Z360,Z360⟩,⟨(R u12 Z1419 12),(R (R Z5121 u14 14) u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2096 45),Z6144,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2830 103),Z7180,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z4131 u14 14) u78 78),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1568 29),(R Z5349 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6520,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3004,(R (R Z7387 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z1124,Z4565,Z1124,Z1124⟩,⟨Z1825,Z5529,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6755,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7661 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3234 u64 64),Z7706,(R u65 Z22 65)⟩,⟨Z1148,(R (R (R Z4754 u14 14) u72 72) u78 78),Z1148,Z1148⟩,⟨Z1848,Z5595,Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6807,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3613,(R (R Z7852 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1350,(R Z4899 u72 72),Z1350,Z1350⟩,⟨(R u103 Z2007 103),Z5816,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2755,Z6966,Z2755,Z2755⟩⟩,⟨⟨(R u42 Z469 42),Z3820,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R Z1462 u76 76),(R (R Z5145 u14 14) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2209,(R (R Z6229 u64 64) u128 128),Z2209,Z2209⟩,⟨Z2879,Z7243,Z2879,Z2879⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4155 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1643,(R Z5379 u84 84),Z1643,Z1643⟩,⟨(R u45 Z2332 45),(R (R Z6597 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3038,Z7536,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,Z7741,(R u1 Z39 1)⟩,⟨Z1187,(R (R Z4789 u72 72) u84 84),Z1187,Z1187⟩,⟨Z1864,Z5644,Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6832,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z260,Z3647,Z260,Z260⟩,⟨Z1382,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1382,Z1382⟩,⟨Z2043,Z5988,Z2043,Z2043⟩,⟨Z2779,(R (R Z7015 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z554,Z3873,Z554,Z554⟩,⟨(R u93 Z1488 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2238 u111 111),(R (R Z6400 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2946,Z7269,Z2946,Z2946⟩⟩,⟨⟨Z992,(R (R Z4182 u14 14) u78 78),Z992,Z992⟩,⟨Z1751,(R Z5413 u84 84),Z1751,Z1751⟩,⟨(R (R Z2460 u16 16) u64 64),Z6660,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3061,Z7580,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,Z7770,(R u65 Z71 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4815 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1928,Z5700,Z1928,Z1928⟩,⟨Z2660,(R (R Z6855 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z323 u39 39),Z3716,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1407,(R (R Z5105 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u103 Z2061 103),Z6052,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2813 u39 39),(R Z7111 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z3980 u14 14) u72 72) u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5318 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6472 u24 24),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2987,Z7347,Z2987,Z2987⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4294 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),Z5476,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2512 113),Z6720,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3098,(R Z7637 u24 24),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R (R Z7814 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1323,(R Z4845 u72 72),Z1323,Z1323⟩,⟨Z1962,Z5775,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z6889 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3763,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u12 Z1423 12),(R (R Z5125 u14 14) u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2133 u106 106),Z6164,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2835,(R (R Z7214 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4136 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5354 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2298 45),Z6533,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,(R (R Z7397 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z1131,Z4576,Z1131,Z1131⟩,⟨Z1829,Z5547,Z1829,Z1829⟩,⟨(R u49 Z2529 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3180 u64 64),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u111 111) u128 128),Z7716,(R u65 Z26 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z4758 u14 14) u72 72) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1852,Z5606,Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z6815,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3617,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1355,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1355,Z1355⟩,⟨(R u103 Z2015 103),Z5859,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,(R Z6973 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3827,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1468 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2213,(R Z6248 u24 24),Z2213,Z2213⟩,⟨(R Z2888 u128 128),Z7248,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z945,(R (R Z4167 u14 14) u78 78),Z945,Z945⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5386 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),Z6616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,Z7548,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,Z7746,(R u1 Z43 1)⟩,⟨Z1196,(R (R Z4796 u72 72) u84 84),Z1196,Z1196⟩,⟨Z1868,Z5660,Z1868,Z1868⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨Z292,Z3654,Z292,Z292⟩,⟨Z1388,(R (R Z5091 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2047,Z6000,Z2047,Z2047⟩,⟨Z2783,(R (R Z7030 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z558,Z3877,Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u42 Z2243 42),Z6412,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2953,Z7278,Z2953,Z2953⟩⟩,⟨⟨Z999,(R (R Z4187 u14 14) u78 78),Z999,Z999⟩,⟨(R Z1760 u106 106),Z5425,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u80 Z2476 80),Z6676,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3075 u64 64),Z7589,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R (R Z7781 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),(R Z4823 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1935,Z5713,Z1935,Z1935⟩,⟨Z2668,Z6861,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z340 79),Z3724,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1411,(R (R Z5111 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2068,Z6072,Z2068,Z2068⟩,⟨Z2818,(R (R Z7127 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4015 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5330 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u12 Z2261 12),(R Z6488 u24 24),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2995 u106 106),(R (R Z7361 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4303 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5496,Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z6735,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3102,(R Z7644 u24 24),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R (R Z7822 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1333,(R Z4856 u72 72),Z1333,Z1333⟩,⟨Z1966,Z5779,Z1966,Z1966⟩,⟨Z2736,Z6906,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z408 1),Z3769,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1427 12),(R (R Z5129 u14 14) u78 78),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u42 Z2152 42),Z6184,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2846,(R Z7227 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z883,(R (R Z4142 u14 14) u78 78),Z883,Z883⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5360 u84 84),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2305 45),Z6548,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3018,(R (R Z7500 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z1135,Z4620,Z1135,Z1135⟩,⟨Z1833,Z5574,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6769,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3201,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3208 u128 128),Z7693,(R u1 Z6 1)⟩,⟨Z1141,Z4704,Z1141,Z1141⟩,⟨Z1838,Z5585,Z1838,Z1838⟩,⟨(R u113 Z2554 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3569,(R (R Z7836 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1342,(R Z4866 u72 72),Z1342,Z1342⟩,⟨Z1972,Z5787,Z1972,Z1972⟩,⟨Z2745,Z6914,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z446 65),Z3794,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1432 12),(R (R Z5136 u14 14) u78 78),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u42 Z2160 42),Z6205,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2867,(R Z7234 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z926,(R (R Z4148 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5368 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z6565 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,Z7515,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R (R Z7729 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1177,(R (R (R Z4765 u14 14) u72 72) u78 78),Z1177,Z1177⟩,⟨Z1857,Z5615,Z1857,Z1857⟩,⟨(R u113 Z2602 113),(R Z6821 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1360,Z1360⟩,⟨(R (R u103 Z2025 103) u111 111),Z5956,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2772,Z6984,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z515 12),Z3855,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1474 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2224,Z6276,Z2224,Z2224⟩,⟨(R u113 Z2921 113),Z7257,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z980,(R (R Z4173 u14 14) u78 78),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5405 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2385 45),Z6636,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3049,(R Z7567 u24 24),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3361,Z7754,(R u65 Z64 65)⟩,⟨Z1229,(R Z4803 u72 72),Z1229,Z1229⟩,⟨(R u109 Z1905 109),Z5670,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2649,Z6845,Z2649,Z2649⟩⟩,⟨⟨(R Z298 u78 78),Z3690,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1394,(R (R Z5098 u14 14) u78 78),Z1394,Z1394⟩,⟨(R Z2052 u39 39),Z6016,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2789,Z7084,Z2789,Z2789⟩⟩,⟨⟨(R u12 Z573 12),Z3883,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1501 29),(R (R Z5187 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2249 12),Z6440,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u42 Z2965 42),(R (R Z7319 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4273 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1786 u39 39),Z5445,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2505 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3082,(R (R Z7617 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z7797,(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R Z4834 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1945,Z5743,Z1945,Z1945⟩,⟨(R Z2678 u84 84),Z6871,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3741,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u12 Z1416 12),(R (R Z5116 u14 14) u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6100 u64 64) u128 128),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u103 Z2823 103),(R (R Z7157 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1557 29),(R Z5341 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2285,Z6508,Z2285,Z2285⟩,⟨Z3000,(R (R Z7376 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R Z1117 u24 24),Z4458,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨Z2522,(R Z6752 u24 24),Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7654 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3229,Z7699,(R u65 Z19 65)⟩,⟨Z1145,Z4732,Z1145,Z1145⟩,⟨Z1845,Z5589,Z1845,Z1845⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3589,(R (R Z7845 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1347,(R Z4874 u72 72),Z1347,Z1347⟩,⟨Z1976,Z5806,Z1976,Z1976⟩,⟨Z2752,Z6948,Z2752,Z2752⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨Z1446,(R (R Z5142 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2197,Z6220,Z2197,Z2197⟩,⟨Z2873,Z7240,Z2873,Z2873⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4152 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5376 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨Z3034,(R (R Z7521 u64 64) u128 128),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z7734,(R u1 Z36 1)⟩,⟨Z1181,(R (R Z4785 u72 72) u84 84),Z1181,Z1181⟩,⟨Z1861,Z5639,Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z6829,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z250,Z3642,Z250,Z250⟩,⟨Z1375,(R (R (R Z5084 u14 14) u78 78) u84 84),Z1375,Z1375⟩,⟨Z2030,Z5976,Z2030,Z2030⟩,⟨Z2776,(R (R Z7000 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z538 u15 15),Z3864,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1484 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,Z6360,Z2235,Z2235⟩,⟨(R u113 Z2934 113),Z7265,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4178 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u42 Z1723 42),(R Z5409 u84 84),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2457 u16 16),(R (R Z6649 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3054,(R Z7572 u24 24),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,(R (R Z7765 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4811 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨Z2653,Z6849,Z2653,Z2653⟩⟩,⟨⟨Z306,Z3710,Z306,Z306⟩,⟨Z1402,(R (R Z5102 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u103 Z2057 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2805,Z7096,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z580 12),Z3958,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),(R (R Z5191 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u42 Z2253 42),(R Z6460 u24 24),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2979,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4277 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5462,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2509 113),Z6717,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3092,(R Z7633 u24 24),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,Z7806,(R u65 Z115 65)⟩,⟨Z1307,(R Z4838 u72 72),Z1307,Z1307⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3760,Z366,Z366⟩,⟨Z1420,(R (R Z5122 u14 14) u78 78),Z1420,Z1420⟩,⟨(R u109 Z2121 109),Z6148,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R (R Z7187 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4132 u14 14) u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1580 93),(R Z5350 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2293 u76 76),Z6524,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3005,(R (R Z7391 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z1125,Z4566,Z1125,Z1125⟩,⟨Z1826,Z5531,Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z6756,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3235 u64 64),Z7710,(R u65 Z23 65)⟩,⟨Z1161,(R (R (R Z4755 u14 14) u72 72) u78 78),Z1161,Z1161⟩,⟨Z1849,Z5598,Z1849,Z1849⟩,⟨(R u49 Z2577 49),Z6809,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3614,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1352,(R Z4900 u72 72),Z1352,Z1352⟩,⟨(R u103 Z2009 103),Z5853,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2757,(R (R Z6970 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3823,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5146 u14 14) u78 78),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2210,(R (R Z6231 u64 64) u128 128),Z2210,Z2210⟩,⟨Z2882,Z7244,Z2882,Z2882⟩⟩,⟨⟨Z934,(R (R Z4156 u14 14) u78 78),Z934,Z934⟩,⟨(R u80 Z1646 80),(R Z5380 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z6600 u64 64) u128 128),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3041,(R (R Z7538 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z7742,(R u1 Z40 1)⟩,⟨Z1190,(R (R Z4790 u72 72) u84 84),Z1190,Z1190⟩,⟨Z1865,Z5653,Z1865,Z1865⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z3649,Z263,Z263⟩,⟨Z1383,(R (R Z5088 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2044,Z5992,Z2044,Z2044⟩,⟨Z2780,Z7017,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1489 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2240 u111 111),(R Z6404 u24 24),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2947,(R (R Z7271 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z993,(R (R Z4183 u14 14) u78 78),Z993,Z993⟩,⟨Z1754,(R Z5414 u84 84),Z1754,Z1754⟩,⟨(R (R Z2461 u16 16) u64 64),Z6664,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3066,Z7581,Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z87,Z3399,Z7771,Z87⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4816 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1930,Z5703,Z1930,Z1930⟩,⟨Z2662,Z6856,Z2662,Z2662⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3719,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1408,(R (R Z5106 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u103 Z2062 103),(R Z6056 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2815,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z3988 u72 72) u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5322 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z6476 u24 24),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z2990,(R (R Z7352 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4296 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5477,Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6725,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3099 u128 128),(R Z7640 u24 24),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R (R Z7816 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1327,(R Z4846 u72 72),Z1327,Z1327⟩,⟨Z1963,Z5776,Z1963,Z1963⟩,⟨(R u113 Z2720 113),Z6890,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3764,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1424,(R (R Z5126 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u42 Z2144 42),(R (R Z6168 u64 64) u128 128),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2840,(R Z7215 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4138 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5357 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2299 45),Z6536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3012,(R Z7489 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z1132,Z4600,Z1132,Z1132⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6766,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3181 u64 64),(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3259 u128 128),(R (R Z7717 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4759 u14 14) u72 72) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1853,Z5608,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3618,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1356,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1356,Z1356⟩,⟨(R u103 Z2016 103),Z5869,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2768,(R Z6974 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3829,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1469 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,Z6252,Z2217,Z2217⟩,⟨(R Z2890 u128 128),Z7249,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z959,(R (R Z4168 u14 14) u78 78),Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5387 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2358 109),Z6620,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3045,(R (R Z7551 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R (R Z7747 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1197,(R (R Z4797 u72 72) u84 84),Z1197,Z1197⟩,⟨Z1869,Z5663,Z1869,Z1869⟩,⟨Z2645,Z6840,Z2645,Z2645⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3656,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1389,(R (R Z5092 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2048,Z6001,Z2048,Z2048⟩,⟨Z2784,(R (R Z7035 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z562 u76 76),Z3878,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u42 Z2244 42),Z6416,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u42 Z2958 42),Z7279,(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z1003,(R (R Z4188 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1761,Z5427,Z1761,Z1761⟩,⟨(R u80 Z2479 80),Z6680,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3077 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z7786 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),(R Z4824 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1936,Z5714,Z1936,Z1936⟩,⟨Z2671,(R (R Z6862 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3733,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1412,(R (R Z5112 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2070,Z6076,Z2070,Z2070⟩,⟨(R u103 Z2819 103),Z7130,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4016 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1552 u78 78),(R Z5335 u84 84),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u12 Z2262 12),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2996 u106 106),Z7362,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z1091,(R Z4308 u84 84),Z1091,Z1091⟩,⟨Z1818,Z5498,Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R Z6736 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3103 u128 128),(R Z7645 u24 24),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,(R (R Z7826 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1335,(R Z4859 u72 72),Z1335,Z1335⟩,⟨Z1967,Z5780,Z1967,Z1967⟩,⟨Z2738,Z6907,Z2738,Z2738⟩⟩,⟨⟨Z429,Z3771,Z429,Z429⟩,⟨Z1428,(R (R Z5132 u14 14) u78 78),Z1428,Z1428⟩,⟨(R u42 Z2156 42),(R Z6188 u24 24),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2852,(R Z7228 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z894,(R (R Z4143 u14 14) u78 78),Z894,Z894⟩,⟨(R u93 Z1594 93),(R Z5361 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2312 45),Z6552,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3023,(R Z7501 u24 24),Z3023,Z3023⟩⟩,⟨⟨Z1136,Z4680,Z1136,Z1136⟩,⟨Z1834,Z5576,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6770,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3202,Z7688,Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3209,Z7694,(R u1 Z8 1)⟩,⟨Z1142,Z4709,Z1142,Z1142⟩,⟨Z1840,Z5586,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3570,(R (R Z7839 u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1343,(R Z4867 u72 72),Z1343,Z1343⟩,⟨Z1973,Z5788,Z1973,Z1973⟩,⟨Z2748,(R (R Z6916 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z447 65),Z3795,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1433 12),(R (R Z5137 u14 14) u78 78),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u42 Z2161 42),Z6208,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2869,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z927,(R (R Z4149 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5369 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z7516,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R (R Z7731 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1178,(R (R (R Z4766 u14 14) u72 72) u78 78),Z1178,Z1178⟩,⟨Z1858,Z5616,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z6822 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1368,Z1368⟩,⟨(R (R u103 Z2027 103) u111 111),Z5960,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2773,Z6990,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z516 12),Z3857,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1475 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨(R u113 Z2927 113),Z7258,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4174 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5406 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2394 45),Z6640,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3050,(R Z7568 u24 24),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,Z7757,(R u65 Z65 65)⟩,⟨Z1231,(R Z4804 u72 72),Z1231,Z1231⟩,⟨(R u109 Z1906 109),Z5671,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2650,Z6846,Z2650,Z2650⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3691,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1395,(R (R Z5099 u14 14) u78 78),Z1395,Z1395⟩,⟨(R Z2053 u39 39),Z6020,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2792,Z7088,Z2792,Z2792⟩⟩,⟨⟨(R u12 Z574 12),Z3884,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2250,(R (R Z6448 u64 64) u128 128),Z2250,Z2250⟩,⟨Z2968,Z7323,Z2968,Z2968⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4274 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1787 u39 39),Z5454,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2506 113),Z6704,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3086,(R (R Z7622 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z7798,(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R Z4835 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1946,Z5748,Z1946,Z1946⟩,⟨(R Z2679 u84 84),Z6872,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨Z1417,(R (R Z5117 u14 14) u78 78),Z1417,Z1417⟩,⟨(R u45 (R u42 Z2089 42) 45),Z6120,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u103 Z2827 103),(R (R Z7162 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1564 29),(R Z5342 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6512,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3002,(R (R Z7382 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R Z1119 u24 24),Z4555,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1823,Z5522,Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6753,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),Z7703,(R u65 Z20 65)⟩,⟨Z1146,(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),Z1146,Z1146⟩,⟨Z1846,Z5593,Z1846,Z1846⟩,⟨Z2574,(R (R Z6805 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R u12 Z161 12),Z3591,(R (R Z7847 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1348,(R Z4875 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2004 103),Z5811,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2753,(R (R Z6958 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u12 Z462 12),Z3813,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1452,(R (R Z5143 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2198,Z6224,Z2198,Z2198⟩,⟨Z2876,Z7241,Z2876,Z2876⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4153 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5377 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6592,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3035,Z7524,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7735,(R u1 Z37 1)⟩,⟨Z1184,(R (R Z4787 u72 72) u84 84),Z1184,Z1184⟩,⟨Z1862,Z5640,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6830,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z3644,Z251,Z251⟩,⟨Z1380,(R (R (R Z5085 u14 14) u78 78) u84 84),Z1380,Z1380⟩,⟨Z2041,Z5980,Z2041,Z2041⟩,⟨Z2777,(R (R Z7008 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u79 Z550 79),Z3866,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1485 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2236 u111 111),Z6380,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u113 Z2939 113),Z7266,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z988,(R (R Z4179 u14 14) u78 78),Z988,Z988⟩,⟨Z1735,(R Z5410 u84 84),Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6652 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3056,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3394,(R (R Z7767 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4812 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1925,Z5695,Z1925,Z1925⟩,⟨Z2654,Z6850,Z2654,Z2654⟩⟩,⟨⟨(R Z321 u15 15),Z3713,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1403,(R (R Z5103 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u103 Z2058 103),Z6032,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2809,Z7101,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z3978 u14 14) u72 72) u78 78),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1509 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u42 Z2254 42),(R Z6464 u24 24),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2983,Z7344,Z2983,Z2983⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4280 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1796 103),Z5464,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2510 113),Z6718,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3093,(R Z7635 u24 24),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R (R Z7807 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1321,(R Z4839 u72 72),Z1321,Z1321⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3761,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u12 Z1421 12),(R (R Z5123 u14 14) u78 78),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2122 109),Z6152,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),(R Z7203 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4134 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5352 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6528,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3006,(R (R Z7394 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z1127,Z4567,Z1127,Z1127⟩,⟨Z1827,Z5538,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6758,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3158,(R Z7667 u24 24),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,(R (R Z7711 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1167,(R (R (R Z4756 u14 14) u72 72) u78 78),Z1167,Z1167⟩,⟨Z1850,Z5604,Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6810,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3615,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1353,(R Z4901 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2010 103),Z5854,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2762,(R Z6971 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3825,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5147 u14 14) u78 78),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2211,(R (R Z6232 u64 64) u128 128),Z2211,Z2211⟩,⟨Z2885,Z7245,Z2885,Z2885⟩⟩,⟨⟨Z936,(R (R Z4165 u14 14) u78 78),Z936,Z936⟩,⟨(R u80 Z1649 80),(R Z5381 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6608,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3042,(R (R Z7545 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z7743,(R u1 Z41 1)⟩,⟨Z1193,(R (R Z4794 u72 72) u84 84),Z1193,Z1193⟩,⟨Z1866,Z5654,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6837,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3651,Z270,Z270⟩,⟨Z1384,(R (R Z5089 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2045,Z5993,Z2045,Z2045⟩,⟨Z2781,(R (R Z7021 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1490 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2241 u111 111),Z6405,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u42 Z2949 42),Z7272,(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨Z997,(R (R Z4184 u14 14) u78 78),Z997,Z997⟩,⟨Z1757,(R Z5416 u84 84),Z1757,Z1757⟩,⟨Z2472,Z6668,Z2472,Z2472⟩,⟨Z3067,Z7582,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z88,Z3403,(R (R Z7775 u64 64) u128 128),Z88⟩,⟨Z1254,(R Z4817 u72 72),Z1254,Z1254⟩,⟨Z1931,Z5706,Z1931,Z1931⟩,⟨Z2665,Z6857,Z2665,Z2665⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3721,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1409,(R (R Z5109 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u103 Z2064 103),Z6060,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2816 103),Z7120,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z3996 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5327 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2259,(R Z6480 u24 24),Z2259,Z2259⟩,⟨(R Z2993 u106 106),Z7354,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4297 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z5480,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2514 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3100 u128 128),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R (R Z7817 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1328,(R Z4847 u72 72),Z1328,Z1328⟩,⟨Z1964,Z5777,Z1964,Z1964⟩,⟨Z2731,(R (R Z6900 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3765,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u12 Z1425 12),(R (R Z5127 u14 14) u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u42 Z2150 42),Z6172,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2841,Z7216,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4139 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5358 u84 84),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2302 45),Z6537,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3016,Z7490,Z3016,Z3016⟩⟩,⟨⟨Z1133,Z4602,Z1133,Z1133⟩,⟨Z1831,Z5554,Z1831,Z1831⟩,⟨(R u49 Z2531 49),(R Z6767 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3260 u111 111) u128 128),Z7719,(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4762 u14 14) u72 72) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1854,Z5611,Z1854,Z1854⟩,⟨(R u49 Z2589 49),(R Z6818 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1357,Z1357⟩,⟨(R u103 Z2019 103),Z5871,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2769,(R Z6975 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3830,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1470 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2218,Z6256,Z2218,Z2218⟩,⟨(R Z2891 u128 128),Z7250,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z960,(R (R Z4170 u14 14) u78 78),Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),Z6624,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3046,(R (R Z7556 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z7748,(R u1 Z45 1)⟩,⟨Z1198,(R (R Z4798 u72 72) u84 84),Z1198,Z1198⟩,⟨Z1870,Z5666,Z1870,Z1870⟩,⟨Z2646,Z6841,Z2646,Z2646⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3672,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1390,(R (R Z5093 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2049,Z6004,Z2049,Z2049⟩,⟨Z2785,Z7047,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z567 12),Z3879,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u42 Z2245 42),Z6424,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2959,(R (R Z7282 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z1004,(R Z4253 u84 84),Z1004,Z1004⟩,⟨(R Z1762 u106 106),Z5428,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6688 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R Z3078 u64 64),Z7602,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R (R Z7790 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z4825 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,Z5721,Z1937,Z1937⟩,⟨Z2675,Z6863,Z2675,Z2675⟩⟩,⟨⟨(R u103 Z342 103),Z3735,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1413,(R (R Z5113 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2073,Z6080,Z2073,Z2073⟩,⟨Z2820,Z7145,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4036 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,(R Z5337 u84 84),Z1553,Z1553⟩,⟨Z2273,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2273,Z2273⟩,⟨(R Z2997 u106 106),(R (R Z7369 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z1095,(R Z4312 u84 84),Z1095,Z1095⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6737,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3104 u128 128),(R Z7646 u24 24),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R (R Z7829 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1336,(R Z4862 u72 72),Z1336,Z1336⟩,⟨Z1968,Z5783,Z1968,Z1968⟩,⟨Z2742,Z6909,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1429 12),(R (R Z5133 u14 14) u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u42 Z2157 42),Z6192,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7230 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z906,(R (R Z4144 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5362 u84 84),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,(R Z7506 u24 24),Z3026,Z3026⟩⟩,⟨⟨Z1137,Z4684,Z1137,Z1137⟩,⟨Z1835,Z5579,Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z6771,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3205 u128 128),Z7689,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3211,(R (R Z7696 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z1143,Z4712,Z1143,Z1143⟩,⟨Z1843,Z5587,Z1843,Z1843⟩,⟨(R u113 Z2556 113),(R Z6794 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z153,Z3572,(R (R Z7841 u64 64) u128 128),Z153⟩,⟨Z1344,(R Z4872 u72 72),Z1344,Z1344⟩,⟨Z1974,Z5802,Z1974,Z1974⟩,⟨Z2749,(R (R Z6931 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z452 65),Z3799,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1440,(R (R Z5138 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u42 Z2162 42),Z6212,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2870,Z7238,Z2870,Z2870⟩⟩,⟨⟨Z928,(R (R Z4150 u14 14) u78 78),Z928,Z928⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5370 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2325 109),Z6569,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3032,Z7518,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R (R Z7732 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1179,(R (R (R Z4767 u14 14) u72 72) u78 78),Z1179,Z1179⟩,⟨Z1859,Z5619,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6823 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3639,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1369,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1369,Z1369⟩,⟨(R (R u103 Z2028 103) u111 111),Z5964,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2774,(R (R Z6991 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z521 12),Z3860,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1477 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,(R (R Z6292 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u113 Z2928 113),Z7259,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4175 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5407 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z6644,Z2435,Z2435⟩,⟨Z3051,(R Z7570 u24 24),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R (R Z7758 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1236,(R Z4809 u72 72),Z1236,Z1236⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5675,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2651,(R (R Z6847 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3707,Z300,Z300⟩,⟨Z1396,(R (R Z5100 u14 14) u78 78),Z1396,Z1396⟩,⟨(R Z2055 u39 39),Z6024,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2796,Z7089,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z575 12),Z3885,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1504 29),(R (R Z5189 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2251 12),(R Z6452 u24 24),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2973,(R (R Z7331 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4275 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1788 u39 39),Z5455,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2507 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3087,(R (R Z7626 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R (R Z7802 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R Z4836 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,Z5750,Z1948,Z1948⟩,⟨(R Z2680 u84 84),(R (R Z6873 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z357,Z3758,Z357,Z357⟩,⟨Z1418,(R (R Z5118 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6132,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u103 Z2829 103),(R Z7176 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4130 u14 14) u78 78),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1566 29),(R Z5348 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6516,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3003,Z7383,Z3003,Z3003⟩⟩,⟨⟨Z1122,Z4556,Z1122,Z1122⟩,⟨Z1824,Z5523,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6754,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7660 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3233 u64 64),(R (R Z7704 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1147,(R (R (R Z4753 u14 14) u72 72) u78 78),Z1147,Z1147⟩,⟨Z1847,Z5594,Z1847,Z1847⟩,⟨Z2575,(R Z6806 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z164,Z3596,(R (R Z7848 u64 64) u128 128),Z164⟩,⟨Z1349,(R Z4898 u72 72),Z1349,Z1349⟩,⟨(R u103 Z2006 103),Z5813,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2754,(R Z6959 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z3818,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5144 u14 14) u78 78),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2199,Z6228,Z2199,Z2199⟩,⟨Z2878,Z7242,Z2878,Z2878⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4154 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5378 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2331 45),Z6596,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,(R (R Z7530 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3331,(R (R Z7740 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1186,(R (R Z4788 u72 72) u84 84),Z1186,Z1186⟩,⟨Z1863,Z5643,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6831,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z259,Z3645,Z259,Z259⟩,⟨Z1381,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1381,Z1381⟩,⟨Z2042,(R Z5984 u24 24),Z2042,Z2042⟩,⟨Z2778,Z7009,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z551 79),Z3868,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1486 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2237 u111 111),Z6392,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2942,Z7267,Z2942,Z2942⟩⟩,⟨⟨Z991,(R (R Z4180 u14 14) u78 78),Z991,Z991⟩,⟨Z1750,(R Z5412 u84 84),Z1750,Z1750⟩,⟨(R (R Z2459 u16 16) u64 64),Z6656,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3060,Z7578,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7769,(R u65 Z70 65)⟩,⟨(R Z1251 u72 72),(R Z4814 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1927,Z5699,Z1927,Z1927⟩,⟨Z2659,Z6853,Z2659,Z2659⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3715,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1406,(R (R Z5104 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u103 Z2059 103),Z6036,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2810 u39 39),(R Z7110 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z585 12),(R (R (R Z3979 u14 14) u72 72) u78 78),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1527 93),(R Z5317 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6468 u24 24),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2985,Z7345,Z2985,Z2985⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4292 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1797 103),Z5471,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2511 113),(R Z6719 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3094,(R Z7636 u24 24),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R (R Z7811 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1322,(R Z4840 u72 72),Z1322,Z1322⟩,⟨Z1961,Z5760,Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3762,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1422,(R (R Z5124 u14 14) u78 78),Z1422,Z1422⟩,⟨(R u109 Z2128 109),Z6160,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z7204,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4135 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5353 u84 84),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2297 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3009,(R (R Z7396 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z1128,Z4573,Z1128,Z1128⟩,⟨Z1828,Z5542,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6761,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3179 u64 64),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,Z7712,(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z4757 u14 14) u72 72) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,Z5605,Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3616,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1354,(R Z4903 u72 72),Z1354,Z1354⟩,⟨(R u103 Z2013 103),Z5856,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2763,(R Z6972 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3826,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5148 u14 14) u78 78),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨(R Z2887 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z941,(R (R Z4166 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1654 u128 128),(R Z5385 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2337 45),Z6612,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,Z7546,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z7745,(R u1 Z42 1)⟩,⟨Z1195,(R (R Z4795 u72 72) u84 84),Z1195,Z1195⟩,⟨Z1867,Z5659,Z1867,Z1867⟩,⟨Z2626,(R (R Z6838 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z283,Z3653,Z283,Z283⟩,⟨Z1385,(R (R Z5090 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2046,Z5996,Z2046,Z2046⟩,⟨Z2782,(R (R Z7026 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1492 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2242,Z6408,Z2242,Z2242⟩,⟨(R u42 Z2952 42),(R (R Z7277 u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z998,(R (R Z4186 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1759 u106 106),(R Z5417 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u80 Z2474 80),(R (R Z6672 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3072,(R (R Z7587 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z7776,(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z4822 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1934,Z5711,Z1934,Z1934⟩,⟨Z2666,Z6860,Z2666,Z2666⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3722,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1410,(R (R Z5110 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2067,Z6068,Z2067,Z2067⟩,⟨Z2817,Z7122,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z589 12),(R Z4012 u72 72),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1533 93),(R Z5328 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u12 Z2260 12),(R Z6484 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2994,Z7356,Z2994,Z2994⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4300 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),Z5495,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2515 113),Z6734,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3101 u128 128),(R Z7643 u24 24),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,Z7818,(R u65 Z127 65)⟩,⟨Z1330,(R Z4849 u72 72),Z1330,Z1330⟩,⟨Z1965,Z5778,Z1965,Z1965⟩,⟨Z2734,(R Z6905 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z406,Z3767,Z406,Z406⟩,⟨Z1426,(R (R Z5128 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u42 Z2151 42),Z6180,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2843,Z7221,Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4140 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5359 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2303 45),Z6544,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3017,Z7494,Z3017,Z3017⟩⟩,⟨⟨Z1134,Z4604,Z1134,Z1134⟩,⟨Z1832,Z5558,Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6768,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3183,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3261 u111 111) u128 128),(R (R Z7722 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4763 u14 14) u72 72) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1855,Z5613,Z1855,Z1855⟩,⟨(R u49 Z2590 49),(R Z6819 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z218,Z3620,Z218,Z218⟩,⟨Z1358,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1358,Z1358⟩,⟨(R u103 Z2022 103),Z5872,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2770,(R Z6976 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3843,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1471 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2219,Z6268,Z2219,Z2219⟩,⟨(R Z2892 u128 128),Z7251,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z962,(R (R Z4171 u14 14) u78 78),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5389 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z6628 u64 64) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3047,(R (R Z7560 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z7749,(R u65 Z62 65)⟩,⟨Z1199,(R Z4799 u72 72),Z1199,Z1199⟩,⟨Z1871,Z5668,Z1871,Z1871⟩,⟨Z2647,Z6842,Z2647,Z2647⟩⟩,⟨⟨(R Z296 u72 72),Z3675,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1391,(R (R Z5096 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2050,Z6008,Z2050,Z2050⟩,⟨Z2786,(R (R Z7067 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z568 12),Z3880,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5185 u14 14) u78 78),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6428,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u42 Z2962 42),(R (R Z7286 u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z1005,(R Z4264 u84 84),Z1005,Z1005⟩,⟨(R Z1763 u106 106),Z5430,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2490 49),Z6692,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,Z7606,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,(R (R Z7795 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R Z4827 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1940,Z5724,Z1940,Z1940⟩,⟨(R Z2676 u84 84),(R (R Z6868 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3737,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,(R (R Z5114 u14 14) u78 78),Z1414,Z1414⟩,⟨(R Z2082 u72 72),Z6084,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2821 103),(R (R Z7151 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4044 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5338 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2274,Z6496,Z2274,Z2274⟩,⟨(R Z2998 u106 106),Z7371,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z1114,Z4350,Z1114,Z1114⟩,⟨Z1820,Z5505,Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6742,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3105,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R (R Z7831 u64 64) u128 128),Z139⟩,⟨Z1337,(R Z4864 u72 72),Z1337,Z1337⟩,⟨Z1969,Z5784,Z1969,Z1969⟩,⟨Z2743,Z6910,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z440 65),Z3774,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1430 12),(R (R Z5134 u14 14) u78 78),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u42 Z2158 42),Z6196,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7231 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z907,(R (R Z4146 u14 14) u78 78),Z907,Z907⟩,⟨Z1606,(R Z5363 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z1139,Z4688,Z1139,Z1139⟩,⟨Z1836,Z5582,Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z6772,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3206 u128 128),Z7690,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37443 ok37443)
