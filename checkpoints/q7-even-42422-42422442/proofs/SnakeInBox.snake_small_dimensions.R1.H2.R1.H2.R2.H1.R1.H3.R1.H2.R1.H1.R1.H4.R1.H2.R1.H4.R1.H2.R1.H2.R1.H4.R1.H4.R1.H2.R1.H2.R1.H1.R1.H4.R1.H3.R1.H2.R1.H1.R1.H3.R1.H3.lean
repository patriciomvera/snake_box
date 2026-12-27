import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 57349) (lf 57349)) (node (lf 253979) (lf 8264952076524132401176) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 137997836484616) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 130852286480488) (lf 1990887) (lf 1990887))) (node (node (lf 13355901063) (lf 878287699444989976) (lf 13355901063) (lf 13355901063)) (node (lf 10847144904496058220550) (lf 8265096193911231774748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772262603) (lf 891797947900542990) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 6789077437138304417806) (lf 15906676909) (lf 15906676909))) (node (node (lf 7526974222789667537028) (lf 1008901980485607470) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 105564391079976) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 16845832248) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089211) (lf 114360350015526) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190675) (lf 6420241635954756255760) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 8265105211006091182126) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 16845176880) (lf 14564368537) (lf 14564368537)) (lf 3309863))) (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 990895282651873428) (lf 7896161310237346398232) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304824) (lf 1130537656016338952) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 639585920856735752) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520455) (lf 878296495806578716) (lf 11342520455) (lf 11342520455)) (node (lf 57727649128487) (lf 8264916051025648255006) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510062301381) (lf 738675560972320788) (lf 121510062301381) (lf 121510062301381)) (node (lf 1949932) (lf 747675610448707598) (lf 1949932) (lf 1949932))) (node (node (lf 6420178585566483398790) (lf 17047249022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943849737030778894) (lf 9371954888128416448552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771093) (lf 15973179502) (lf 134704738771093) (lf 134704738771093)) (node (lf 3162371) (lf 12348883000) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 117657408552976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703129) (lf 9371909858729212428340) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 1071957876786708536) (lf 1728715) (lf 1728715)) (lf 3178809))) (node (node (node (lf 4630683653) (lf 3342711) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 9371702679952213475356) (lf 303139) (lf 303139)) (node (lf 11953868503918561476612) (lf 1130504670935449612) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986798663) (lf 7969741112153366380552) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 11476787339) (lf 11476787339)) (node (lf 101716168335497) (lf 123155906297886) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436399631) (lf 1071941933398343700) (lf 5436399631) (lf 5436399631)) (node (lf 7852679253) (lf 114359142055956) (lf 7852679253) (lf 7852679253))) (node (node (lf 44533509398537) (lf 1144031961552699459) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189333009) (lf 123156845821996) (lf 26941189333009) (lf 26941189333009)) (node (lf 65427317907527) (lf 1107975678689460260) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326217) (lf 7305658340891777351716) (lf 3326217) (lf 3326217))) (node (node (lf 963857191877664902) (lf 6346391613663047041048) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548443) (lf 7896125303430559924288) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 1130537660042870852) (lf 6510338079) (lf 6510338079)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 756694357259911184) (lf 2617319431) (lf 2617319431)) (node (lf 125906229469349) (lf 7822230220953321111580) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027382981) (lf 1130537656284774412) (lf 14027382981) (lf 14027382981)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 918841537642201128) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 1130517865746268182) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 6125057705276382412822) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 8264843985735028801552) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 8264952088618760306734) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1071947981182058534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473693) (lf 9076870031144286797860) (lf 3473693) (lf 3473693))) (node (node (lf 101715094462613) (lf 94568200896536) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575901) (lf 137998641618964) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 1130522267685158992) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195219)))) (node (node (node (node (lf 286727) (lf 3375457) (lf 286727) (lf 286727)) (node (lf 1302683) (lf 116558433779736) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 1130511267736879112) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 138005219033192) (lf 1925315) (lf 1925315))) (node (node (lf 22541129293831) (lf 878297595049787416) (lf 22541129293831) (lf 22541129293831)) (node (lf 783718705347707014) (lf 6346436652957855711262) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 972862741193359374) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 9529851918) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980976582788) (lf 1008905279020490804) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062952877763674252) (lf 139649252048936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158293) (lf 13288128539) (lf 64327135158293) (lf 64327135158293)) (node (lf 208914994790460) (lf 12348489776) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 86321931657349) (lf 7527046280379342618640) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 138004682096688) (lf 778323) (lf 778323)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 34636696838159) (lf 6346391615862070296604) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953551032) (lf 1130481581190922252) (lf 12953551032) (lf 12953551032)) (node (lf 15906676901) (lf 675614714117668872) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001325701) (lf 918841536836894748) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061861) (lf 7822203200455068467230) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793800333) (lf 137998641790996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1933520) (lf 972855590743572494) (lf 1933520) (lf 1933520))) (node (node (lf 783713206245908614) (lf 1008911880586788928) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015105872015) (lf 7895990184446622285868) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117540287063797563540) (lf 16510050422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293443) (lf 135253218738246) (lf 3293443) (lf 3293443))) (node (node (lf 10256777027746147745798) (lf 7822284257551779889168) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953526441) (lf 117660629778496) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 891820488761327684) (lf 1663131) (lf 1663131)) (lf 3506491))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 7084324429206577840156) (lf 1400995) (lf 1400995)) (node (lf 14295867589) (lf 1130512367516958732) (lf 14295867589) (lf 14295867589)) (node (lf 16040911047) (lf 1062924286098276360) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 954849988058832926) (lf 24740152582155) (lf 24740152582155)) (node (lf 92919873962120) (lf 7896071241543333707806) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449665551) (lf 16845553686) (lf 7449665551) (lf 7449665551)) (node (lf 16443662549) (lf 738671705970737172) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605734408) (lf 6198790635077291409424) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 8265006130714777223212) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151126) (lf 882796796832153638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408145) (lf 828752495148138532) (lf 3408145) (lf 3408145))) (node (node (lf 31337759301641) (lf 7084261376612771282968) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 8265096213702441074752) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 1130517868967493702) (lf 778271) (lf 778271)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 878296495001272336) (lf 4764852231) (lf 4764852231)) (node (lf 125905692565637) (lf 105563585773596) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382921) (lf 698140415144149006) (lf 14027382921) (lf 14027382921)) (node (lf 16040943819) (lf 738667307924226060) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 864785690951942188) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416805) (lf 9371720700947792756776) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712273) (lf 1130533258909286422) (lf 1712273) (lf 1712273)) (node (lf 140204310323415) (lf 91270471270436) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161207443) (lf 6420178585559972954128) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 117659421818926) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348761) (lf 1107976778201088038) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408159) (lf 91266444820518) (lf 3408159) (lf 3408159))) (node (node (lf 119309428007063) (lf 7895981166252251250712) (lf 119309428007063) (lf 119309428007063)) (node (lf 499765) (lf 1130480481410842632) (lf 499765) (lf 499765)) (node (lf 123709823844560) (lf 1130534362313244752) (lf 123709823844560) (lf 123709823844560)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 10478020865789331144716) (lf 7527136356769936703512) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114341567) (lf 1130522262853320712) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069))) (node (node (lf 9740061028098481635332) (lf 954870333587488792) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035923583015338118) (lf 7527028273677414498334) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1062934733740933134) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 118756785979406) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080514063) (lf 13690830915) (lf 2080514063) (lf 2080514063)) (node (lf 26941189349415) (lf 9371810772940340330536) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 16846028880) (lf 64327135043605) (lf 64327135043605)) (node (lf 1148555360443678910) (lf 14496235568) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117110136316053) (lf 7527055287578597376016) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 7527136372163099492404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 1130511270958104632) (lf 1810643) (lf 1810643)) (lf 3506479))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 10551960982613777399822) (lf 7895918118056491204636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 1130485979237498892) (lf 680003) (lf 680003)) (node (lf 1099008066820014244) (lf 101164197019656) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10268844169) (lf 1008913529384468508) (lf 10268844169) (lf 10268844169)) (node (lf 57728185999397) (lf 98966650126366) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 891797948303196180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 972855591817641998) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 1144019866924638272) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176664260774) (lf 7527082324569524437036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 882795697320525860) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 130856380121176) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 9371864802941729341456) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 123158993305676) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 1130522266879852612) (lf 15101304989) (lf 15101304989)) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 95667980976156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 1130522263121756172) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 972852293282758664) (lf 15503777959) (lf 15503777959))) (node (node (lf 42332338626565) (lf 774711505823563816) (lf 42332338626565) (lf 42332338626565)) (node (lf 1400875) (lf 9371864810638310735902) (lf 1400875) (lf 1400875)) (node (lf 12322920488879004368910) (lf 85222217875478) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443547829) (lf 101165136543766) (lf 16443547829) (lf 16443547829))) (node (node (lf 114908697043081) (lf 7526956208386795044880) (lf 114908697043081) (lf 114908697043081)) (node (lf 11215908654132681342992) (lf 9371864818334892130348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804116164759) (lf 936839992360697894) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195157) (lf 90166933192740) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 6420223625954293252120) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056371) (lf 9371954901322555981888) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 138001997692998) (lf 15101321375) (lf 15101321375)) (lf 3457357))) (node (node (node (lf 9597689991) (lf 878307490117713936) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 139648446742556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564237449) (lf 738675560569667598) (lf 14564237449) (lf 14564237449)) (node (lf 7315742797) (lf 972854491231944716) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293082253) (lf 1008900885470511148) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651620) (lf 8264925063722461151272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102158438002440724053245970) (lf 1130538756467507222) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577667257) (lf 114360215797796) (lf 16577667257) (lf 16577667257))) (node (node (lf 29139004465171) (lf 6346436645261274316816) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 7822284274044454305838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509781) (lf 138001863180336) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522847) (lf 101162049536048) (lf 3522847) (lf 3522847))) (node (node (lf 119309428007049) (lf 7084333434206809341976) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559221) (lf 1130484879457419272) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 138003205652568) (lf 942147) (lf 942147)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 121506572181645) (lf 9371810764144247308312) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 78074452492296) (lf 7047258149) (lf 7047258149))) (node (node (lf 92918464454791) (lf 1143997876692082712) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 94568603549726) (lf 22542605918217) (lf 22542605918217)) (node (lf 12248998395249496195084) (lf 1130538755930636302) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773452463) (lf 6789140487533087719438) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 8265096200508301541416) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308434414017740820) (lf 1269864) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040481) (lf 16375513136) (lf 1040481) (lf 1040481))) (node (node (lf 6641530511650192507012) (lf 9371756716550672252944) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638497305) (lf 8265060178308352278580) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 1130517868027969592) (lf 1827027) (lf 1827027)) (lf 3244337))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1409392645) (lf 1409392645)) (node (lf 999886538786652302) (lf 92369446043676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 1130494775330652172) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 135249057988616) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 878296495940796446) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128457) (lf 105563719991326) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 1130522263658627092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398543) (lf 963886874261880899) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365801) (lf 9371756731943835041836) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426915254343) (lf 90170356203556) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 135255903092846) (lf 3178761) (lf 3178761))) (node (node (lf 711652314142883974) (lf 7084252369413516525592) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11584834534455200006170) (lf 123159664394326) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008927826794610844) (lf 1130533261996294212) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 3277185) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 9371729701549977747484) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 1130533258238197772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621353597059760168) (lf 82472767504396) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 42333143932933) (lf 11275624488) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772000427) (lf 9371909846634584522782) (lf 15772000427) (lf 15772000427)) (node (lf 6510223377) (lf 1130511268676403222) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086116386390102) (lf 10067181590) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 114358941237384) (lf 6420169578360718196752) (lf 114358941237384) (lf 114358941237384)) (node (lf 3557187603) (lf 9371909854331165917228) (lf 3557187603) (lf 3557187603)) (node (lf 8191327264458147414166) (lf 91269867831334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424537) (lf 8781532974780047196196) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560988180) (lf 7895963151853741735960) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150015983770) (lf 9371954907919625748556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (lf 3408207))) (node (node (node (lf 10134610055) (lf 963877532305375248) (lf 10134610055) (lf 10134610055)) (node (lf 56628003282983) (lf 8265006121918684200988) (lf 56628003282983) (lf 56628003282983)) (node (lf 118760544960648) (lf 137998239137806) (lf 118760544960648) (lf 118760544960648)) (node (lf 13429720636300764741676) (lf 666610813397794830) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112710479093893) (lf 13087653934) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 7527082322370501181480) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16309215443) (lf 393243) (lf 16309215443) (lf 16309215443)) (node (lf 135256306548920) (lf 134151425392676) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 29139004465157) (lf 7527028265980833103888) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 7896125293534955274286) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777879) (lf 138002668585008) (lf 1777879) (lf 1777879)) (node (lf 3309861) (lf 972886377069330480) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850667656) (lf 9371729699350954491928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 738675560167014408) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1130537661385048152) (lf 1990885) (lf 1990885)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 221203) (lf 9371756720948718764056) (lf 221203) (lf 221203)) (node (lf 4362592287) (lf 828747552714588168) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 138004682096744) (lf 1892547) (lf 1892547))) (node (node (lf 13356032135) (lf 711652308504789016) (lf 13356032135) (lf 13356032135)) (node (lf 96218610196615) (lf 9371900838335818137628) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 1130512367651176462) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 7969669057857863204878) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 12080930868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 112161460944936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369429) (lf 13153894427) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056435) (lf 118758396592166) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235091) (lf 6641602564839673528336) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 9371909855430677545006) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843417) (lf 129752774836272) (lf 1843417) (lf 1843417)) (lf 3326247))) (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 990895282651873420) (lf 8265096191712208519192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 1107970729612066824) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 81372987424776) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 878297595318222876) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 9371720695450234617886) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323589) (lf 747682760227078164) (lf 130306155323589) (lf 130306155323589)) (node (lf 15973843152) (lf 828740400520232974) (lf 15973843152) (lf 15973843152))) (node (node (lf 711647915559436422) (lf 918839882200670272) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 96218744414351) (lf 95669054717996) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 16846274670) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195139) (lf 135252279214136) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957885309060) (lf 123154966773776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 9371954894725486215220) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 6420241642551826022428) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 882790748511567884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 828737101985349640) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 864777994370547742) (lf 13624270987) (lf 13624270987)) (node (lf 101716168319113) (lf 139648580960286) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747471) (lf 1130534358286712852) (lf 7449747471) (lf 7449747471)) (node (lf 7852679221) (lf 118757188632596) (lf 7852679221) (lf 7852679221))) (node (node (lf 10035389073414974177288) (lf 1144037461594194016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416622097) (lf 139649520484396) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 91269867372582) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 7969741127546529169444) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 6420178589958019465240) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 8265060184905422045248) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 1107993270875504708) (lf 778327) (lf 778327)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 878294295977984016) (lf 4764803079) (lf 4764803079)) (node (lf 125905424130181) (lf 7896017197248293535772) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564253893) (lf 1107970729880502284) (lf 14564253893) (lf 14564253893)) (node (lf 13355938164705535279146) (lf 114358605185036) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95117487743115) (lf 1144006672784883747) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131685) (lf 7527046293573482151976) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 1130522263792844822) (lf 15101206733) (lf 15101206733)) (node (lf 17114783959) (lf 738672805482364950) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 9371648630159615164432) (lf 12013707411) (lf 12013707411)) (node (lf 1089970077883973778) (lf 9371756733043346669614) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 828753594659766310) (lf 3490077) (lf 3490077))) (node (node (lf 119307280507029) (lf 7084324427007554584600) (lf 119307280507029) (lf 119307280507029)) (node (lf 532541) (lf 2056219) (lf 532541) (lf 532541)) (node (lf 123709958095064) (lf 114359612014672) (lf 123709958095064) (lf 123709958095064)) (lf 3375445)))) (node (node (node (node (lf 548871) (lf 3408225) (lf 548871) (lf 548871)) (node (lf 1269907) (lf 117657945423896) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 891797947497889800) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 1071986464089030764) (lf 1925283) (lf 1925283))) (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583082487970) (lf 6420223629252828135454) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535388921925) (lf 1130522263255973902) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 101164599672846) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7527136365566029725736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 13288824902) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089087) (lf 13153894448) (lf 2089087) (lf 2089087))) (node (node (lf 99516339658901) (lf 9371720687753653223440) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 117659824472116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 138005084799024) (lf 778315) (lf 778315)) (lf 3506477))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 52228882882575) (lf 6641539521041959993372) (lf 52228882882575) (lf 52228882882575)) (node (lf 565315) (lf 698139315498287116) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 954870333855924252) (lf 10268778629) (lf 10268778629)) (node (lf 26940786647049) (lf 7895990176750040891422) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 1130504671472320532) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 78072305287182) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 1008911876090257472) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458746023) (lf 8264925065921484406828) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406036) (lf 16846340214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 13959495760) (lf 3318163) (lf 3318163))) (node (node (lf 87421443301523) (lf 8265006115321614434320) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 123158187999296) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 1130512371275055172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 7527046286976412385308) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 936833944040112140) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 1098953083654111240) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 1008895937332641822) (lf 24740957888523) (lf 24740957888523)) (node (lf 828755251310133384) (lf 8265006123018195828766) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12322920488879407054918) (lf 738675561106538518) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662517) (lf 972858889278455828) (lf 16443662517) (lf 16443662517))) (node (node (lf 79724190736521) (lf 6420151563962208682000) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 9371810775139363586092) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804250415303) (lf 1130511269750145062) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457297) (lf 882795691481890852) (lf 3457297) (lf 3457297))) (node (node (lf 48929945346057) (lf 7526983234382605828120) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056383) (lf 9371900858127027437632) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 972886381565771846) (lf 8523603999) (lf 8523603999)) (lf 3375437))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (node (lf 6641602578041397330052) (lf 112160655638556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564253833) (lf 1130485979371716622) (lf 14564253833) (lf 14564253833)) (node (lf 16040943787) (lf 7969732107153134878732) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 878307491996762156) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926672416781) (lf 95668786282536) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206673) (lf 1130534358420930582) (lf 15101206673) (lf 15101206673)) (node (lf 1144050111280365782) (lf 11006246948) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 1130538757541249062) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440927) (lf 1098969576328527910) (lf 3440927) (lf 3440927))) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 698136016694919176) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1130537660848177232) (lf 843877) (lf 843877)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1279038238836817932) (lf 7822284261949826400280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819226783) (lf 85221278810120) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1108016360619688046) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740061028098951421958) (lf 963853888912908312) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1384489) (lf 8264898036627138740254) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 1130533258372415502) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 9530310670) (lf 17114718439) (lf 17114718439))) (node (node (lf 3154255887) (lf 13691805772) (lf 3154255887) (lf 3154255887)) (node (lf 26941189316623) (lf 8265060171711282511912) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 14496235547) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1148555360443547838) (lf 852016) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99516339626117) (lf 9371729694952907980816) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 7822284277342989189172) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 891813891691561016) (lf 1810635) (lf 1810635)) (lf 3522863))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 86441664369572064459407374) (lf 8264852999531353325596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 10403020812) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 114358336749576) (lf 1892455) (lf 1892455))) (node (node (lf 11342585993) (lf 878294296917508126) (lf 11342585993) (lf 11342585993)) (node (lf 57727112224777) (lf 7896017198347805163550) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 1130512368053829652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 82473304375316) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 954875276826345539) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071952929991475342) (lf 7822230229749414133804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 135254426697816) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879239) (lf 9371954874934276915216) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 139651667968076) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 107762542248004) (lf 14832804045) (lf 14832804045)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 7084333436405832597532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 85221547245580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 78074720927756) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 878296496611885096) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485291) (lf 8265096195010743402526) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 137998776008726) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 108861718052886) (lf 16443416757) (lf 16443416757))) (node (node (lf 79724123619464) (lf 9371630615761105649680) (lf 79724123619464) (lf 79724123619464)) (node (lf 11215908654132681310224) (lf 8265096202707324796972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122609976533143) (lf 1130517866820010022) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 1071946878650023972) (lf 3326231) (lf 3326231))) (node (node (lf 48932092846101) (lf 92369177608216) (lf 48932092846101) (lf 48932092846101)) (node (lf 1400987) (lf 8265096220299510841420) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 1062958374113345606) (lf 17114587351) (lf 17114587351)) (lf 3490125))) (node (node (node (lf 10134560903) (lf 918841536031588368) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 7527136358968959959068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335753) (lf 747682759824424974) (lf 14564335753) (lf 14564335753)) (node (lf 7315693645) (lf 7674674273965792755724) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479126669) (lf 1008900880973979692) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421184014633310388236) (lf 9371729708147047514152) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430150867) (lf 11007123492) (lf 14430150867) (lf 14430150867)) (node (lf 16443449529) (lf 118758262374436) (lf 16443449529) (lf 16443449529))) (node (node (lf 29139004497941) (lf 6420223621556246741008) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 8265006131814288850990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384981) (lf 108862053597232) (lf 14564384981) (lf 14564384981)) (node (lf 3178789) (lf 891820483057057840) (lf 3178789) (lf 3178789))) (node (node (lf 972861642219094152) (lf 7527055291976643887128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 1130485978969063432) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130533263338471512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473751)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 121508719730837) (lf 7822338305145354944536) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362543153) (lf 1071941932593037320) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 6124958618387998687240) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907719) (lf 756694358065217564) (lf 9731907719) (lf 9731907719)) (node (lf 57727112241189) (lf 7084324430306089467934) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386380) (lf 698140415546802196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144045712696983726) (lf 7969732108252646506510) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 9371900844932887904296) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704470319301) (lf 2056296) (lf 134704470319301) (lf 134704470319301)) (node (lf 1040449) (lf 16509747248) (lf 1040449) (lf 1040449))) (node (node (lf 7822122132367603810436) (lf 105562780467216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953443865) (lf 8265096207105371308084) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1130522266074546232) (lf 1827019) (lf 1827019)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3162487) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459926) (lf 7084306414808068325404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 85221546786828) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 738665108900970504) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 810734798842003486) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999369) (lf 112160789856286) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436432455) (lf 85222084116500) (lf 5436432455) (lf 5436432455)) (node (lf 16309182643) (lf 91269397528596) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 1008922871206674499) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 1062939682415673380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 135256305746036) (lf 3211529) (lf 3211529))) (node (node (lf 7895918115861830975622) (lf 7895909108658213191704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 139652339056726) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1071964473856475204) (lf 6510338135) (lf 6510338135)) (lf 3227973))) (node (node (node (lf 1105927) (lf 878285499884830736) (lf 1105927) (lf 1105927)) (node (lf 95119098552453) (lf 98966515908636) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 1071941932861472780) (lf 15503909063) (lf 15503909063)) (node (lf 1621353597059760168) (lf 675616913140924428) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 42334217805837) (lf 13087604776) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 9371954882630858309662) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 891797948437413910) (lf 53331750395921) (lf 53331750395921)) (node (lf 1684411689229664342) (lf 130851950936086) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 114358941221000) (lf 6641530507245635469328) (lf 114358941221000) (lf 114358941221000)) (node (lf 7717953587) (lf 9371954890327439704108) (lf 7717953587) (lf 7717953587)) (node (lf 9076798002144061571222) (lf 137999850209318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375389) (lf 891802893152731172) (lf 3375389) (lf 3375389))) (node (node (lf 10330573028832560988168) (lf 8264898033328603856920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548349) (lf 8265105231896812109908) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 1098987171132375110) (lf 6510338137) (lf 6510338137)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 1008895936393117712) (lf 11208351879) (lf 11208351879)) (node (lf 10846892702916925472774) (lf 9371810766343270563868) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118761216065672) (lf 1130504671069667342) (lf 118761216065672) (lf 118761216065672)) (node (lf 15906726093) (lf 82472901722126) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 864786790463569966) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 7822230227550390878248) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 1269808) (lf 14430134419) (lf 14430134419)) (node (lf 135256306548920) (lf 135250937036836) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 46732801187861) (lf 7895963147455695224848) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 8265060175009817395246) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384921) (lf 118757658394672) (lf 14564384921) (lf 14564384921)) (node (lf 3326245) (lf 108858631045168) (lf 3326245) (lf 3326245))) (node (node (lf 972878684850651272) (lf 98966247473176) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 747682759421771784) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130538760896692312) (lf 1876163) (lf 1876163)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 221195) (lf 105563317338136) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 1130504670667014152) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 138005084799080) (lf 1892515) (lf 1892515))) (node (node (lf 1122313) (lf 878294296514854936) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 9371909845535072895004) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 936833944174329870) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 90169483231246) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980976582794) (lf 13087703092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877763674276) (lf 117659019165736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135158341) (lf 13154607172) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056427) (lf 11140923430) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626131) (lf 94567664025616) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 9371954891426951331886) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272217) (lf 138004547862576) (lf 15101272217) (lf 15101272217)) (lf 3391789))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 8117414155484147122316) (lf 9371900836136794882072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953567420) (lf 1130538755527983112) (lf 12953567420) (lf 12953567420)) (node (lf 16443613413) (lf 666607514862911496) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 10940022812) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999399) (lf 95668115193886) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724033677) (lf 1130494775867523092) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973843152) (lf 882783596853985294) (lf 15973843152) (lf 15973843152))) (node (node (lf 783705509597364358) (lf 954868679756505152) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 16846323828) (lf 134704470204565) (lf 134704470204565)) (node (lf 3219847) (lf 114362363281476) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 112163071557696) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 1130537659237564472) (lf 1728667) (lf 1728667)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 1130511268005314572) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 972852292208689160) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 878307491057238046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 7527136360068471586846) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449698375) (lf 1130537656821645332) (lf 7449698375) (lf 7449698375)) (node (lf 7852433461) (lf 9932963860) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035389090457605750796) (lf 1144037459110920259) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605737) (lf 7822284272944942678060) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 137999849750566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 747687705076613156) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 6641539518842936737816) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 9371864829330008408128) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (lf 3260743))) (node (node (node (lf 1543626759) (lf 774708755769425936) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499013) (lf 8264952078723155656732) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 698139315632504846) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 783720904101576748) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538393350181) (lf 7822194198753371848744) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432081) (lf 85222218334230) (lf 14027432081) (lf 14027432081)) (node (lf 16577781975) (lf 738672809240461334) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 6198817656675055681552) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 105564793733166) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1098969578946330662) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 882796790993518630) (lf 3522845) (lf 3522845))) (node (node (lf 101715094462601) (lf 7527046284777389129752) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 138005084799003) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 138002668781648) (lf 123709958095056) (lf 123709958095056)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 1269899) (lf 123155503644696) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 1130512367248523272) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1130534364192292972) (lf 1990819) (lf 1990819))) (node (node (lf 79790579942186610048679940) (lf 864774695835664408) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 92369580261406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 85221681463310) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 107761669537806) (lf 8523735087) (lf 8523735087))) (node (node (lf 25839664226315) (lf 12885450816) (lf 25839664226315) (lf 25839664226315)) (node (lf 1062952877763625100) (lf 7822284270745919422504) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 16845946950) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800687) (lf 13288128560) (lf 8523800687) (lf 8523800687))) (node (node (lf 117108525703317) (lf 95667175669776) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297153620230170) (lf 138005219033136) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 86871887822876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 1130484879725854732) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520453) (lf 963877533110681628) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128485) (lf 8264925058224903012382) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629901) (lf 882790749048438804) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679251) (lf 7674674275065304383502) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 1008913531800387648) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 98967589650476) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 747687708499165220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326211) (lf 129756331606096) (lf 3326211) (lf 3326211))) (node (node (lf 118207768879251) (lf 9371810759746200797200) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 139650862661696) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 936856485035114564) (lf 15101305045) (lf 15101305045)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 1130517865075179532) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 1107960283043069960) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 1008893184392585246) (lf 42333143932939) (lf 42333143932939)) (node (lf 101166412513416) (lf 9371810767442782191646) (lf 101166412513416) (lf 101166412513416)) (node (lf 12322848423588385046542) (lf 747682760361295894) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 134706483601589) (lf 90170020102166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697059469) (lf 6641512492847125954576) (lf 114908697059469) (lf 114908697059469)) (node (lf 11215908654132681343016) (lf 7822338316140471222316) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441649815) (lf 891803996086911014) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490065) (lf 891802890870849572) (lf 3490065) (lf 3490065))) (node (node (lf 48932092846103) (lf 7895918115857467949080) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 8265105220901695832128) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1130522267014070342) (lf 15101321431) (lf 15101321431)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 13087408144) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 117658213859356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564335813) (lf 10403037198) (lf 14564335813) (lf 14564335813)) (node (lf 9224444023324234301610) (lf 828739301008605196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 918828892922937388) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 7084333443002902364200) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1098963531296833558) (lf 1728595) (lf 1728595)) (node (lf 16577896665) (lf 101166076067876) (lf 16577896665) (lf 16577896665))) (node (node (lf 1220629) (lf 7084261372214724771856) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 139649654702126) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346977364) (lf 138001057775664) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3473695) (lf 828753597881057318) (lf 3473695) (lf 3473695))) (node (node (lf 119307280490633) (lf 9371720692151699734552) (lf 119307280490633) (lf 119307280490633)) (node (lf 499757) (lf 1130481580922486792) (lf 499757) (lf 499757)) (node (lf 942183) (lf 1130538760359821392) (lf 942183) (lf 942183)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1279055281468424212) (lf 7896071238244798824472) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17114325167) (lf 137997836943368) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740061028098951421956) (lf 1008895936929988632) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26940786663461) (lf 9371702681051725103134) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 1071941932995690510) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 129751902421006) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154370575) (lf 14227767363) (lf 3154370575) (lf 3154370575)) (node (lf 61026184060967) (lf 9371864816135868874792) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544182333624451366932) (lf 14496784472) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1148555359906676926) (lf 15838576688) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117108525670533) (lf 98965710602256) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542185) (lf 8265006135112823734324) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 1130512370469748792) (lf 2056413) (lf 2056413)) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 105014031999119) (lf 9371657643955939688476) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 738675560435449868) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 118756383326216) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342651529) (lf 774708756708950046) (lf 11342651529) (lf 11342651529)) (node (lf 31339370061833) (lf 8264952079822667284510) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132620) (lf 936833944576983060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 6124994653782087483412) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 1008918473160097859) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176664260750) (lf 7896017206044386557996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 1130512369127571492) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 16509747304) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532435) (lf 6641530511643681980440) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 123159530176596) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 138001863475268) (lf 14832803997) (lf 14832803997)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 7895990175650529263644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 137998105378828) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 639588116121894924) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 42333143965709) (lf 783718705078321192) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745468587) (lf 9371900839435329765406) (lf 11745468587) (lf 11745468587)) (node (lf 6510223437) (lf 1130504671606538262) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 114359276273686) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936828446616682632) (lf 6198808649475800924176) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11215908654132547092496) (lf 9371900847131911159852) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 135804116066455) (lf 972868789379727398) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375385) (lf 828752498369429540) (lf 3375385) (lf 3375385))) (node (node (lf 48932092846089) (lf 7084306412609045069848) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056363) (lf 9371900864724097204300) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130533262130511942) (lf 14967038111) (lf 14967038111)) (lf 3539277))) (node (node (node (lf 11208302727) (lf 954842291477438480) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 7822284264148849655836) (lf 1368103) (lf 1368103)) (node (lf 118761216065732) (lf 1130494775464869902) (lf 118761216065732) (lf 118761216065732)) (node (lf 7315693613) (lf 7969876222341210996748) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 1008913530458210348) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 98967321215016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309199059) (lf 11141341222) (lf 16309199059) (lf 16309199059)) (node (lf 16510779608) (lf 11006705700) (lf 16510779608) (lf 16510779608))) (node (node (lf 46731190542357) (lf 92368640737296) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9371810776238875213870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 138001997414448) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 972885277557686320) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667668) (lf 7822203197156533583896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 10402988040) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1071975468972752984) (lf 1892581) (lf 1892581)) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 7896125281440327368728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 1130534357481406472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 639585917098639368) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325703) (lf 878294296783290396) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061863) (lf 7527046288075924013086) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124496039062568972) (lf 1130485979774369812) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040960209) (lf 747675606690611214) (lf 16040960209) (lf 16040960209))) (node (node (lf 96217938911371) (lf 15033983072) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 8265105207707556298792) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 15838961772) (lf 134704738771141) (lf 134704738771141)) (node (lf 794689) (lf 114361557975096) (lf 794689) (lf 794689))) (node (node (lf 7822230220957885309074) (lf 112159850332176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405154423310975000) (lf 9371900851529957670964) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2056415) (lf 138001058168888) (lf 2056415) (lf 2056415)) (lf 3326257))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459918) (lf 7527028272577902870556) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412128261) (lf 137998104920076) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 7969732104954111623176) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 10603749406) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335525) (lf 116558836432926) (lf 101716168335525) (lf 101716168335525)) (node (lf 6376005703) (lf 137998642249748) (lf 6376005703) (lf 6376005703)) (node (lf 9224480056519836713138) (lf 9932505108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 1144030862041055299) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189365777) (lf 112161729380396) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254295) (lf 1071946881670430756) (lf 65426915254295) (lf 65426915254295)) (node (lf 3227913) (lf 747687701318516772) (lf 3227913) (lf 3227913))) (node (node (lf 963857191877664914) (lf 8264843990133075312664) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548467) (lf 139653010145376) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 1130534361507938372) (lf 794719) (lf 794719)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 878287698908119056) (lf 1006706695) (lf 1006706695)) (node (lf 125905692598437) (lf 7084360458003596869660) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430036103) (lf 1130534357749841932) (lf 14430036103) (lf 14430036103)) (node (lf 197919140266024) (lf 90169349013516) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 80999653353768227677749252) (lf 878307491728326696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 6420241649148895789096) (lf 15772016811) (lf 15772016811)) (node (lf 1513262256791060496) (lf 1130512368188047382) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 17114783987) (lf 134150485868566) (lf 17114783987) (lf 17114783987))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 98967723868206) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1062940781927301158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391773) (lf 972867686445547556) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028832560971784) (lf 9371702677753190219800) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575925) (lf 9371909876321398472788) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 1130537660177088582) (lf 6510288977) (lf 6510288977)) (lf 3539279))) (node (node (node (lf 13355835527) (lf 1008885487811190800) (lf 13355835527) (lf 13355835527)) (node (lf 10847144907794660253730) (lf 8265060165114212745244) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 118761216049288) (lf 882790748645785614) (lf 118761216049288) (lf 118761216049288)) (node (lf 15906726061) (lf 6051207674188580175886) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 878307492130979886) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 8264952085320225423400) (lf 103915460010125) (lf 103915460010125)) (node (lf 8929188018558074372242) (lf 2056240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16510550200) (lf 11140464678) (lf 16510550200) (lf 16510550200))) (node (node (lf 83418980732527781374738436) (lf 8264898028930557345808) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 8265096203806836424750) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777877) (lf 138003205521456) (lf 1777877) (lf 1777877)) (node (lf 3162407) (lf 118754235842608) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 7084360455804573614104) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 1130494775062216712) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876131) (lf 129752774836328) (lf 1876131) (lf 1876131)) (lf 3391835))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 1286299) (lf 112160387203096) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 882790748243132424) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 135250333057128) (lf 1990891) (lf 1990891))) (node (node (lf 13745036271623) (lf 878296495538143256) (lf 13745036271623) (lf 13745036271623)) (node (lf 127004935774343) (lf 9371954881531346681884) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053954476615417994) (lf 1130517865209397262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 864790088998453300) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 123156577386536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 16845930564) (lf 46734814781461) (lf 46734814781461)) (node (lf 958573) (lf 135251071254566) (lf 958573) (lf 958573))) (node (node (lf 117108525670547) (lf 7084324422609508073488) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777817) (lf 130852286480432) (lf 1777817) (lf 1777817)) (lf 3440941))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 9371909843336049639448) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 698136016963354636) (lf 12953567416) (lf 12953567416)) (node (lf 15906676933) (lf 82472499068936) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907717) (lf 10469531676) (lf 9731907717) (lf 9731907717)) (node (lf 57727112241161) (lf 7084333437505344225310) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 85222083657748) (lf 130306155323533) (lf 130306155323533)) (node (lf 1949904) (lf 891790796242944014) (lf 1949904) (lf 1949904))) (node (node (lf 783713206245908618) (lf 963875879145463872) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971407) (lf 7527055302971760164908) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406084) (lf 16509747227) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 135253084520516) (lf 3285391) (lf 3285391))) (node (node (lf 47830836387863) (lf 7527136352371890192400) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 116561118134336) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1130538758749208632) (lf 2056395) (lf 2056395)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 94568469331996) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 891797947766325260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 74773770403848) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 918821190502998046) (lf 1155085) (lf 1155085)) (node (lf 101166412513444) (lf 7822284265248361283614) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449862215) (lf 10403102742) (lf 7449862215) (lf 7449862215)) (node (lf 13724904574675183108148) (lf 135249863294996) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389090457605750792) (lf 5829855753602429288464) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941055115281) (lf 7896071249239915102252) (lf 26941055115281) (lf 26941055115281)) (node (lf 103366625961301253300994070) (lf 1130504672680280102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293453) (lf 8781397866791225835556) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 86871619387416) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 7896161332227578953792) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 936857584546742342) (lf 1040479) (lf 1040479)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 774698305241579536) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 9371756723147742019612) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335815) (lf 1130484879860072462) (lf 14564335815) (lf 14564335815)) (node (lf 15906726059) (lf 135249326424076) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 878297596391964716) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055082509) (lf 8264916056523206393896) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843409) (lf 137998776467478) (lf 1843409) (lf 1843409)) (node (lf 140204310421719) (lf 972859988790083606) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 6346391609265000529936) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 112161863598126) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 1130537658029604902) (lf 48934106603545) (lf 48934106603545)) (node (lf 3359007) (lf 972868784883105830) (lf 3359007) (lf 3359007))) (node (node (lf 119307280507017) (lf 7822194189957278826520) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 698134917183275016) (lf 4094074909) (lf 4094074909)) (node (lf 123709958062288) (lf 1071971070926241872) (lf 123709958062288) (lf 123709958062288)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1130517864806744072) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1130537662727225452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061023700435124228) (lf 954846689523949592) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035920284480454790) (lf 7084306415907579953182) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 137998239596558) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 114358739402766) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603766799) (lf 13087801408) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 8265006128515753967656) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 13959913552) (lf 64327403610133) (lf 64327403610133)) (node (lf 1148555360443678942) (lf 13959299120) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516071190661) (lf 7084333429808762830864) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 882806692436803640) (lf 1827037) (lf 1827037)) (lf 3457327))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399830) (lf 7084261378811794538524) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 698140415009931276) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 9127198728) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001391241) (lf 1008895937198424092) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 9371729702649489375262) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 1130511268542185492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 7969930266636251168782) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 1144019869408149568) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780147877691534) (lf 7084360466799689891884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 90170355744804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 135253889826896) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301511) (lf 8265060158517142978576) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845361676440) (lf 117661435084876) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305037) (lf 1130517868833275972) (lf 15101305037) (lf 15101305037)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 9371720694350722990108) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 972862741059141644) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 7674674271766769500168) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740152582149) (lf 1144001175226966046) (lf 24740152582149) (lf 24740152582149)) (node (lf 101166412497032) (lf 8265060166213724373022) (lf 101166412497032) (lf 101166412497032)) (node (lf 12322920488879407054862) (lf 1130494776001740822) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443547861) (lf 10066722838) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059465) (lf 83572547584016) (lf 114908697059465) (lf 114908697059465)) (node (lf 11215841098488869093392) (lf 8265060173910305767468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 1130512369261789222) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522833) (lf 972867685371478052) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 9371657641756916432920) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 9371909865326282195008) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 108862053875782) (lf 17114603743) (lf 17114603743)) (lf 3440973))) (node (node (node (lf 4765048839) (lf 864770297789153296) (lf 4765048839) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 123155772080156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027366537) (lf 16845488142) (lf 14027366537) (lf 14027366537)) (node (lf 1941613) (lf 891789696731316236) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 918841537910636588) (lf 112709673787525) (lf 112709673787525)) (node (lf 90671650296583557193433100) (lf 7527055300772736909352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839167571) (lf 1130537656955863062) (lf 5839167571) (lf 5839167571)) (node (lf 16577896633) (lf 108862657576996) (lf 16577896633) (lf 16577896633))) (node (node (lf 15944596496403) (lf 9371657637358869921808) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 7527136368864564609070) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549287205854937112) (lf 107762541953072) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3490079) (lf 972868785957175334) (lf 3490079) (lf 3490079))) (node (node (lf 119309428007061) (lf 95667712540696) (lf 119309428007061) (lf 119309428007061)) (node (lf 499741) (lf 698139315229851656) (lf 499741) (lf 499741)) (node (lf 843843) (lf 118757658525784) (lf 843843) (lf 843843)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1279055281468424204) (lf 8265006119719660945432) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114325151) (lf 1062934733338279944) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 76974940848136) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 1143997876691820568) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 6641602572536254922782) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124497688531386436) (lf 1130534357884059662) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 135249460641806) (lf 17114718383) (lf 17114718383))) (node (node (lf 87420906365067) (lf 14362001475) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 7896161319033439420456) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308436063486623764) (lf 16846094424) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9408965512754617893054) (lf 15972810800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117110136348821) (lf 7084360451406527102992) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953542169) (lf 9371810779537410097204) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 936849887965347896) (lf 1810587) (lf 1810587)) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 6641584557038233780252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 747682759690207244) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 9127657480) (lf 7986815079) (lf 7986815079))) (node (node (lf 6198790635083801870468) (lf 774706001822973982) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 9371756724247253647390) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854107422429315212) (lf 1130517865612050452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 675621311187435540) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 1144026463994478659) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 8264952087519248678956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 972867689868099620) (lf 48934106587159) (lf 48934106587159)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532423) (lf 85772107743256) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 139652204838996) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 1062957274601717828) (lf 14832738461) (lf 14832738461)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3244417) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 8264925057125391384604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839052807) (lf 1062934733606715404) (lf 5839052807) (lf 5839052807)) (node (lf 1621353597059760168) (lf 81373255860236) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 42334217707533) (lf 878297596123529256) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234443) (lf 8265105202209998159902) (lf 11611234443) (lf 11611234443)) (node (lf 5436448785) (lf 882790749182656534) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 118757322850326) (lf 2023543) (lf 2023543))) (node (node (lf 114358941237388) (lf 6346382602065745772560) (lf 114358941237388) (lf 114358941237388)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1130522264866586662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408153) (lf 8781478931584518651940) (lf 3408153) (lf 3408153))) (node (node (lf 10330428896601853558792) (lf 7822176175558769311768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056347) (lf 9371909871923351961676) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 1071965573368102982) (lf 17114587295) (lf 17114587295)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 954870333050617872) (lf 13355786375) (lf 13355786375)) (node (lf 25841275035655) (lf 7896071240443822080028) (lf 25841275035655) (lf 25841275035655)) (node (lf 114362498449544) (lf 85221681004558) (lf 114362498449544) (lf 114362498449544)) (node (lf 7315497005) (lf 81373390077966) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 11678277678) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 7084360464600666636328) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 16845684774) (lf 14295916691) (lf 14295916691)) (node (lf 16510779576) (lf 129753378816036) (lf 16510779576) (lf 16510779576))) (node (node (lf 46732801155093) (lf 7084306408210998558736) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 7822338317239982850094) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764505) (lf 114359611818032) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227941) (lf 107759119401008) (lf 3227941) (lf 3227941))) (node (node (lf 7969822186296669536392) (lf 7895990173451506008088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 16845438984) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130534362850115672) (lf 1925349) (lf 1925349)) (lf 3227993)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 990878240020267148) (lf 9371864807339775852568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 1098963530357309448) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 7969633025762309292040) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778631) (lf 774708756574732316) (lf 10268778631) (lf 10268778631)) (node (lf 26940786663433) (lf 7895981169550786134046) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 10403086356) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843152) (lf 7674593210272011567118) (lf 15973843152) (lf 15973843152))) (node (node (lf 96217938911367) (lf 17046683715) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122137102) (lf 9371909852132142661672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307415701) (lf 16846258284) (lf 119311307415701) (lf 119311307415701)) (node (lf 211114689036352) (lf 118759604551736) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 7822230218758660702340) (lf 116557896908816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703145) (lf 8265105214304626065460) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 1130533261190987832) (lf 1826971) (lf 1826971)) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3277175) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 8264898035527627112476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565911115702338) (lf 828747552983023628) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927719) (lf 747672308155727880) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 13087522846) (lf 13624254603) (lf 13624254603)) (node (lf 92919941079177) (lf 117658348077086) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747527) (lf 1130533258775068692) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398541) (lf 1008923970718318659) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622121) (lf 117659287601196) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426781003847) (lf 1098968479434702884) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293449) (lf 6789149506826970382372) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 9371648634557661675544) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548459) (lf 7822338327135587500096) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 1098986071620747332) (lf 8523620447) (lf 8523620447)) (lf 3342661))) (node (node (node (lf 1543577607) (lf 711647910458277904) (lf 1543577607) (lf 1543577607)) (node (lf 99517145063557) (lf 7527082315773431414812) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 1098963530625744908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 197919140249640) (lf 9395634188) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 81000834017446539126980612) (lf 918826693899681832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 94569274638376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712333) (lf 936833944711200790) (lf 1712333) (lf 1712333)) (node (lf 16577880279) (lf 135249997512726) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 7084252365015470014480) (lf 1543675923) (lf 1543675923)) (node (lf 16308936883) (lf 7896017207143898185774) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 1130533259983028262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440925) (lf 1071946878650482724) (lf 3440925) (lf 3440925))) (node (node (lf 84122774184073) (lf 6641602569237720039448) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 137997836312584) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1130538759688732742) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 1143993478645571600) (lf 11208417415) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 9371864809538799108124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 630859) (lf 1130511268139532302) (lf 630859) (lf 630859)) (node (lf 15906676941) (lf 675618012652552206) (lf 15906676941) (lf 15906676941))) (node (node (lf 6346382602072256233604) (lf 918841538044854318) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 9371756729744811786280) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 12349300792) (lf 1744981) (lf 1744981)) (node (lf 16376332472) (lf 101166210285606) (lf 16376332472) (lf 16376332472))) (node (node (lf 86321931657363) (lf 9371702673355143708688) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 9371900848231422787630) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368537) (lf 10402725936) (lf 14564368537) (lf 14564368537)) (node (lf 3211559) (lf 134148204068912) (lf 3211559) (lf 3211559))) (node (node (lf 237595) (lf 7527082313574408159256) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 85221278351368) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 138004547862632) (lf 1925351) (lf 1925351)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p29719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc2224fff83c23ffa850c74d0ed140ae81587b8a13f00dc2af46438486190c140509d848619141405031848607248188092a1370c4c13f5099861e04aa84bc42d0c8214e422c5095903a1962849c4172123175c11d4783904e1e0a847cfc70f8542364038780a1171f1c843d0870ca9422632386eb0c0e1a6a843c8071049421680a881ca1070c5413f455f8856188428584448abb15742cc855ea103143422248278f56209c32b45438c82150c22c507fa0ca018c41280910e7f201c39f507d808a052c829500d848240322e6c2430b9941ee12182a50502408c32e50798e261a6a83bc015002206e22e6c63b00d60a021c8c6e303790e361c883bd071916b62d685cd0bc13f160418fc4a0eb06342da852a9e3f0f8c1f68b2e9d7f1c7438d8b208383070475f81d11e3d07060e781d51d8506f60e0801d037941ce83990751dea0abc790507585660aec77650739c6e38c41588e2aa0e30914027826aa0df0e641ca8a04a0db05840cc506b89ce160c2f35069804603a47cb5067909e1e2641a8788a0cb18e432d506385a60c72830c62f04e5417e05e80fe847b0f041dd85d104790a462098290a0bb05840dd505b8f9a212c3ec50598f56209a129c24100760bb4129505782c2067a3a8c65b04820bb401d8750a0ab02f40905053817a040a828c161017a00b27d0c2091f4216aa825c1872095413e123864f052141362068fd88bd30ea421345e78bd2163c2f3504b8b6a3e0a824c305061a0b5c0804223840e088a823c3a9083d411605e8100a08708341038100a08313d435e503f8f8620de4238836a07b02f4091503b84920b5c0165039881a107a81bc01f0c1d40d6216806f08b140ce123864b0c1d40c6140902f8f661ce2816c08f0eeb1dd4815c8470e7540a64108799907a1e62813c659204b09fc811c7b3103940864228794a03f00740118122a03b0b54197501b909a1f9e42187e6a033183c38186b70b55405e1208fbf04ad110e2158442a02b21143e05013a026405478282951de9405615682a11dd1404e7758f1305363bf2808c24104a51ace38186b2a01f10ac30b84428d671acc2d5500d86d6186401f8254a017185c32d47a1873a1df442287a0a0130b540608120a00f401c09f81311d1d401e72981391cc540160b0819aa00711fc24c41098bae105c38a4105820a004c0844ffd89b605127ebc5b3089212c27ddc201080e04541184fb789be1aa2392c4110e021b74389423b841208ea0d1c4110e2906760ce8015034510a612280490c5a0e041618270884f10a41dd84268e47003c39287229e2f19a42434441810211024e8c7010dba1c4c2cc86bc8eb32034291c8430eb1117e00580011f75110621a85550c9a117a044c4150e2d001e031813b000e3c32043c61904a500264e8868d13b9001e09d805f1d9e001c09d806100ba016c7448efd1e2e0cb47e74007827604f4787843502760224043806100c6016c77e82470ca2119c22f8f131e2214cc23086351e1600247db8441000e3bac24a850b1d7a3c5478c80530c520e141388ffd1fad146e28d85230b55400631a865c8883002c00084408ff31b4c37d4727908a20722b7c7270ff215ba7ffc161037d1c5e38087168f4720cc3d14ffd8ca210d409d808900ba016c744832d08be3c5c78984670aaa002477582bd0df93fee219824500ae00b27fcc4ff0add3fde7fa865a90730b54181472b8e5620e264acc97192a16aa7facff3103d05f640387bc800f1434003800102f93fce42387749fe305843bdc053070a067a004c6350c2e00240008fb70cb6035c3a8c82704a61cbe397877a818b083406244418c2e196c7d9844482fb15bc22087f5108e03543a8817c9f7715bc7dd84449fdf20cc3fc4fed9f6231da7eec25b00591d9e7ee87669fd713347f4c7330ed93f9e38082910c96193c38b4fe58c9e0a3a7f1c24705213f860b081b89fbf0fec1104fdd90aa20227edc195030e00b27ecc2d506693f5e7868fcf1df908862da82209fab16cc2944fd3886a117a7e8c4350ca2117a7e1c2071f853f3e123865105213f361fa84249f971eec3a2c83d0e893ede31a8fb69f93161c7c04fc1840e3f023ebc8550fad20b641e882c90af20f442b4fc7908e1ee27e2c651051d1fc600580010c3a19e4221882d107a1eea3f6c8550fd91f6e3a6880a8e671ccc3ed478590961e12398c7310fe13f0e2db8fc187ea088a7dfc7bd100e1de27dec3f31f4d11060058001088215bc7ddc7b9108e1fd27c4c5b71f113ee63cf88430ebd1c4638087109f6f002c000861708863ed632d8fb38f72211c40f4fb1841208340914faf8f3e210c4264fad85aa0cc27d5c76310a13e2e1d08f8a9f53092412583d89f4f0b541844fa58e661d2c0a2475d8f5e1d36425875c8e6b1cd43a64fa384b20fdc1814fa182d208ea7cfc4ef0a9103ee07d826506153e761bb8f9b85aa0fdc1ec421583fe08527ccc3f903163e0a7cbc223043e0fe40cf47b3908a1df2094c10f1d11049e093801b02511cde39b87b28f271cdc3c9478f906a1e3a3c6c8550f193e560b0802c9f27082411e4f9189e614aa424c84b10913e3e3d68f8d90aa1d9a3b7c8130edd0e7e1cf8f8b87e2107a7c4c20701fa0fec11147638e6a1d8a7c3c1ff01a6085c7c2c1450eba212c3a44221840e06341104f83840e08827c0c0b503f5) (q (ReplayFast.packedGroup 6 0x3fcc221901109120b8483e51218c32196a874c043088a095427f90e8a00718ec80144b98c760a9c13f44b38966164c25c511fa20e445601181bea20f191403787b3215209fa87ac6830d45431e196905d8c963f8a812c16121ea4172422c32d10893f468108f969f97207c7e384d7201d3d8630b8f609ebf01b48634f5b856e2762032c0651d093d4e390880a9e9b0b743074065a20e0192777c52508a50196777806500ea3f427a3c40f08490196742910700c93d0630e80b9007a0bac06f8fcb0885019677880651e8201dc7a348198a4e067a032c0651eb611ac812406590323bc4812807708ca3d342b18ef500ca44527a6c4c31ebe3f4c15086491ea520664238ef11e9a01dc2328818a04b40947a64f5b9e9e3d7432fc2a10cbd3d367a6865f1eb54476247900ea237184c8455119877e088a88bc6130ca93d863de8f969eb30e0c2934f57903e19527a5c6491fa5206603384c31ebe3f4c32686491ec23d6440c8f5680cb019432f8f4b0c2e0a02801d0031f89445632f8f4f222a3d2a32fc65f1f89445631d900b108220743d98fc51dc63ffc76451139f8e444640f865ca21f105c886c5d71f253d1e2618fd30c923d1a885c8250cb9197e3d9865e9ebf130c7e986491ebd442630a865a9f2f00f47cb510789823bc2882c6210889440e30b87c0a2030c4c13f50ff87ea3e0a87dc40f046d3d56842865c9e7f0d740b54847908e3d5479f82a11e9143762d990d98a5242762d084b09033185c40c465f903a197632f85eb0cb942362e88238a10f175c11f50318906031269acd331a6a16aa812cf5b1e820a847a650219f66402a801d02320153f9e80586170082207c7e384449f8b019c189863b04fd3e5e248900e9f0f1bfc35886fc9e8b185432f485981c200b242ac5d11f25212e2d8821e908f211c7a8829d1e89211e15282b71e792116325828c9087185c832483f80fe43ea41ec2a3206120d61038f9690670fac7c347c18c761f02414c613210d206e31d9024903318ec86e4813841243623d0c0610f4120461238fe6900f01747e2480580de42322a1c42d0a85021e12080868f6b13548014231840208c2128c24104a1095e120825684ab090412a421783fe085a108c1ff0421084e0ff8212887f10ac21f44478856111a119c201046508be100822e845b0804116427b848609ea22cc42d08b109fe121827e84fb090c13e47718f6a1dc23b2c7b50ec91d3e3da874e8f4f204c3d347d3902620423d5c8130fa51cb63d5872c8f3b1eac3ce47418f561d02394c8070e511f1e40387c68e8f201c3a34663906a198a3e8c8350fa11d2e41a874a8f3f210c3cf472190961c821dcc84b07711f3642587cc8fc321543f0480390662162400c833107d1f7e41e87de89e3211c2784743908e1d0a007c845001d198e41486628be7206c2f947ff903217ca2c6c8050b191ff63ff858c8ff720042c647e18ff616323d3c8030b191c863fe858c89e31f8427843b98f4e0ee2007c721001d1ca6394800e8e5b1cb400745ad840e40822b8c5710b594186037909c8523091c1485041848a4182806c7032081094e30f82529e2f10dc78b4fbb8b923eea38ac2b12019068e38081a282d7082c0b546bd8e061af216fc24905bd1c3e380870e8e271c04389466d8e021c52146c24705190a2e123828a890f10dc243421d840e087210fc207043d0896103822484e709141394271848a09c2136c24504d909be122826e8513091c14444538866114a27ec7050cd90d8e1258362887310e427e426b848a09aa11cc209047108fe104823e846f082411b50fd80fe3f92084c70102113f3e0418fcea1f7091c0de811b051143e62bc8474a1ef06ac01650f5822e00b2879c6b10dd50a0631d82430f060a02186c6170f7a43ba183c307077e0c32878c0771fa51ea62c683b90f52200a877c0412101409e0cc802301fd1f0615090268e4f18e43e0872720c91ea640987a8a1db0b04875c075051f091c325828ea1d30d940cf50e79016177a872c07505823f92843c2b70cb11f0621687c108b214cc0df50258542090c80083152049409e1218315204d1ef684387bca1c706fc870c0230249437e30a86548113174c04448418082402c7d990808ea721043a950dd854a1e0c32150db816e004c09250d9848e0a4411b47238e461f0a86bc2470c9e0a2a834c5b720d13f961238fe4a1ab202c3f2c84b0fc94206215861721011d763ae841ca18f10b4863507b8c7641ea869c0811fa143460418fd0888b10ac22250cf84860a02866c12f011d432e03f904ea19300cc0e88090a18f14ec22c50838486420a7e2c63b1f89431605f85aaa187185c860c6350cb142fe09d808ea17b185483250bb9f664192413c8270e81416682c87409057211c41550b98c42144436347a185461e8432150b185d6187424a90b0a16f1df41a750b58b9e17923d2c8550f4a0ee284dc41108493f16121829f213514c61238fc48a5b14b42c88530a16701bc85950218b6a087a3bed0210ef942ce84b84a90c8542c63308678a15f0e0c0ce50ad817a04b409250ab8c06181401650a9861e0492846c42d0a864274254d08d0f8d127e254849f0b551ee642387b90abd429e36e860ea14b018c84b48418f56210240bc847102e17ca41dc247051d1cae39587bc812b211441d40938126000404a50a38856) (ReplayFast.packedGroup 6 0x467c0be87c7088a110c7cb8459091a13bc2e187210fb2133c0858313065e228c06d88e6a33f19148cf5279829e0482939c5a90416165c1068247005a10cc21a85fb096e49cc62b8db71ba600f493c8d3b04de0a4c15f8c171bfa04ec93ec0630c7249ee30b9164a4f310cc6db803d040e0b9c47788a101aa49de6fe8869086a374c156808711a61de4059873f182e49d6031808ea4e7165c2d48433096e10d493782e90c3e23bc93a8c43188e010c9398c52a4eb10cc01d84951b660ba421a84331b52187c939c63924e30ab4899526f8bf610d4219820724de0bac47788a1092a124c06a8dad09d221a2937c20b040e310c6238c350c3a09bc14982bd057e30fc5f38c53006e018c31c8659103e20947e3873f088a024427f81c3039e066c615525f98b61a8c92f926d98b6315c30983c107a60c2461d820b0792083461b8331062a23941748c35048a00b421a8c4724d701bc3e048e58416083447388e50059497e105820d048e497c016526985d230d2933c24704160834933829305722f9c024802d0bf609ba933c20d04163fec6218635048e498c01684350bf6311c13784c9057e19646138be7104a00dc031873f011e49960968fb0a4c708341058ffb188600bc024805317ce30ac7f386590a22209462f873f0c5a49840e78c3f057a4962930c20d0412024c8d9812d0246309a92fc435188e1324613925d89d23ec292dc1a70459057e29c815f212d49661c0826ca4af0a0c1428fd2a4ab036c10b52538592091401682630c1d494633d867f0c1d472e26a80db042e472c902524f8c4e1894293524d8492091c197524b8b6a030c05e85ab0786088a0dbc1b5036e00b2924c3852469491e16d8334a48b0d1c0458148a48716ec2df8bcea48317540d88238902b13343a7c7330fe50ec62ea81b104750be63a7881485e70be41d882f2a47f0fac0698216a47b16fc2e08acca4771b14384901b247313bc2b38516a38b4714906522d87be0cec9165237815e056a91ac62d04e548ce37186fca463105419bc6e30ba61c4a199c337078e0cca2d6c18d0b59485e1fc9216a45f0ce4916c2d305e948ae27787e0a4531a5c3365227831a14a2912c1b303f119b620a866ca44716c47cc522181e6087a1bac6c506e9487e1d59196a43b0e84211521b80f60a2290cc5cf0bc5485e0c5821ca42b18a413751cd87d64734362876510a64832909c6b708713f8603f8fe0863b1dbc18e52118746108a7d7c62904d91dbe3b7879086e73ebc1b9520f81e63f0a906c6770e11482e31686faa41302bc903c3ad059d481623f849a8b13162428b52038d0219f430751f187f603c410e817f0312025c057903b23e1038e07680e2a3c716148f140e381c600b2900c4eb02b51e9e3d38850a3ff03d40ad51fd88fe125a8fdc1910a5547e6325828aa3ef1a5c20a833100f60cd28fac4f702d547ce14c8f688fd71d943f551f181e208741848303031247b2119c5c9046547be18191ed8c5209c28f5c18b071547a61f991d0a3cf13cc2ac51e581e208728f1c4eb0bcd478623f84cea3bf05b41c551dd8756109a8edc68301ea0c22119c11504653fa67f484cea37f104c8df51d982e608528ebc1971f0547561d18426a3a71f9c28951d1881a10928e7c36905ed47361f280db02f608428dfc11b10a91e4e3c987dc83af46fc0eb51cb8fa21d828e4c62d04d9471e24385aaa38b213c3e8849aa38710ec24b51c181e2088a8dfc74d0ead46f6029826aa37709b413585f500220a328dcc5b104453ff606b810f067a08c47fe914b8e961db24a5c6232295251e4a58115128d46de024826ea36b0aa48a551b380ba04d40465149839e45243ba8092a24f05840f1804d224d46c63d990609f2b01e47ca51af8282024a8d6c64504fd03f613980fd033946ae03d90c6a35300d409d902d22f5001e04880070125469e31d9120a34b023c39f882520c9468e01990c920564202882c5112209468601b907ea33f209432c519d8e661fea422c07b1089466e31d865aa33318ec805519787ea107a8cac63b00ba464e39c91918f66433a8c7c033227146362a68fd2a1d3188c874518b8baa3e4a8c4c04f02a9461e0ac8104a30b1ad41b1518380fe20ea8c0c0530c5a0e14138517f8fde15122a9c5531fa545f60189174a2f718648a551798c5e015c2294f17817e3c5a8bbd10b012545d6885808ea2e718e401a866b8c32459216fc66b05bd45c601b8090a2171cfc885516f8c3218d47fb914aa2db18648604827904e4336018805d219945ae0b0837f033d45a615e8530a2cf00c431a813d22cb209c04751638e7e2094800516183aa024a8afc617088a110c277915d89361f443fd515b85ce0d3a841c63f210545661bf8270a2af188c2214481890213f28aac50d2269454e0479151a05e09fa8a7c65105193ed67da8442a29b01c40a580bd220d452e01d82e720214526020836b04a9451e03590cea28b1f9c3fe51438c5a09c28a0cff50cb944fe1a790290cb944f62c7855aa27706b40b551398a1a111289bc63b224544d631190111f7e1112899cff7010d44c63178270a25f0f1c18447238c5e09ba2b7cf5f0a76057e2b787c48073057c05c80390e4544b603981e5016d1c8e21687231ebd44ae024826aa25318647fb51278a42067a892c18b07f216dc7c151238086186432c881f1f8e))) (q (q (ReplayFast.packedGroup 6 0x82c7fd8209038622840dc8661185e335c17584950fe122860318cc11bae073c8b48da08f3700bc5ff8c351a7a04ec1a787970f3620ac39f90b11a6201546508007105b082c10481c3038a0a360dc8cca84af0a3412b8cf286334164047425784ae0c64155877d855a304a18cc319051a34845ff82530eee1e641cf820d041204ac636431984ae03641468d2117fe0c645f3467980c2420a18ccc350c3e00bc15590111fe6207c8608c5284af30cc2cb85a901b2012c25b83c107a60c241468d210cc22ffc106820904ae0c6430f82530eee20b43cc90b10cf24a2c1cf927918f90e7e18b8131069d0c66025820d041234c424a8b2715c60c5c052812118e1095e025829304ae34c424a8b27062a2284696425780960ab412b84951b65095e14a861f0526011c330802f040e2c9c5258679068220c44c4872f0146228412b89e502e6328a146cd210b2e16a4106820b1ff612dc06c805300920f041e98309073e1df46218be71856187418c8c37051a18cc62982b924c50c6614f83188efb083410482eb0efa125459388a1025623ba450cb270b3e0f24146864f0e2e1a345a8477d85d6301c09d877d1a920a343288da91b66018c30982b922ce25c42748dac8efb0c5414f8adc873f014c024820d04163fec0178293073e0bac4508c07195a04ec4518d49062a18fc030834f0efa09fa451c293041a082c7fd82bd1b1e36cc0e786351052416400348a1892a187431ed0b1105e05f4221439f8526014c024820d04163fec6218be71856187418c8c3718a618d49314319841a082418a863f00c209fc3bf8fc7231e313c0958c270992130c6238467189503661e083d3061216a41058597041a0e7c06c8245049a3fec3ee88a9005a12dc18c863d05d649bc9368c528c7b10d42cb85a9096e0f4c10383c918ae382c6db8dd30c7a0cc46ae831511fe036c451463d8c7a00f414982bf182e37f409d806324f50c6668e83c107a60c242cb85a9041a082c06c8ffb096e091401688a9049a0e7c1e4926f066249a206cc39f07820f4c184820b0792083418c8d8317fe23b44728331048e00b406c88a124be314a450c433092a341206ccbff040e228462b8d3b01aa036493b48e597fe082c106820911ca454c9348e0b1a760c5418b803b1aba32441238121005a04b493b526991ca0834104812b041608344778247005a10cc944515391ca08341048c5b062e04ac6134bff97fe49a462b4d8386320e7c1e083d3061216a410583c90b2e083425b8433005a091c19888b511de23945ff915318ad2ffe17382eb1a7523be477831706263582477c5a90b3e165c2d28c73062a325245ac20d041204aa18cc39f07820f4c18485a904160f242cb820d0412360c61d8d871a5e23bc17684b7086600b412383311a86239418c812b18ed0e7e1e083d3061216a41058597041a08241cf8d83187622a469782ed11de12dc219802d048e22d46a18bff05264a041298d730ee6191403787b304fe0c3c095811518ed2ffe1238d4311a20a6c6bf48ef9a5e0bb4105820d11da124c24a8d771ade10cc01682471a8611bc5ff82c905322342454cc3b1b060f041e983090b52082c1038597041a09147fd87dd005a12dc6b78293086a125430e803d1ae623bc45480d310e6110c05987bf17fe1d0493a5153986e309c61a831305d223923eec20b041a1f72246cc370542314a1cfc48d07820f4c1849273041608341cf82e905d630d41228ffb005a10d42fd8c4704de0a4c8a98c4b0982309c7d89253816611da8a9c2eb086a311c106820b05d230d47fd8c430b2e16a425b8c3707a60f248a9832f184e0c4c33b88fea2a701bc322927f17ce00dc475c20d041204ac7d8830f025a454a45cd02f011d0e7e24683c107a60c2493985a90416165c1069253096e4a14476928b073e49fc14992870fbb09bc12285fb00590e7e1e083d3061249cc24692530b2e16a425b928511da4a2c269810b0d0e082c1e4820d0412227c9468245005a17ec45c88d304e6172423f839f099e23ac3ee84030ee208c2946c20b041a4a3401682c911a54a3616488d091db082c10688ed11de00b2945d28b0926123c621528b989612546d6489fa4fe227a942c3d304160f241068209065e2394944802d116a4a144765289841223bc45c9285822a31f424a8c26913f082c103820d113e00b447788a111a602cc9448868913f081c44f88ed25162342929c3c107a60c2493985a90416081c2cb820d08663fec016889f250a12d4476928311a2494c945c0b310ca4a2626b80d51895494e468860b0c0a1834105820d24a54a1e943829505562fea943cd2d053e2fe2942c46f05922344941d283055a0a8469652839a720a546ac527f829e3ec2246c3c107a60c24939820b041a315c6ae848d005a091469d82e7052a234493f8db7048a315c1e083d3061216a42cb928311da12d423782c8a507081c44f860b0c0a1834105820d01aa21940599252a5031194164527f87820f4c1848d5d048a34ec14a8c5705ce2344103889f0b52165c21d84b711da0354432919f81660b22246c3c107a60c249398d5d18ae1a1c1068209086610d46db8dd3007a1914037848d1a760b9c31182952022467c3b9448d8bf609bc2468dfca33f1ecc880827f21323242246c2931aba10d46e9806f0c8a10cc6db803d07a607f410383c90c2e) (ReplayFast.packedGroup 6 0x30dc3589032905f082c1068c47105e18e40318ffb188600dc93d47f1828204ec625431997ea33ec3f88319027630ca18cc0a30d3a33ec15c85a90b3e165c2d28319105e20c469a916f1bad20c601882b900c620ac04791631a7920be61a8c471057018c8b9431981461a7467d82b9041608347fd882b1886316c62380372186018c18c482b841a082c7fd82b9105e36ec6eb8639105520be106820b1ff60ae431a8d05105700c480588250e7e209e04780631a151fc602c84671a29152e2a58fd2851b0ab48bd405999f6082c1068059051a2f9c6038ffb17f20ab48bd8ff3103e08341058ffb17f20ab432e428d99f60ae41468c430cba04ec01882b9103e20947f9873f22f6001c0478d3103aa018c0308d8f1b5245a46a4428d99f60ae41058207041a3fec1468c350c3200d432e881f104a3fcc39f825524c20d940e181cb03a230bc615805520d90a363f8820d04163fec15c910b0062082c10480070386072c14647f1857245048bd405980b233ea1c1c06308b1016641582b9221620ac15c87f122260ae401b8617087643bc222855f09fe33fc1c1813b000e023c0e1805900c2081c6b290af194501661c1813b011e018c00381cb0386082c1068247105e0af44188cb100b2209a418c207041220c21c1c2071856317c1c1819d03860784048805f185d20be10382090276001c04781c30396018c41788319fc206741c18cec905f14c4658482b8fe2185c5f38c03007a20ac14982ad05422fe45fd882f21de157c5f79181183d20be7f28c230c6e1ef2415c82b0c6618d431b863b1836308c5fd8fe51fc646ac15e830f17d62fe409882e7227d20ae01e86170416081c32d8841103e2fbc7e38ff3088a157c4a584ff183e2fe41c1805303411fc630b820b040e0adc415865b1082207c4128fc71fe61cfc3f88be717de00f44a584450abe2fe427f8c1f00a60e140d0482b856e444431d8639056e082c1068fc71fe643bc32e88250e7e1fc45f38c0b17f62fbc4a5824717f2014c413c43500591fc601b81d5000e49823cec29b1a5d1e6e219843508f11e5e10582070b2e16940cd8f5903311df610582090a9a06ea3a8c6170c3235bc02b8d2e8e8f18dc32d474585460754048473d8416083485540d981b235ca283c5ff0d09111e6b984bf1aed03666bb84c118ed033639e82528147028c67d40bb8876111c80b8442817304fc24889888147028c68e408d80be071404640a381b20f041e983090b52165c2d280b9019a0bac05180bb0096011c25b8529014e1d1445085071b5a4a2c09f89888a0f11a46d985071b511d161758495169a26243a28131027e319493f8cb48e8b143468a45078c3e0ab431c8750817702e45fa40a387820f4c18480d9017602e45fa80cd009634142cb85a9009612dc02382eb092a028c2398cb5027e029c4c440a388e6028c249c0a5131204fc68740a3809601240238493040e292c5719283108a028c4f2817302ea2cc43698b4c8147028c80389888927081c52583c10b2e0f3c2d2838f0a5e2cc40bd8b4c819b00bc5f3804b0092011c6218bff186a30ac62982ad010e1de40be911d2102312c2398c4e817330cc05d80d9005e0f041e98309027603342498063017205bc64688b5065a356414f864511d505be03186130572469205cc063085a04ec175802f0172141c3a38db300ae015469c8cbb04820aac12987730eee1de400787450e7e03740b7808c8e8f04ec06f45078c260ae431c8826892700bc249813b05d6373c15c85070efe1e5c1a7830f116a32047e2905d1a99141e30985a90416167c2cb85a5041a3f1c7f982531a6a3fec6d484b5892a110a249c13b0b52165c23084b7092649741758c7d092a13a44c444938276037c6d982b922164332066c13b05d6021406c802f07820f4c18485a90b2e12d428384932516378c02b82b91de209048bd87730eee1de43cc873f069e0c3c45a8155190a017406691b28a0f16a42cb84b502760bac04283c107a60c24283473d8ef21cfc003450782b62622066c02f040e26244ab886709264a2c0668055001e05bc65a4447840e292c2cb85a502f605cc5a689e50afe14a21a8c4432056023a12bc20d04120cb409540df892a3d0205dc73d01760ae468c40bb8e7a03643cd80bb08761df445040bb8f362f9c17583c107a60c2406c83c904ae0cd4690802f0b5207f41038597041a082425b8c070c3a42c424a882f1062292c54e874702fa1e74223812302160c3c09680df06a202ec20183e10b9208c43b4874d0e42141c10a479b81b2029c106820907a60f2412b812306691cf61e983c904ae0cd418780d907820c2410682090e7a1fc4017879b10562f9c025804918862ffc61a861d069e4044454cff30f2d20ae175834f0f2e20ac7f990b104a62286450805700962fe2450cc07009234c23cdc5a90b2e316c60d82eb009612dc6dd849515c602944c4473d84ae0c3c06c802f0e7a2ffc3cd861f20221ddc3cc834f07a60f2493283348e7b0f4c1e4825706620cd406c83c106120834104873d0fe304b4091473d80a60c3c01787f10e7a2282451d07719ad1cf6106820b1ff6023c39e8799069e0bac621861d24ce314a450c30f18b60bac89f8e008fe308341058ffb0fe2024c39d873d1f8e1e64031834f05d6310c6158c470c3a463c2218c4f08ce4a2a3f8c05f041a)) (q (ReplayFast.packedGroup 6 0x91c61b83c9249a309c18988d48173081c44d8245186a036c06988df09c22182051c0590146011c0178d19009633ec05c8c331a0a327c146877902fa42042398d148173012467940a39a3233ec106820b005a028c150873d107633d2051c04b014613a443140a38096016410488b3040e227426f88e124fe03540888c26809702e46f1848d0146192c41d8059091a091c02580b91b5a185c62585a90b2e12c467d83d304160f04106829305820afc6cb830317f63bc48da8ff3103e0f3c01684351086371a1e7cef11b2e0f0410383cf008e029465a838709260dac52280d5130502e602c848d048e012c67d820b041a30cc05c8293057e22a43048db31a7222862488873807a0b9c3118715a0223efc22146098b52167c2cb85a50c123e5c7e887bf0c721cbc1468d348c1336a46988639017744a414640b98c121234051868700b2091c0258275017236a4260895681730834105848d048e02e40168cfb01462114619813f0b52165c02c804b096212440ab88728173182467d80b9091a16a42cb8059048e012c25880a3108a30cc09f83d30782012418180bb1f2e1efc397828d18e21304699460999f602e424685a90b2e0164123804b096230cc09f83d304160f041068435005a012418180bb1f2e1efc397828d19e502ee02482071312255205cc48d0b52165c02c8247009612c4051884519f630cc1e9820b078208346d98491007a02e421a802d0092011c1818d3919760b9c31180ba81733234053c4c11b9d028e02c848d048e012c1058207014e0a4c16082bf014630d46298c5b188630fc02186192186207c7e38ff3088a095438a84ff06ca30ac02381a0814733ec02c848d048e012c0538293057e22844a580a317fe2fba051c5a919f601642468597048e012c25880a707820f4c15f8303052622844a580a3017218224a5c24704160834454c435015a00b2450cc4b1b5a379c6f18ef1129618d430b8ff6814f343c02c848d048e082c10680a7009200b421a8b26814f33ec02c848d180616a42cb8247009612c405183d307820c0c30480471816453c1878c07027e029c6d98d3113122284454828c980f301c6214c0b8b52165c25880b8931336cc1568d308173262447680a7814e02e2476c8ed1b511826105820d005a17ec304868498070b843ee8c0317f51f7602487dc9807300c2988bee980f30d46298c5b18560ab431a8fe70a1a11ac6274c0388aa26245ffc2e7097e34f25fdcc4b05ce3bc2593cd0f1a1612fc6904a4b82ee48ea496ccf3055233fa47fc8ff186512362468059125a1194685492d99f601646878b2707820f4c181848d0b52165c2588a4b125a30ca5f7c5a90b3e165c2d28c4705ce34d25a6cc8d062635624f2cd2d062631c24bccd2d25063f1469c404b84160834219804b005912362468d0f113f1304636448d891a0f041e98b270606343c02c8cfb0b52165c44f89e5096224b6941813f040e24b44aac0ad014e25544bc80db12e124b6941813f0416083449649e5a50604fc105820d009624b60168cf305ce2794059886491ff0b9c679489f986e30d462982950c8a01bc1068209234e20743d9909904fd12361e08b271a1e33ec2cf83c90b2e10cc44f8c43186e30d4246806f0c8a010c629900b103e20747e38ff30f66403c043827f0676135421285e51259227e47f83c107a62c9c18185a90b2e10cc25880191a1e016467d820d04124a0c091889f169a0b9c6984b4d892202cc47048ff87a62c9c2d48597086612c46878cfb07920cbc5a688ff25062fbc6ac8d4917f318e47e84bef8c8a0c4c63e8c8d17d70a847e848ff91fe12445f3c4c118f92d362608c26964f343c106820b1ff616a42cb84b100b233ec619820d04160914024802d1ff6341409f849110e602cc4708a9d99ea0a8468c4a4b886a342a4f2c20b041a2344469802c9313311c25f8c5a92af36ec63e88451a9123b625f8dba91cb023c81790829143456c698405980b23462417c2ab12951fc602992488eef14cc1c1454b81b6260218cc05d08ce322202cccfb17ea0ae402c80a3041a082418c87f1105e00c42a58777114218e4031882b1de212fc2608d3d18e223ac095832d1a59228615c85a90b3e165c2d28d35235245bc030805d1bae35348638c80906336a44158d308eef082c1068ffb08ed152e5fa80a319f6016418c882f041608342a587771a6e3fec23e4777857246a48b7806100ba37d46aa82571911152e0518cfb00b22fd418c882f0fe21ddc6798319014633ec5fa8059105e20c43f88777086a0ae4105820d048a3fec01680530a9636ec65690010062207c4128fc70e7e001c04681c30efa22822a5c43500620ae42a5881f104a3f1c39f88e51f2e001c04681c30efa337a2a5d0c3201618cc31b854b1c2520c63f882b9221620c2472c20b041a09147fd802d00a632d47cb8cac9143082c1068ccb19be3fec7cb8cd6906300c400390cd011e070c030805f0efa333412b8c688eef00c415c82e722f646a43bb877900ba017c3cc873f069e001c18781c30efa22d4634482f8fe20ae4627882f106230d401a88a10e7e209415c865c9143498404781c300be2282418c2b9105e10d4105820d048a18a47fd802d188600bc0298c2b1062498404681c311431df461748318e761cfc7e38825220a430c8058c5f18b618dc31d866518c6) (ReplayFast.packedGroup 6 0x12fc6bb84a7020a0b8404387730ef240540be88fe900b04b468e85a90b3e165c2d28135028220144968c951bce1e5c0088fb0925b18e401c8d1d040e24b45109043020a00bc028804f05c234c430c9132925b18e403180c7007207f401b90c3103e20747e3901511ff116426384c522bd201601c8d1d040e375c6e384a70f2e23fc082802f009e36a41708d3321863fd4043466b8fba00e41058209100a091c4ab892d1bae18d433590c3104a1cfc047809300b6017c0e181b919b519ae01c8d1d041608346d4843300a200b4431805b0cd524b601c8d1d040e0834031808f0e761cfc7f98825169a2fbc4218dbb125a12ac04382e1020d2fbe31c803900a2402c6dd4b4d8072347426484bf218620ac5938051009e20c2593ca21040e08344768101020e053454ec3011de1288625384ab1b59255e12380391a3a082c103820d005e00dc01a892d10c61324476807b005a10cc4188301020e129c25f8dac90c716a4103859f0b2e16941068d3510c636a2496c207041a36ec4318d3c91db081c1068c7d10c631c2472c02f11c920f60a68fb0900b1f741e983c9066220146b98d87099220f463b48e5806e00d46b78d2f10c712ac1808106907b0824223814d024d201640287dd1a42018401c8d1d040e083484187c1079e1e0430b82e10e7e023c0178107094e12ac4768dac900b1f7401c8d1d040e08346a68d61105634b4180804f020e129c25f8d508fbb00e402c80a300b624b44ab807b00f21f74402883d186e35346668d61006218e425f808f1aa21ce439f9015104a3d7c4a5846d1aa920f601c805912ae01ec3ee892d100a01e402d80a30c76218c0188c3b188e30bc54e8c5b24d620f430a8c3f0dde317a431c05900b600e431d80a32326023a402c05900b6028c6bf8c531ab2380401888e48fbb3474332805912ae01e403d892d00b6028c34e87dd100a218c18780390146016402d892d12ae01ec03c8a21164e314c61b8a9d0c7212e435887b318be20748844b2780b2016c05180390062023c39c87b300b2255c03d805b1a3212e467a480580b224b400f8021010a3474307862708ed1f7601c8647100a373c6238d4d0fba336a402c039153a00c48ba8d5919ca20147034a9d985e30dc4028c6290c7255c68e869d010a08244314a219b9e45f46234957925a255c6e78c810072311c866873f104a00e432e495792ae34745108031184e13242608c5b0d3a312a510c05900b6028c01c9174931312248074957991a255c68e497d8d3a34724a5cd591ac2430c6a4492d80b2028c496807d0106016c01c897d18a632346ac8b4d129525f603e80810106016c01c897d18e631a461387dd80621f74047497d810600e44be87390f663f1467a497da19a30ca496c05900fa020c04080391a8631dc6bf8c3b19a243343eec7390f661732304cd510626321201ccd1d052600e430487dd01b20164041829300721f7406c80590c1201ec49682b9191a373c4abc4c90982380434e8de2925b00e430482930fba036402c807b1ae631dc26484c11b0e217634e8d768fbb1f746bf82b31a5d1f7615c82ab1a7100e601c8bf48f3b0e9c0de40d9809e036239ec627086634dc12385a90416167c2cb85a5041a015446f802d1a6a01fc31c8ccb039614ec7af87c51fde3fe422984a308f51cae39590b88457077c05b40d98c520c041374039845633d403a8039052633ec02c80d9125908ae01c8cff053a33ea01cc293007208ac42e80ab0e7a20ea3cbc4a7208517860a580588ac3081c106805920861a0c07f40398072158403a8073199a33441508ce48ac300e410582090372331a06cc3010fb9029e2c185e0807300e4025c011008a016201cc79712ae1e5c01c8293016e012c0a5879d034a0a4c105859f0b4a08341238fe5005a10d42b0806501b20ab4053495780ea1e769418d7f0f3a350a3cbc2930c5209bc1808796807300e40a8879780b208ae03a885c807311bc0d282930b3e165c2d280b708e611a402d807100ea15643cb852912ae25f4314826f060200e46d98cbb1b9e08ac6f74039848618ec1508c77187635ec6b98039194d25f62d285970a52167c0d2855912fa2624510822b1a6e0a6c6f74a219b9e0a6c69949899a620a6c6d9497d99760a6c65049578b4a165c294859f034a15646aa8d4d1a92328c115c53b0a1a071c5104229845208ac3d4495583a241fa4a5d0cd205e09ea47fc051094a410a470c3d30782081c1068101020a013c18248df841608341238083005923463118043205a404245ac2bb0392024a459c57d08f522a614c863b0cd5226e2e5823090e701f445a48698c260a9c32c4865a4f636b2431c15b024d2186041914e814f32340538de290bb2a7467d46098c12350c15c8d588c130a7c1538d7e8927028c1e083c9092625f4212871d12ed124e2cf85970bc9123682c8828879f0c5485b908281730a7457540a380b233ec6198131027631b40388bf480b3028c02c804b19f630cc09880b881470164025846f014602cc0568cfb07a6082c1e0820d079e00b4122830311fe21921e7c04b00b211a423780a301660a4c67d83d30782081c42e8c331a0a34646858617091a0c0c1e780db10d1123614982bf19ea01bc14043cf99e621cc68240b9a4fe31b2051c04b00b233ec1e983c10146091412383032506234405c82e724fe)))) (q (q (q (ReplayFast.packedGroup 6 0x16c03e866b094e1a743cb8107025a0b84180808f11a234bc4f285968cd735dc3358d5083fb095c0dd8d1d03fa197e34e8d5100c2197c01c863b12fa23ac335cc85026a22e4403465f90ba34720fec2570c2e10ec0dd80ed086a1f7401c81fd1a8635dc030865f009a329c8d184671af5197e68e84a70072082c103820d0f2e00b4083812d048a0b844688d2e83fb0c6447781fd00ba165c2d4c135011d165e39c873f0f66209425c894a83fb31cc0fe844780c21f0218cc10b1f6207f4096814d0c6a3544030886484af06ec07684350fba020c46f804d0b2e04b467d813504ae3ec4632425784ae04b421a88df009e020c30b8039026a07f42238635103e20947f38ff30e7e143439780911f620c6212bc43511be013c026808304ae16a432f8d77026a321232fc12d0072347410384a708ce0414170865f00ba04d48d18d7a8cbf31c48aa8c888b53329c09a8c648b2f1f74076843511be013c0268617037600e468e873d0b2e32d4861869d1981165e01c80ed086a237c3ee804d009e185c39e80830376021468e82070b2e1cec7e38ff3104e16a412b897d1de2021c17091868b53020c1e983c90b520cd47e745a98216111a2cbc43511be013402786170e7a020c047809300ba074418c8257088f430c0fe431980ba0c6464241fd8b52167c2cb85a5192a20f46f341bb81da1f7401c81fd03760044028804d009e111c32f866b04ae023430b865d0e7b0044104881f104a3f1c7f9873f088a023c049805f03861cbc83b8c9a8e5f1cf4416408d841234c465686191b7618d432c88250e7e024c04681c3114519ae00880510cbe013c0268435007234743978d31195a31f430c805d011e1cec39f8ff3104a095432c836f0c6e18d46df8dc30cd636ea397c0110cbe013c02684d3086a021401c8d1d040e1d44807848902b2041417087750e761cfc7f98825010e430c8058ca10c6e44143974775811e0174636475184121efc3a0808f0126017402f81c320ee31a239ec17704a91cbe69e8d411a7e19ae33286b10c4a40ca32fc209025a050409b903d18ed111e0dd8011088e04b40a081371fd9111e3ee81bb009a00440fe80ed0072111c047809300c2017c0e18ca3199a1df40e88d54888f1f740dd804f009a014400b81fd01da00e439f8825088e197c03088a88cbf1cfc412873b1f8e10d401c8d1d1a92252c65186650c9244148058d650c6e18946b486b10c1d111e69891991a5906ee0fe80ed086a1f7401c8d1d0416083446f81bb091212ac33584470cbe023c39d87391f8e1ecc402900f1a6235241228807005a01f4476465f8416083402d8061005a091469644478fba07f40dd866b01da10d446f80390cbe111a335cd1d040e0834096814101fe1cbc7df88048cbf3474255848900721cec39f8fc7104a403c8d38d48837703b421a88df03fa1f7401c8207041a041c82182e1025a06ec04387790e7e111e047806119e906ee821812d1a3a08341038107060210d446f80391a5e34b4030863b011e1ce439f87b3104a201c25c900b037507f607684350fba021401c8d1d040e08340178037006a00cc33588df028205f4255810705c20c04696865f227e06ee476830f10e505f66988cad0c520364180827306fe0b32076c7dd010a3474223817d01da00bc01b80350066218c0dd84d303fa12ac68241fd840e083408383011a62328431384530a3e11ea0ddc08500723474103820d14422c9c08383011de234c4650862708a611b4292873d1a7e25e481190bc81db00e468e8207041a03b40dd8751025a04043cb80ff104e0b8418087bf03fa3bc23a8c1bb01da00e468e875100c6023c39d8fc70eea209e244900f14411dd601c8063011e1cec7f98d1d040e083408382e10602021c34e8ef08ea300e468e8207041a371c2538797029a041c64082e106020174699808f0eea021a0ddc0ed007205040dd873b104d06ee0a080391a3a16a4103859f0b2e16941068fc71fe606ec682900f0912041c1708301010e1d4469a41bb8282134c04280391a3a16a4103859f0b2e169410686270956114c083847b0a3a0b8418080871a6a34fc03186390c2a4592076cd1d00720044028804d009e03b4418848901de06ec7e3900f1b5228846988141105503b6027804d002200e417080ed03763fcc0438cf28377239410582090e761f0c0478091026a070c685863908b214cc7d881bb18ca071463448e5841a0824031806100ba3534640832d024120c6027804d00a200e41038209020a04b4418873b011e024c031805f038641dc66d4831807220c47e380390c2e1d446588d33229244148778d931bb61bcc6e54751807249f20bec0391a3a081c1068d7300c605f4335808f0e761cfc7e38ff3104a1cbc40281070ea24192402c4890956403c6b7472f807234741708301010e34ba335c207041a23920bec0631a3a081c106812d02fa00bc01b8101095635ba0bec12d00723474103820d02fa040407f848909560b841808d6f201e34bc3df81fd8e5e021a0bec12d0c72031c01c81fd040e014402787511ade34bc335810505c2021c3b98779202a05f422c844308fe170c26b915e8cd701446b78639007234742538d771f96402a223c7dd1a3a19ac09688051ae6361c0318447005e23fa223cd870f2e111a47fc639018e00e468e81fd040e01440278d6f1a5e) (ReplayFast.packedGroup 6 0x1a9a1bcc697082a1c0433681090e7a16642c78379074a0f8c64d841507261bbc37086f10b3e178433386850c4e493c78c8f11083a3c2c3d7850b0e9a31f264dc34b06922b9a2f0c3310bc20cd264acf2b1de20a6c7804c859d0e3a1414d8e9299033ea47a683d88b3f100c56043798b3e163c1fc8f8304460de402683d905b6040a4f2cbbd171a27946424c7186860d245954c5b88022daa627c3a7190127966158bbc8bc301ec41d425184a217843418bc309ae11fc3378c5b02122b2c6278c9116e63eec3b487cd093611fc56581110b92135c7dd876d0e66133c7448341161e096474289e51d25316e3418bc309ae11fc343869716e6044c62d8acb1f7617247f44c5b8d261a5c33780390d0219f41fb8c8c8bc309442f08b730226316c0938e8906820e945874c5b8bc231c2128cc5b04a1322609e8e5e98b7322433783a5074e04246278c5b192310547ec4c4f8e02049c20a82d5189e47dc81e4c8d8e02175c20b8f9318d23ea401380c10c1e0d7c1ec4c898d2e32161d283a718b7316c640cc5f18ed31f6540875117a531de0938e8918e7044c0888aac98e30fdc2eb84171f2631a406080bd061131b6133830698d308ec7c98079024917861fb8701082a1a5c16a8fad23ee0c141bb85e11f36167c38b4251874a30ac62d8f15074a30ac62d870704a131967c7841c98c701442294c5f8bae105c3ee823b1f261b8c03c90e284a330ac1d282e10d4247e47898efd1e32184c31d83810caa404c775881f1fe6094262dc34b06862bc262bc47d21e211d2629c0750511313e16a83f700723e741814c4b822217241184c478afe14b2621c37707b130fe08984d7028d228e2da88a29877035c61bc4d72409308e33b8c22986b15fc9134c338b8a08c2617c74d0ea130ae34b86a0984f1dc43cb48df87f2237a360c6c1102d308e06b82f4983f1eac3c54c1b980e1a8260bc0b50cd5304e16a83049817035c9224c078d221a543074c03880e3ff207ec04d01f92ffe42e91f080b7191402d48698c7621a25fdc20724951d161f591ca819b01843a2403b807603325fac2ad23512fbe0099068900b16ec40245978106165a3a3c6150e8d292e1f48a4a97cf13549024b4d8b8a496a06fc13101bd2c9e1fc91ea953b0f9c8ec40078062001a510c2a523312796156916e90570acc415497d808644d24bdc041227125e6033910089e310c4278495787d649523bec5810ef9252e1f782169293010c8ab492d80de46b247fc62d24b123be02091048aa719242a948ed83c23f82475c3ed241923961fd91c091bf16d48eb48d585423f122a1c06d0a8518ae1fa82208c1318a4304417d8c5605f2391c0570e45234602b90409173105434c82851f5922a63ae925491473e0c11180bd1fb5227e0ca822490e705d4432c3ef0429218e1ef8349083921760789216907b0a1434a8fac906303cc2d6482d8d2e0422413cc51189e16aa40ac2312296051a403c5c5034e08ba402c5651f3d1f762eb84170e251e5e23f858c8efb163c2cc86d323f51be637186f88eeb16dc111475181aa085a39ec4150d2e1c42397c5c90e261c3c1ff86871fd208c238ac6e1214d029620b85d702121c4c34990a6813303c41fd8259074a3e8c16783cd013202941c38185207519ae12c82ce8cbf105c8434609809e0c0413945e1857a3f922d2c0370c2e41fc31c861720ca00dc40f881d1f8e405422285670705165e3288fd30baa1586148823a8973170c27788150a8d12a601a861920fd0c6603084b8841b185c3de909e83773f1c7f990e882fb0154777410780e605840ef81be80b73d7c254914680b3016402d82b9054e3a7202dceab053e3a8202cce1b1c3a0a84710404b8f0609fa01cc05b17ea041c01c80710bc100e6083804b0072347404d80590632012c105820d016605f401684350cbd05f61e48247249a235467a8c6d062633ea083cd1d0096158402581bb007234742cf85a500ee01d4050809f00e201cc2ac8597014605f482186090956041c032459787920f4c197820912e625244b2897b034e3344666831318d1041e106820701fe0b8482184890072041c249c623092506ee2cb846b03751826103820d060203fa083c1071b51124e02187148377016c0dd8bf483fb189c02884ab0afa114a0ddc66b007234742388473092601140fe81bb1b9e35cc6a68da90296400c64044938072016404d80a1092507f601c8d1d07a60f2402281bb0166052c04d832f03fa227c3048d768cd734742cb807508e6016402281bb0bc2197e687889f1a15165e02d8bf4894f207c7f98256863305443cb42578086188c80841fd8416083446a88d7005906ee103820d01fe1a0c080417d825a1e5c051410797ce36b2076c021206d02363df87410125016e68c87dd010a3474103820d01da10d40dd805b005e00dc01a803311be28840be810708c22a7202dc1bb01da1f7468e81fd00b6023432f8d1d086a237c028869d1b5902363ee80ed037607f402d84350072095c46f8051009a013c6b7808d025a04d47d88c7c84af1f7407681bb03fa016c01c820b041a095c7fd84611de2379c6bb8d510c32111a12bcd49063201846b78c7d026a023c6b788ef0b2d016e68e8a210072004402d808300fa410c335812d08c2023c6a4919518f907f60dd80ed0fba00e468e8207041a10ec12b81fd0022)) (q (ReplayFast.packedGroup 6 0xf741ef8b36a0631b7c81850378dbe1b9490150318dca494280cc64d203140be0bb92389f4317d47d0502d85a60f941dc4f4787ea3d1a813c68d099d405e1f4870886d317d431488f085e31e141dc836905e133966728c4aa0130974183500784ba0b1a7fec3ad05993fe6012801f02413fd6011801d02493fbe1f98fb89fdb1d2c6bb4ead87ce05cc7568a9c9fc301340cc4fb98822411a1bac3e71e323ee41ba46bb8d7613ec1b14e619cc23c7409f8f089fab1bf487986fe9f9714b42dc43618e060d841ec4fc5804600540804fbf8cde1afc3844fb182ee2a027d2c01108a502a612d80a9059d3e8e1228247058d3e862fb869a899f11fc26b84ce9f3f01140804f9d87e6411a7cdc40f1f230fcc2124f8b880a2ef20bcc2c702f20b325a6c11116993e060b98ebc86d70dac7844dc38d0e19bc350472d9b861d7a193c04d204d0b7e19382de82f3012491a417182e205e43964f598816312a7a6c3030c523d327a8c6c920193d3602482709e8319bc354466d89be19b21bac17b06e93cf636786fe9e330f9c0bd82149e03011c0cc4eff83560d8a777c05722613ab63af879f06e13a865c68395175539ce00a801d016d39b6367860e9c9f0fbc6ae894a9c930c24182804f228538fe02990049c7704dc7174e219ce6393c0978eac86ef39b41bb8ea2866b0cd4198807b2079386e013801901fd226e205889a8b4316cc25b85a10a5d384e2c3847c9c171b4c8ef4cfb99f62eaa16dc2db01d240c2703c5230ed515ce2b984f308923f524a1c347161d24a6494871b1285380614283329bfb161c23d4df589e615cc6f7c5b30892149a6f3c4d30d45378e147807f065d0a3e19a828f065d376e71b8e2d053638aa6ebc01102490b7e06082de9ba71c6c56d4dcf8cde3eda6e5c4fb0b55371e3b58dc38a4607620cbc6d30b6a065a6dfc6d70ded065e0cb8dac9b77031c7e14db781ae19dc1794b27964e0f147c548f1858e0b3c03a8fe28d3f137c34f42f591e20bd20dcc079037136ce16982ee9b5b15d47c84da980e202da6d0c4111f15365e38d8b5a9b27103c7c94d8f87da23ac8338c2285630ac47b44d5d8eca35726c3c4110845360e349871089031a3c2404d7f8b4616542944d379a6e38c477f82a71e4135ee22d855c9aef135c6b9c113028934666a480451a3135a66b48f5123e6391a6b4cd69054e0acc79e4d6f82ea08521bbc12f1c850bee1fb837705f535a671d829b1c7d34be229917900a20c0a132c3f704ca34ba6b2c3ef0ea1022604491d517551af627c86df0d961af26b0c57b0ab93576429870885f70bec1ec4d599c961c1c7244d55847601e47c94d5187ee064c07b821c9a9b02dc6a480470439352602280b69a87350460282b7182935066008d6d0576360269fd00920aa0c2269ec3cd060534ee03880b70026048269cd07700e602da69bcd37054a0a8c71b4d379e0a0aec71641d787de075c10a4d3580e2436a699c57b19fd34c603981be9a5f01141814d2da3f2435c388441f881e107a690c33521d60cba68ec0751075346600d81009a2b0b3c1638d0f80ea413a044c4190111342e07b83029a0b159c7cf431f8d1a0c7a67fd0d71f9e0a2403f855c863f044c18f4cfb941a0e6c58348118bae105c40844818cf6120267ac5870dfd33ce3418306814b042434780a499db04446384ce5a1421d42168c30305a20c6a66fc3e10ea1336e038807903e5335e0d9845d0ab933463d68ccd9f1a312a665c4031895092e12589e4998f0b5420a86970e7a17843278fac99831c1416c83d881130224646c71b177931de0d790f698e7105c085910c98e33e943b6478b828a1cd639a878a986706ac8fa4089825a0d943858088982f15dc2799074915f101c118411d823e0472165c10f080e30ca128c1271d1102261288b8d177a022463b88af059523c63c48760859731cc4788c71182e161c37f86fd0dc2323405a8f8103f21fc486582ca991b049c1458e9d191a3aaa60bc1271d1523c66398c1711e2161c37e86e10516049c7438e93191b0a9458348f1824e31cc74548b189be43d2457c41707c6161c64f81090dfe1a3c34986bf0da232341fb83f911e222bc91f876510a623ac384866f1f6e2ec2457c1090d1e22c445780a4991b042434986d10d1e08246464c77811209446608c73024e3a2c20d8c7699832ef40448c5e99771aac3954ca79f2602f4634430b87ee1a04133830a992316e42d54c3b818231a23bec185032600b2336c449096502265de825101122e3216ec6771875022639e86e10d2e19b44168089082a1a9c35084df19222d041a48ca70b0e1df437f86d10d0a0b742f08331016a495c23c9179059d329e65383910dda11cc233846d1e123c647898e2f1d9e3c347858615057600dc0e4907e99231cf43708697105a105416a8c910bc247dc81e8fa2996b06dc11d4811902201ec8864cb19f1a3eea656c44b18ad32061e683bf07a63202653c3911e123c4476781cd1419047608e802c994706040164ca184763e840df48f5941a2ee40d38ac08d7b0d7c35e472b8e5623ba478c8f111ea183a64fc35f0d962742627c5870df50226371808893cb0d7401647ab8da21bda128c25117550c767dd840706390de619e82d307da19dc06b8c230f161eac61b4251977a2e3412889e506f231c4627437986f231f626f86678d2e) (ReplayFast.packedGroup 6 0x25414991930f660afc6ad8d81202a1c04037892d206a420c18786430a664224701427b857e02546c0829323261ecc6ad827b19ce09fc701863f062a09f213fc441234509ee382870100d6451c841863304f645f47014095a3261ecc1498cfd0cba207c7e38095235218ec46a827f0b9a1c0c2ce87010b4631ac6718071103233c48308cdd0ab201bc37590830c8e33aa830c7050b4e0f5c2ce8595048a10d43269019230e18a43168cd919d233bc30d846919c12066671859d0b461b5c859855b04fa337418a8f4b19d509fe2e6906108d6337204ac293057e197440f8fc7012a18cc31d881922dd02568c98cfd0e061c0404a91a90c8609fc32685550dd509fe80a82930f66420c13f830f0e061c048c786eb0c8e348a8c7c7050e0214cc22c918e8c870a4c8c987b30c8634aa8d4c2bf19ed206615f843500921c1438185950b4609148c3860f1a9618b41308d6711de329408381df02c2153440c4095812a11048d4518fa31e37628d4c2bf2351025615f8095235334340378cf6a34b354c0378dc8a3470b0c23584350e0a1c0c12286492416183a04ac3cb057e464c67e87b30e0a0f543808095065e468c8d288d5062a1b6c64b51a58e0a1c0463a83170db6358a8d1c29304fa31d423480b31aa604e44c64095857e0a4c8c987b3012a09f467b4095857e33f43828701061e02546b583151c2a1b6e324869a812b0afc67b919319fa0c541878073012a02d405984350e0a1c0c3808245024a4434299845b0db6183c34d86ab0c5a38428cac1df20ad464e149881d0cba346a8c7c6470d35461e3828703048a10cc317860e8c37186c285848f087d45f6187869a9e8b3d146a391991b213d1621a87050e0609147a2860f0c66192480590011b7945ee70690c31b713d16314862d22e618ec7a28d66a2e720a48848e0ea2df18e431d8d4ea2cf1ecc46a8d630992353a637ccf719fa235463751639aae35f446a8c8aa2bf185c30a8dc0a0230ba4808431380ce0a84189804aa2b7422c7af5157874640e28aac3f50439454e32582c8a29f14e432086daa13b16cc84e852e809718ec0254ee99bb60acc1538ee89adf05d43968d6ea297104438950bf80620a7c85f514980c20a7c04750358c8a40d231ec495007a18f2211c5b30a4d0e261f88389084545063ed85dea1ab43542ef4cb5881e32d289dc865214208ba89cca9d2142201a801c4150e2130d62be8474842b0f9c10a4b2787422c9a619c3ad19e92fbe2da8c3489530acc25445538542400a20fc20717dd0f4e1fa841e8307060c61940818102154a1e0c3d3007219bc1e083088e4f01bc3934229840208a288fc079223d409603c902491530fac454436184160d8289ac40508022db2899c5bf0b822a521aec957167506060c0835ca16316fc2e085bb15b139462018806915f043c4574d659aca293a07fc01b002203fa651c6510c1d04c685881311c3204ec7294133895604ca621cc43194638640a08e8e9c831b441338630978f2f1c72882a11c8144c61f5821487130f141dd8388a253062c0fd511581ae4412811c06120f53b9e0118015020505960b2819a9a8715fc23d437d9ad20df46c08c011a830a9c6a24add95ba3502060c0c107b11b367178f13054e3bf21afc35f0d992b766a182b5057236723bec77d1f05259e7738add0696259a56ecadd12c9403631486849c77408c18c435d89f60d725e3c29f05723dba50aca15142615a45e34a158ad6159450a4e33880e2db2644c3eb068a22a2592cc891649092e1fc824b07160e24122877c8ac3193c8658560858b09141624a2981aa28a270bc629236d0d761ae913a8a0f17d42834ca3988604d409c8e3292cf259c1a28ee68d9b1b348064c63809a328a162c247058904de19f8d688267189c6314131826a04c470b412f9c7604cc731812f1c6504ce09981371c2d3ea63b3822e9c773a3c729813d1c31310e7448e3b1e1d0df61be8c429c7b3ea471e829b0566390271ece3d054e3d0a7d4cf5d1ca20a647b74c899912398c09d8e32991304fc0a08e16964b3c3c6448e2e95bb0d2454449878c4e1a124b8c971130d2a2e1fc820713cb3ea44f283d8930f2a2c4c3897715c12a2e5928aed068e263a4b8cadd12e125a64b4911506860d2c545496992d225b419f8964a22b2a9c1a08a8e8eeb03cc3ba4ee7951e2a6c1a3896c92ef0ce419e89769d9716440b54981873625d24b9cee71c8a0714765497192e226041a2897295bb0d241a1834b15b944462dd8544a21b006c88a51058cee0fb48e2497186760cfc4b8498786820ce44c35101803a00440d04e6d8d9239b287bc3bb0e2543ce1048ea1047d43c6184805323d943ae3918faf20e212ca871ccd110c5436e83891bd043943361fa909a81db3fe4076860ea0d318a41394ea1a0d20f62685cea1160d096e12d8d0aa18f03dc0c4821ca173105c19b81bea16f3fd483350b19cbe38bc0978e889baf004c6eb50af83ca08ea855c4111f21429e009801102454266138801d0bf20d8a843ce731a61048602480b681db03b40138120a103407c1b1506982ce419e35c8362a04f171c0899026a0bb093c5874a3383fe080451950558c4a1b5207cc5b7031203e265ac5d519693b260bd8ec8913f16d41fd80f7113d413e08788149f6305cc7d845a1a37a1682821c24f1dd503e607c821ea083))) (q (q (ReplayFast.packedGroup 6 0x1c645874bf79b6a3644626808d17ee1bdc8c08cae989b0adc6b84bf78e0211cc2c38c09039e2772414c0491b62185c32085950b4610a42938df90caa207c40e8fc7202a23bc2a18cb919c60dfc8ca481980a645623e4ce112302330a3dcccbf2302383a2f5c3d5078617aa257c08d0b4e165425880d9095d17ae0a883088a3b12fc64b40b99ab602e46ce4351811a0f541e1826b04e218a41844287848a18bc3388d5b011a1c8c6c0829f228d098e3388d4484bf464440e4095983a2ff41ea83cb06623004150831515d502365fb851d04be0d4414390ad0526091433886290c5a097413180950119148602f81c922e1025668d812d006e169c2ca8095027604d429084af189a414c643452188ce349401b865d103e3f1c807909f091231448298c8a812b362c6bc84670cba35f43dc881e811b0914856867104c2098c316851d04be0d4414382bd052616542d1808d1b0235b46bc87c908ce149c2f5408d848a42b4338826104c6097431680830ca2147412f8287057a0254149808d1a361f2466a805f0a4219723e4c65d104a1cfc45a8cc8811b0234633454f9f6623ba046c5950b46119c29385eb006e36747028df10a9e02342af45eb806e17ac6d28d9b2226157a2f5d1770a9f070c82b88188a3b341c12fc25f215a09143e44351850e097c85682bd052609141a8862d0ce236546e88d750282153c6d5851d0cb9153e12290ad06a218b4338825f0a9e37546e8828705261c142f5848909221a141808c488bd7185c01b91130885153e856824506a218b433884d3012a11dc14390ad04be09141a8862d0ce235d40a08dd1057a365414991870c6620a428ec8250e7e22d40498cdd038607540e78dcd196614747f84351850e42b415e8095052609142a785eb17ee194433891870c22328c1a88659103e20947e3873f17c636446b88cd9028222d21a8cd811b6a339c0a08037091e017c1a84ca3810619448c684d308f9319e8c6847c97ef097c6864be3806e44722f5c25f215a09142f587c98c5e19c468645eb8bd6153c14390ad057a0a4c3e4862904c609846cf8db91b0a383c8b98141103e20947e3873f231e23bc45a809309fe32fc8308ce88f9317ac2a7828704be42b41498705048a19c46ee8dab221200dc7e8881f18923f1c807848922fa3752338c7050e0610d465145eb84be42b43828703048a37446ff84350ca219c22a7c28704be42b415e87050e06091431991870a9e17ac6e88dff086a19c6314860e8bd70a4c85682bd04be0a1c3199187012a09142a785eb09a61c1438186370ce2050437586290c1e10d423b46eb9b3e3cdc707865d103e20947e3873f213e22d46f9828519d119c612f87050b4e0f5c2ce8595048a35d46c68d85086a18a480c454f8526153c2f5cd911b6a35c46d586370282371432e88250e7e22d466c85550dd5153e31985eb006e123c22187bf1f8e1d0440f865d1b3a36046e881410106024c0ea81c91be246346734287812a2fda12fc09504be2fda142c54f0dd509fe3388003102d097e68d82930cba09fc856825f230e193c14382850e0a1c0c317843320660a4c67e8639103a40541c18533104a1cfc5f187c9214a34aa5f1c4bf1a451f260318c6700662f8c3e48093038606fc0b0881908da32da3e4c12d026a1f2468b846d03c632da5f1cbe30a8637ec2368dec98cf024404781c3039e072409681350f922f8e671846d19c11f2688681bf024a0584633427fa15a097c8c3864f0e0a1c0c317843320660af41498da31b4e197440e9015214a12fc6cd846d1b31097e03190ad057a0a4c5f1827f1ada36446d287c904be09644218521806e207c4128fc70e7e403c0478489025a04ec09a8c4120a631ea13fcbe30c720a4c29080370b4a36fc5f2827f039e34026dfc617006e0a4c3e4838520fe169401b8639039e2f84680c843103e20747e39015231e403c1c184ef0a2e11fc2e191448f9318b438186d509fe210c7d9918e8a432f8c6e087c9038607540e781c91b6232bc66c85211fe11f265f18dc11ae218e403182930f9234041c147c98f921f1c3a088250122001c4148033188a36e46578d05870a1822680c53317c6370485680630526340466c86eb1b8a42946d88d05188a1974412873f012200cc6578385224d341688580068dd71c0c380864f0dd5340629d85431b621bb46e24be39a0e0a4c85682bd217618e40318037231e403c28290bd103a209480a873f070645c468090ad057a07245f1847f0b861afc3fe87311b7e341285dc615217545ae029916aa15b33dc04a8bf7215a1ecc8c9518f8c2e428a8bec3010d091b6e38287010db5441e30b8703070218b436a84ff088a3ecc8cd50598cb241648a450ad9a360a4c31d8061219d33ae80a8c9718ba11b4230814d017a37dc6ec91071ebe01e467550519ab601846c08e0321061e0439f90bf18aa013c3e3863f048a10cc23684611be237442648f5f191e339c8568079006200cc62a9051197942b66ad80611b020f541e583311c06420c2648781191e1cfc03c90bf011e42b462a514785c2461c0308d810c92380c2308de502820f3a830c1c320ad20660ea81cf19711e5601880331859190e8d8881c8b9b18ec88445599be23f1c84f427f8c2e468213ec6e50aad09ee1a787950f321ecc410892d0cae18546b34095812a09f413d8dd084fb) (ReplayFast.packedGroup 6 0x303c2148d98824309fc0468121091e12440f886211bfd07c629f827f0242124404681f10842036412544218a7e09fc090849109b9048629f808d0842048406c8c55098207c46144121884214fc03681d908aa02342978d8118aa130464788451ab60a7c14e8c1502423672297c53f0842137603681f1098218e40468c930cb631e432582b9056e2fb463d90e523063264635911b0a8507c603681d908aa023442284dd03e2351415c82b717fa04846a341f180da076422a808d054e0a841528c011ada0486038814b03e2048226ecc3d054230e2210c1ef04fe130401e853f011a18a42a78d81027e108464788451ab5108613f806d03b212bc04685950e02168c14f829d182a36742148819084238142978cbd088614443dd8bd50fbe1c6426e465b991e31e41508c748a7f09fc04684bf0a7e383406c8c5d1c06153e31c8f608a7f19bc0ec86a28a1b0d9465d427f84fe36d20f8c1f108e909fe0ec8daf00da023425f84c11b7a31fc422853e80db341c036866f03df0764354406d80da076404683c307961c0413f8de50c723f9c28685111bc237ac37981ee88bf37cc06c882684ff117c0ec827e88bf0764257854f08be37fc320c08d0c43036462a445f8922117a2a7c06d0c422fe4421854f0b491886379836d811a0f0c1e5870103dd01b6046836d2302168c2ca806d0afa149a2d2c08d1c1e036463044218c2e1884702406d80da07646884203807a12d20f7c4210b060812036c36d00da16920f6c4bf1c19026e25f8c5c80db123c24881ef011a460402981d908aa11d423b81ed0406026c802819b1ce619046308c55186218840368281097e092c61c884518b9190604680d902961304649409b8922123c0468053013602dc038824b01b2347a125c4c11851026e046918100a6165404d85fb11ca09ba101c053011a16548de819d033e239473941ef811a076422a881906fe18a48de8c5908ea11dc0f7820301e2067204dc3c30b2a026c12580e1044516960ec84af08bf0234581439d997e0364616436d83b232dc0468cbd17f230b406c86a884ff115423a41d9811a1c0c0ec856304fe346c31c836d0c5a46046bf86d506ca0e0468385a52016210440e882319562fc480a87a3009218e47af8c9d00e613a405b81c307390db668d863904fe07642b184550b2a168c293915f0eaa370432d881d0f6640547af8cd906da143c657845f08f10db66e085630b461654293808d07860f4423c804908be32bc320836d1b2119061ea83cb0c8244b40a78c6e8eab07642b185a30b2a149c68d863904fe1154046875508f201242f587b7217a207c40e88411f8e40542af8f5f007a3274616815122591ede31c87b68eab1d540ec47b7908233123aac5630dfd0db61c5836d15f509fe0ec856308aa09fc23c4611870235fc36a443d98320ae46c2427f811a09fc8c084291a3610f43088cab056e32a221ec27f085210f468d461183b2346c31c830c84ff09fc68d445f80e6012404683c30b2a077c090900502a2088a13fc1d90ac6168c2ca8527009202341ea83cb0c72457c22f8dc10c223d7c677827f0c82359c1508d8a84ff117c13f46118f863f1c4bd8cc50bd609fe13f8da48bd7023440c837f040618a42f591bc88bf457c31c81d922b6117c30887551a8e0adc6a24755854a0a846b646118c22333c1508cd28c23012404684e9225914fe6a582a11ae1117e0ec915f0c7201d429f845f1ebe1f1440086110a163714355914e8c23012404687550add117e0ec915f0a7e01d4024808d07aa0f2c308864119e23364285845f0eab070c27480b688bf14e422f815e8c8301d4896814f051e314a308c1d90ac6457c37d853f8c72076404690e521fa14fc7af8cd5056e334a29fc639211510f66268d90883707342b741d99a2e11cc0ec8add0b06076420d42059d7e081220dc08d07860f2c3808ebf08420812048c0630066073c048427f856e362a0ecc1d91a561bc422a8df10c7236c46f88617011a16542d184e908f210a42938df90406106c65c420380920dfc0f581e99ce6067a0ecc455040607646f8882908f107661018641085a02343798473087a076460a8c210c2e195440f881d1f8e4054477854317e22fcc40c81ef22d613fc13f41d9840610f4320808d03b220640f786111a36195440f881d1f8e4054851854309fe45ac66441d9840610f437984e70c8202340ec8e05197a1aac47787b7202a150c1c18ce70a6607a439583650e0e37fc314827108af005400881be83b300dc03186f307261904269808d0c2e195440f881d104a3f1c80a873f2146110c2a1838308fe150429f845722e2023c3de88ef17c21f843aa81d88f7b2f9466287e102ee20242ef808915f9115e15c845711de362a22bc2b9195110f63798db508e630246e084e9011a1c043838db901b21a746228d711b7a04ec15c870d12fd106e3de88ee84ff185c04685f50c52460c13f8c211c1e359c8518fb310d109fe30b86ab0caa207c7e3918f088a10fc13f8c188407080c68b420598a22c42101cd1b0836080c2398adc84071904805881d09a610b4046870117ee238c26f84e70af215f458a8b21163e2c6c21e847f0b7a14fc22b85df10121f841018205001d2fde04683c307961c042738ebf0842314220dc6d7011a0f0c1e58db51b6236446268bf7084235c420d84e718a3)) (q (ReplayFast.packedGroup 6 0x352c030850d0f820c3c36d8dbc83b3001403680dd005e2f8c7e3881f10d233da017cdb51b02356c01b861d091e0504017844280db037400281d91b7237fc01b861700da357c6c2814f854e18ec0a0905880db076412287030e0a048421a806d1c1a1924307862d1c1e03746dc80371bfe00140468845029e3614649814100ba023c39d873f1f8e209484f87471be63cdc37886ea80db01b40ecc1ef024210d406e800509a612bc0468703048a036431481d9240619c4324822b0922315462e8c3d1872185c223422b848a0484314867101ba36d41158d711a96018440d41ef8242001426984af011a0f541e5824503de36e411586290d0e19c46b8814f0662352c18a8aee83df048421a80dd000a134c2578703048a00dc0f78dff0c52076490186410ce2360431986491ab6380c125c315087907be06e8037010a048400284d308fa185c80787bf1f8e1d0440f814f03de430412541ef8c2e053c0f7919b1abd07be0a7812101ba0914338862d1c1e1d1c79b86f1050a10846cf414f829e048406e82451b023614153862904c5053e090843501ba001426984af0e06091415c829f1bfe356c0ec8651240503760908005011a09140a781ef01ba306460480d90c52092c5f48671180218d45f58bfc81bb03741158d1f049710d4002808d0e0a1c0c12280d90c5219c430786330c9231746c48beb1ac508ae21a87050e0609146dc8dbd0c52192430740dd800a134c257808d048a03746dc80d90c52076462286711ae20b846a582a1027e0c5489f40dd8c6a0014046861708d6195440f8fc71f2e08ac87780dd0b4a46041ce422b811a169c2ce85950b46117a06ec635000a185c32a881f1f8e3e5c03b8049086a134c257808d048a157c00080dd01b218a43388c3d220630e206ec3c30b2a316406e84c3192507be0a78435000a134c257808d0e0a0f5438183cb0b2a168c1228dff1b6a305406c862918aa19c43078d810922356c324813f1c060cc418a899115de11ac22d80b1053a37c45bc89f31b3a159c0f7852716ed053e002866f09a61aa205cc0b90c3503760a580bd208a02dc016817f1f0502e67e3881f222d01b63438de7000b01b468880dd000a13746e8400581ba01b46e880dd000a02340a785311b02380c1ea83cb1ab60cc418a80b8829f344406e814f1b0200147018db503de092c7028d5b00c2420c3bf84670ab1053e6c0829f0496356a002c0dd1a22001421a87050e060914324860f0c5a1c1c70240dd9a22001403687050e02184c0a780dd1b5636f4234864918121a6c187850d0496352a06ec14f1a22097c06e420d80e608aa06ec06d01ba343404687050e06091421a8469183a19243078add0c5a119c273834c81bb02340f780dd08d2300412584e7041a119c1a6cc210b2a1c042d185271822142c1a6436d8e322c6a06ec0050c2601b460680dd1f8e207c32a863722de43946ef425f9a220014036825f06da07bc3838ddc86db01b40428d9505760db423c425f829e34440028613011a14842988d630c760a9c030825f10d11436153850c8a431c1438086490d360c3c125852105723502290ccf70a1b018402541ef811a1c0c316918103dd07c6187831510c22ff20a7cd111b860012090c06d1a1903760368dab0b2a168c2148ddd11de32cc2f584730a4d0016036808d03e236ac6ea86291aea37440028c0d009209c41b280dd056e3654214837f1bba048465940dd811a03646248dd11aea1a746ec8005181a385c1708629009209c41e183cb0e02430c4108799073e320c038814f016e139c90e8204800b023406c8c491ba235d415c813b000a430c34e8dd8805f40ac8a440058c2e023406c8c49007a207c4128fc70e861cfc0178445000e023c17084ff0386001402f80dd19ba083c0ba8e3f196507c604687050e06091421a81f11b6a37fc06c862918aa19c43078d81007a356c31986491c060c5421e84dd88d2305221ec29f027601848a8914883e310d404687050e06165438085a3048a07c4324860f0c5218b46dc8e0f08ce11a42738df30a4e142c21e834d96361c6458c427fa042157a0f8c24503e209fc338862908d210f213fccfd041b0a8467b41f1869a07c41068e0d09be0762106c6352186207c7e3802f041a00dc2348c18841b00bc046820d04de18b4707855f04fd10862908ce8841b0124233820c805f023490a81d9005e26221a6c2451b7236f46b886290ce2352c40d806108d230220f8c435011a1c142d383d70b3a165412281f1069a45ec86180d90c5231743389019007a358c7a28e15220e1d1c708434d8c2e43046c441f1886a023438285a707ae16742ca824503e2361406c8629187a19c480c803d1a8a119c37a91070df907c640f8fc7011a07c470680d918ba00f42338df721de157c3e4420d811a37cc60c90ef041a1ee20f8c635086a1c142d3870307ae16742ca824503e2193480c92030c5a383c2348c19041a09fe2338df283e320843cc82e1011a0f541e5870104960cc40f88d6b062a2bcc38d834c8497023429841f187aa0f2c198808d19ee1c0418a870d15e507be379861083b31c1480641218c2e23bc3958fc70bda3d5a036c1d900da09fc0908de503e237ac12581ee86a30adc6bc424b811a03643148d7905720adc1508c0f1b32354c02490e510320d446f6850d196d07c66bc82b9056e) (ReplayFast.packedGroup 6 0x103480e42858c3e404213dc2e904ad098e2c78f8284bf10d42198587016211e2125c4131f2508ae25f8f3884070fc48ab41f1886a10cc92941ef882e07b61f8842483b31d943cb415f8c6e0c3209fc1511a9104f60f28d3082433bcc78882ab1c6903761fa91d0813717442f140959e2238d409a8e90811b1874101406d9dae177476a402f805e3b4c29e8f28805f14ec29c8ede8013130474b4005848a1c0c382808d000a10cc391862f1dde461c1b2802f012a00246f080dd1b32026c27f91791af2379403684330e0a169c1eb859d0b2a354c09084652032303c1158dec8243354c15b8dc9234a42cc40d8ded0c8e37a204dc009005e3794004802f01ba366404a8de1000a461c046809b230232dc0e981211bd2192432586471b9246940af8dec82430024046809b000a3bbc39186870da643d48bc409b801200bc06e8d99000a461c3198deb01360d44884409b805e00240029187011a3bbc1b280951bc237ac30a809b1bd2207c41b86c70d5637b4326864f1b92354c9358d7881bb025401780091bc202340028eef06ca461c31787230b2a168c1c088191bd614ac65b91790a1e379430a90f50137192432586471b92469404d8dec801302340028eef00121b4c06e4009811a001404a80090c5e20642ca85a30a560372004c0050012037626f9178801302540029187011a3bbc1b284ff08de11840048c051b3a366c6d28d950c2a018c04d8da70c8e193c6d18d47103635b2004c005230e0374327864708de2b74004905118290026002846f15ba461c06e864f0c8e11840468eef07860f441c581910242197440e87b30012353c6ec86791ae900261ea83cb066233f400291870c66207403188250e7e1ecc04a808d22ce00246b190bf19d5002638090831aae07540044121981a300460e8bfd00de206a06ec005011a3bbc3fc8095812a00bc688409588da0012017c005012a11c406e802f011a001477786d30dfd03760178095000a18bc04685950b4610a40f7402f811a0014391862f08661c143819179005e01b681988b0805f00148bc808d0e4622c40029179012a11c4017808d0e4601b43418df280db001404a846508e2461c323917900da00bc319808d0e46037421486fc81bb03743418e0e81bb185432a8683103a37546af8f37202a01bc84b409b8d56425c81f86c680db02540178005011a18bc39185950b4611c46ff806d08522064295868322f101b604a80051b0211c46f8839d1ba2461c31784330e0a1c0c6ce809b1ab640cc036409b853a42cc25f8e090c8e380a04ac0050136037409080dd011a0014317809510323bbc1c0809b005e461c319872305c210cc3828703027e37546ee8cb301b218540198c49027a35d415c814f0cae353c41090330f3237641a7839f061e486c641413f848a0014317867119ee00140468eef01ba0914317867103b204f40178061050a45d206ec08d000a026c017872305c2461c31782451832303406c86710c922fa46008c1517fa307409f82a103e244fa04ac09b000a461c317808d048a037460686710c92025460a40dd813600148c380dd0ca2343206ec09b000a0374090c2871ba1037609e809b005e023456e80dd01b204846ca90231a9d048609e8005230e18cc046872305c2015c122864904c609ec0908d6d1b46092c6a341218866408c6a28d630cba44fc4108825062e1e6439f8c7506aa001c45a81c3039e26040ea8ccf194a355c2a6902481bb0234002872305c2461c6ea8d851abe192403083cf1c19026e2698705000a10cc381862f013640cc353409b800a026c22a802f09a602343918dff0d06037204dc12104be0014017808d1dde018c0ec910b027a023c018809b01b207b209ec02f011a050409e8d8501b230f2090c02f000a0234777812100c607641a68d5f1a8a03640a0827b22e90d3604680051dde0764031802f050a33f40a0910b22910a16002862f011a00cc13d80d9197e41ec40c8d9e84f70014317808d00621e5440c8262824300148c386470d0e10b40178633011a3bbc1b2872305c218bc60c8bdf18022ff461280d904860a840378be920f604fc6028381103230845f886ab0e8e185413d881f103a0c4441b8817202a1b1c81a85090a8212ec33187fa805f134c00291870cde0484142802f181a00148c38121050a30543098c010c660d345fe82a10c8619621a6c121050a001431784330e0a1c0c819825e850b023400287230cde0f541e18309230e0e74142864b069a0df46418dd11aea353c309831286fb0a1404680050e4619bc1ea83c306120d348c386470c9618cc2608c751932323c32d806f0c26196440e87b3202a11c484b9162850b023400287230cde0f541e1830906fa0a141a6c08d000a3bbc02b843307a2168c122834c86fb0e741be8dd8873b1194002437d8cde0234002872307aa0f0c184800508ca0234777805708660f442d182450986320c1a6c071029602f481e80b71ff631dc631816a850b130428e425f897e3072090c66f0242097a131cc551872408c620425f89a600148c3802f010a134c23d422b83aa1e820f7c8190a55076604283d507ae0f2c56e82b906f90486002866f0afa3edc8bc40dd916645e2036c4bf1c0500be32486a2800b001426980dd010a0484017865101063f4c2bc847c805f01b409080dd000a00bc30981d91ae2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e432284691e5100d679a891d1e4e188c01a80610c7618743e0814f12433cdc79c869d1e5d247601a86451e523cd430c8461029e3cba322cf350c8a01bc14a91910c32425248cc7b3229a235474b49138c6a091c0a084bf22ca1964794805f104a3b7c39f804d01263b1c0e890d30a9a3cca487c6391086210440e8ec7202a08347af8ede920b07440e58ec7009a3b7a47ec4e30bcd1ef611c82370b1e1ef2259c51f026502ee15680ba85033bbc259406b80d60a02462c4d911891ede2b287b691f3018485f48ef8b82300a106c04704191c5e20a871691cf07848b543d5878e0f523becd5519410a06152828085f70fe43be4005800a0bea395c3ed18450c7e204831e8e270cec4bb43d587aa1caa373c5d30dce1c4a471c411066d00668488019221d237619e88b491b703d467948d7882a0f622d1c3fb0b4521563d983188493091c124885491a713646b948c5867a044c41948bf87ce1d42199c69d066522d6448810f18e1215620a8854915b139c354438d8de21bb41c645cf8b9e48a2423c84705d63992455c247048a467a175c2eb1cba0ba472f48a38676107244ec6f10fb922462e088ae911341ac48c48879e860a847ae4885848a091c809488187523e8a43cc3a90dfd0a667748ddb1e0a0a6477a487791b20eb47d142c5875a02bc162487189ce1a9a436c01f004a20b4092485b8402172423f915c90b30d2472f4129867a04a242ac69706610bb674282ed1d29211e1758ef705ce3c52175c2ed05d63baa38bc6970e2d20ae06b80d5149d0406147801b8036004408048298e5a21921c0c3810ea1209e658875a9037312c26c8cec9003104c08d8236879f175c1e746998dc21a6480147df88fe135c3a587d10e66050c24c84cd010a10ec22a84788e2b16143ef42f985f2051a00cc11700311ba67c98d550e291b9e37486e70c1d0bc617890168ff7174442a801904751fae6e3822e8fbf16c490c44c382f6130a3e4c7e70ed5027e055809f00591f1631c86170ca9013605e804d00311f0e15d91608f7f3e4c3dec3bb04451eee33286848b5301742d4451b8d66146c36a47b98b061bd23dbc4ef0b76151a3d1c5c11f52177a3d0c14d20a5006600c8f948f37006465a477d80321df23cac01913c91e0e00c8a8a8eff00646314755803239b23a3c01918ed1d0e00c90308e83006481b411d80320472395c0191901029600c80a48e2b0064451470d80321c5204cc01901311c1e00c92028dd7006460346db8032306a0dbc019036d1b3600c92508d5700647ed40e38032038a33cc01917fd19c600c90248cc7006481d465b803240ca307c0190c1d00b600c802c855f18ec03082af219e18ec30c82af0f0519262e986e30e1d19060a09176837705840ef8047037515c6023807302c206fc2b8819e8c7b18e48904621828220aa30ec61d00860ba4938461f80320c2418280bd1fb90e1e1e683bf070d0bce12782f28c37006407588588c23184430d8b190ad22c5a30dc56b0ace2c72308c9d713b615944ec4603942a2f245e68567142d17ee5aa856b13d917b636685ed1c6e0a7c78245ed85720a8471645eb8fce1f3a2f1c4131fb1169e25f8f2e8b4b10347d645a381e20c0a2acc4e90d4d102e17c85de8563102c40342a981160d1c40a4297908e0a5c15482ad052a3db214bc559052e0ac22cec4110e21165630e863c8ab33d8c14d8f70869f16141a74019803241ac48e454f815e3ff22a1cc651ca115062be86f480331c6400c892089270ba4249424b8236092a29fc00507aa0f0c182453d98e208c229cc11b221d14ae1f08d6e886f104490f43d19ea6177a00cc71d0031009e27480b102b1006601384e9003100ae34384ca8043105c19b4019921e00ac30185fb004200641e883a3075220ec1388c9511b50f46213890e8247097c7dd402790da10dc1e88539117e008401381230222008429f84111f22426c74483f50a7a386c295453f8d2e1cf47f283328a7b0d1c1a088e68a5714ac469453987a216f40138021024610dc43688c50056237429c88fd0d2e180c010883b066514e608883411f76101c7c68815101202143cd85630bbd14ae44e88d701a6044c19e8e54886f17a448743d1804e0f4221ac113099d10ce2ef87db1539097e3b385de805710d421984d30a5614fc015853d08220cdc26c887908ea161c2be853910ee373c52541f1880e44e2015c52b0a7e243c21b84d3086a10cc208802b04be220419b8fb7115a11d4337857d149622aa015c41109a600ac010833723ba06fc0f88a9d0eb63e3484886a70d2e23e47dd88be83e310dc1b285fb086a00ac00c8433033207c47db86a704e2221423a86830d2e15f444388891122093c19c8ec88a7f243c29789048a7b1364438453989b2216a297c3f108224842295c4d5122514867dd847f022a13547f4451d880e413a286c5b50aea149a1e8c5d707a11426200841c89bb093c1a28f4889873c643f5851689630b4c18ec115063910de21b84330b6e139407984b0895f1b1477c445f853a06fa1cfc3f1073d111e2e4820109de309c7284421882e0ec21ebc5b7244107c627481f087430e8421343d1905a0f3e20b8c68873f103c908439da1ca11e21c0c4cf0fae1d6a1bec6770e890d46092910e869f139c2f3434d8daa1bfa18bc1111cf50c3615682951edd0a76207918a850f) (ReplayFast.packedGroup 6 0x12a485e81d5039620747918edf202a01fc3bb8ffe807700bc00e803108da3ccc0038f0700b63ca431c862f00a203048bc807f1e4613fc20d8ede806300740038f0700b602140178f2f08f600c428f91791df500760038f0700b63ca400e8f2f00623bec028807b001100c60038f0700b63ca43108f1a803b00bc23684a509463ccc7338f37003a3bec159803b0386072c0358ede803b1284252846d089611240038f07010a00bc02a80510182007403f81f9106a066a003c02f0c760a9c00380310e761ce47f9901500ae1124040846d08c212942518f331e52399c79b8f5f04a63b7c4738efa8103015c22480310e721ecc18c830f000e0214017805501023bec1bf88d11e363e248ff88d5034244048708e96810300c439f8825054e469a02bc0310e7e2094153802f02fa173479d40318062015a035c16100aa112425284a1106a4012018c007054e00bc317837f1e3623e473380310892129407e8f2f038646ba018c245005e001c1bf86091e6e184c78d83131d2e013476f8869103a4054153863b22f2147c79989051ebe2282003cf1b1e460aec042802f000e399c0188f07059a18ec15788f91df61cfc8c08080806300c402d8f2900c62fd477d805100f601fc74b8edf0392188a003c02f00d6001c02dc08300b501ae0428f231e0e0b341578efb048a460479d861500d60c4c76f804d1d2d001e7948f230576001c028807b00fe3a5c76f81350392021c0e28f32800f3ca47918247000e3ce415d8085059e211474b81350982021c797846d1e65014678d82b900b63ca40318639048e00bc31780c11e4601447338031027605bc0478f370e7e20948848f3b02fa1a0c3f840519e5218e404280511dbe07240e28f3308f6129420d84ff22f1071615c8639005e11b42598f2f1e6e12348d74051857200bc02a8161009a00b474b8135010e3ccc28f81e300a245e2043cf290c720214017856303aa11ec04984a50e7e05f4040c82522123cea003c2b90c7200bc0438f3303aa400440e8825202a1cfc7af84c9000e3b7c0408e9681830af440c408788da169a02dc05b1e3502060268e6680b71184797805b08c63ccc32882b90c82091c017805503aa072c7918edf02c223b401682911fc60474923405b80b6017615c8f1a80b7118479784631e661944017805b1e463c6c32081cb1dbe23b4040829123563e4a02dc4611e5e118c79981d50c823c6a02bc2951df5014620f9004806718bc40c402f9e363cd402e8e9700a23bec01980871e5200bc299846f1e5e016c02b8f07108a08aa02bc2a100ad02462148f2280b70a4c15f8f0700af3d5481a402f806611c40438f290066014477d862f00ae017474b8f351e6602448bc802f05260afc783805b0cba3b7c0e2881c805f3cd47948f330c723b1c0608edf005e3d7c0e387c7104a437c79d84291e4607d47ad40c184e209bc79a80711a5234ac0e7912d07ee091437d86cb06f622c434186eb1a7e049411a80c0839f3ccc05881cf1e460adc47e8610839f02c4214883f1e0e0a843dc861081233cd4019846f1e5e021c7948f330c72017474b80511df618bc02b84ff01220b0c214826f04e23cec17083650c2a195440f881d104220dc80a87990d8e3d7c35786ad1dbe44b40f2812d107e3c1c1508d27227e0d54187840107c6314c7838311097a12ec3d4409189fe3cd479986391e460adc20d865d1dbe207404881c581660afc05a911f1e0d02463fc8270810f1194019cec71c7200cc04380911e52118471c8f0700c23cd415c81c4812338e40438f0700c23cd415c8ec7006602440e2cf2f028245d2048cf350572024476380331e6a11b44aa8f3281233cd402e8e9700a23bec7638033010e3c1c0488f390c261a7479b40918c76018402b83150f8210f43098e671e6e12ac18087a0810f3cd415c8ec70066071479b861301223ce431a80871e5205bc031865902822094797873f08da432479940879e6a024479c8635038a3cdc30982b900a23bec76384610cb23cbc412873f010d02460e28f371e6a0ae40288efb00ba3a5c7638845057a3c8c0e788a1057218e42468090838b014477d805d1d2e3cd476381c51e72211415e8f23039e1a7415c8644838b3cd415c910b1e6a0ae40288efb1d8e021c797846108da3ca479980632191021e15c8141097e024c79481cf22d23c8a028c05d1d2e3cd4763803f006a18641568f07038a38e41428f370c4e187440f8ff3051a021c73382e100a212ac3d087bb1e5e244c79c461d806a3c1c79a82ad0c390a1601a8f071e6a0ab401f82851fe6207c30ed1210c6a46ac79c41c59e6a0ab40e28ff3103e119431e8f28838b0ab41468087050a399c1708f37095641f202ec61d038a3bec79a82ad1d8e00fc02e85a917ea1de439d873f1cce3cdc7f988250c4e12ac04382e10f7645b479c47799e6a071477d82ad1d8e00fc14287790e7e16a23c0c0111fc5071676381c5006618720e2c1c50c3b38e42328f29098211bc79741c59e6a3b1c09a8623039e07147918edf0c3a3c1c46a87810e7e452230ec2bd22d201fc41d8f290c961872311c2b90c46228679484610c8b19047974623826a05bc26484c1124118762648f38852b3c6c01ac0351c721914794829508ca3c9a14ac2950c3a3cba14ac6231d2e00d471c829511423cd489b8e668c47154c79a461d806a)) (q (ReplayFast.packedGroup 6 0x20e00b80a48103005c386407b802e1c1a035c0170dd5018e00b86da80c3005c0db405f802e1b3202ec0170d55016e00b80e280af005c3384055802e183a016c0170059010610e821f077600d62c7823a80531a34258402589d6056200bc885002d007e0e381d11c51005e0128889002e236444082c5006a007c849402591b2005c4448881044e1764012401791b2005c01488ab008216c427390b48083220402a82491216010402b834311ed015e38e887a80833fe4744811511ed00a646c888120d6010200bc8d90bd2229448588d910ee41ac00b802900823e8c1d281991206015c0b9871d1129015e12288d9048e0b24124860b0c0a17f43068ebd1d723aec76286190c76195c40f881d1fe61ecc14689791cae39dc0a5886d01d9009602a802500810156460871d119501461fc877480970e546444041806a24a200fc01f005242e2012c01f004a20b41a8403b834e0c5a01bc5d109c6029a01ac71d0e3224ba017c25d182500760e681c91c69002639180530a59001e8fc90d70e1d001635386650d51000e1668049058d000678d80031e0e00140008e39000e3c9c01b8009104a1cfc2d48e9700f600bc797847708fa0504328801c805f000c7838005000238e40038f27006e0024412873f0b523a5c03d8f35103e3f1c80784891fe6091c6948d2b005e023413d8e671df602f40a6903d009e0494209811d208a040c19183fb07b2059c0b1803384c608ea017c4d300063c1c00280011c72001c79380370012209439f85a91d2e01ec79a881f1f8e403c8c7881d202a091c30b8d271e6e13a434e8f390c6a00bc79484671e66427c4bd8f3b1d8e1894019813b1cce40f402685968067002440f8fc7000e3c9c79a861712f63b1c00280011c7200dc412873f0b523a5c7f980031e0e091c04987c3120a3c8c73380c1105e3bea017c03700c60e0c04784c7098a13bc09d915c803b023c02f8fd30a9a3b7a004c0050cba3cd2001c0071e4e001479a86172336000471c80071e4e00dc79a8617029e3cbc0018f2908ce3ccc01a8efb048a0184002881d104a1ecc39f88d522e223e474b89051ccd000e00286431e6a00140174001800a3cd40038f271e36000c78380351df6000479784691e52002485e8a2101223cea004c0011e5e11a47948f3500063c1c31d8f1b000a001c793881d0012246401e8e668003000479b8f1b00063c1c01a8efb0092091479a863b000a001c7938fd10066154c7338f291d2e052c05e8609060201dc83e905f095a0bea000cf3500063c1c31d8f1b000a001c79386170cb20c4c40f881d1d2e3f1c038808d1cce45340a580bd1e5211a4797911d000242a402540039e36001479a80071e4e01d400186330c723ca42348f2f003a3cdc24784931df60afc41d401d9e6a000c31c8f2908d23cbc2358f330c6a3ce400280071e4e199432e881f1f8e3fcc7cb8e67003a3bec021894904ae157c24482e11e761894342401d857e0362001c003000a001c7938f350c2e19647da848900123cbc2478fd11e6e399c00e846b1e52130474b912320fa0c0477d401d800e3c9c0028f350006185c32c80091e5e3f447338fb50916207c7e384451fe6122403a8f1b1e6611d413f850112f6194479d8ec7003a3bec12b82550376448c17282e31dbe3a5c4098139007602c405a81eb12ca3c8c1b382288077095c170804521d23b9c05985308013001c7938f350c2e207c7e3844509fe207480a800508e611a47998f2904fe25ec7af8f3b1d8e3b7c0ef81bb02c21dec77d4003800a3cd40038f27007a010c7338efb057e036479b8003091e3cbc239846902a23ccc4878f28800700140038f271e6a185c01e8e6700863bec15f80d91e6e196440f8fc700823b1c8c08f3b000610ac21f850b0d823ccc330846b08e63ce47948f2f108a0022002c03b000a38e201dc05d1e69001679a805500763cdc0288f0700ea015c79c82931e6a34a431480491c2e3c6c138883b056e19447918f29000a132462983291d2d01460288f3480af3c6c79a82b905420adc71c8f0721da3c8a01dc2931e6a001c7938f1b05720a8415682b71c723c1c77d8f230076399c06f85951d2e211479c403b88523cec03a8f35000e3c9c8768f390c6a015c794846908d600ec79740579e6a18d40038f27097e3cbc239813f1e66070c0f2850b0ade3b7a02acefb055a3c6a028c2a11e3500ee05c8f3280673cd431d80071e4e185c832881d1fa224647334031822624b2017c00723323c9a00ec0071e4e110c4bd848f09223b1c79b8d051ccd001e79a801d1e5200c477d80070f8e209430c86390ca9001e01980311df6001c71c846f1e5e11c4799801d1e5218e40178f5f09823b7c74b820d029600ea019c0311df6001c71c846f1e5e11c4799801d1e5218e40178033103a40547af84c11dbe3a5c14a8f07048e013401dcf1b0176399a019c29300623bec30c801d20ca3ca2018c0071c7200bc0188f3b0a4a05f43f8838523023e2405a819c806300747948639000e38e42388f3300623b7c7af87c7104a437a018c0071c7211bc797801d1e5201cc0188f07057e20ec325822a8063001c71c802f02c2077c0188f3b0c2a01cc00e8f290e4e0a4c15280331e4500c6292877a803b001c2328e38800f3cd401780071e0e016c7948639003a05f479d803108da3ccc01d8efb0566) (ReplayFast.packedGroup 6 0x1820cac5d509e6061c0ca823117f60184016845d033508c62ea84f30b6a081c11c8f930f7e01841e590c4806b00d40d8c71904c504ee1fd91e4808306c41d8924100820f141dd81191f063b2c05d4035914e00d4835891f027608c449f88e3125508c611890cd124d08c6218842d085e174c37188e3245219243ee88fb0d0e230c2de811504024674268413ba0d61c7449f8021119a08042e9906b085a10bc914864912021a1c2e4811502761f6426841e38e3a098a0e4c4fb036a061479f41a18d26192201ac8a703c60a340d08035039208c438e886e84631c7449184db046208044618719049224c436b81090d0e0912118c5bb0276439a0e4c03520d621f449a892b20d61c6c4a2825309ae072201ac03504c508a626b8498806b08a48aa862b04620a1412a84d90b7610c42178035061a231a01ad0ff0b1e10b42178035081e091c7c942558b764554063842b086210b421784db09321f2c3e787ed0fc21f9c3db82010a26069435f86c5006a2c9c45d42318b76031c2158431085a10bc43a893309b612643e587ed0fc2151c10081a5052108a62158431085e05b40c6818b054a0abc11480c7043208c42dd82551266136c24c87cb0fc208047a388c884ab08c42dd841904a908c6835893b126a135c11842a58316063483582a512561c6c4a2825305c50a960c6818b02da16ec1528311085610c421685150fc61fb488886d704931c7438c88c30fba24c2114c18d02da41ac1578249126a24cc2dd822904023d1c46342afa0d621f4142c437050909261fa818b031a05b4835842b08620abc49d89090a2a1b143f3884d11d6405c479866f04910abe7e0858f086210bc2dd84db055e0c04186c20107a10c0638c8312855f103c11d81e1232d068614681e3034218ac7ef82210b5a0ef41dd80eb01c2060c063906b085610c421782af126a233447982010b8a19dc3f087cb09390abe0638431085e16ec186820104df1c743f087cb0575060e0c182c5012208da0d0c1e3051a0684157817f031205b42158431085e245428a87e30fd21fb43e88317018e03c418088c704de22da180c0f101c2031c83582c5012243ec18682bb060224d218bd06b123605fc0c4842d0f6e069417d871d0e32230c189c437119d0bee16287bc855f41ac157893b11920bec8aa83118e3a249217dc0eb01c20bec18642afa0d60abc49a88cd062203ac070830105f624aa188d06b085610c490b821d12120fec36288f30a26406c4754301a0d610ac21780c701d60384078809111e6200433b8901093a307c91642af860216ec218842d061a485c18887ef0a8e069402082ae862310ac21887e50a261b1438e8906861b03ac07082af0122424c38c871d12610c062158431085a10bc87f91550b1e031c07580e101e20bec45b88c70cee12743e587ed22221c6436b914b119d0bee048803483430a340d081e285cb13542ef41a18b8a0804835842b086210bc0d0921710ba031c3f087cb07420aec38e88f304de24d215dc42b085e23a413789228343171410081a123ba0a920d0d06b12760684484428d83c641ac2db828d1062483c0798f9907ae03e40bf811d05760b8e46685c31276242410081a085770aec157411d84460eec16282370f7e06bc08e8090858b046408b802c857716ec152c2010e3a0a92146c1e304c616ec14682bb040210bc21887211016177c269813485770a343158263052a0abe38e88c2852b063411080f905290a3613182af051a217c38e8f4710dd0a3613182af0b6e0aec46480f90e3a24947e080e90122424c14642bb84c616ec2db91250e3a0956215842d057609540d042bb885610c448390ff02da145426c90d4855f0abc13142b3999a2022157c2010b7616dc892871d054a43fc48a816d04510a9649281a1120d0a562d683bd01d2060c048802d0776160466d823684f7104c0438236834310ac218842f0d8a0682114c42b086210bc11441e39116229c13181e304f61c744864291806a232213dc1a704f50a3638c893c850b1c6443f427b9e8e1c6486688ce83c7098c2dd842b085a09540f1426f8cee127208ec59b0239098e835891a81b30fd420780d884ab344c68484631a0500d6207803521fd094e08486870fba1b5c218842d085e170c2a287f30e6631cc2684231885610c42178230849344bc7c84247834a042c25c4245886210b421785c309961d3c2a2422b886210b41154231893217ac28a41eb880e07aa0f1c431085a078a0e4c8bd080604440e4422b827645fa114d1450a2907d61f083970eba2a720f5c1150391078e09d87ef0a8d00de2d78036839f17442d885e4839310b421785c91fd608c20e3c8a710e624520e2c201086210bc2c68771045d06ee05881f6836f02cc33541a1a3a61ff20cdc5d523cd05be045839903b9059e12e82ce82c70c34443414f868230fa09fc2591a2904ee21784310e4104d6224857f0b6606345f790d909ee03a404f847c824b137c23e411d81764464062410381ae0b4c19e878b0e5503f61fd82228137161404d40e3855a3fdc07140ed82963522071c2ad04a9005e00b86e68033005c00c404d802e013204fc017013d037e00b87fa81b3005c37440c1802e187a05dc0170c3502e600b879a814f005c17d40a5802e1dfa049c0170ea9024600b8746811f005c3a1408d802e1d02043c0170239))) (q (q (ReplayFast.packedGroup 6 0x39041c783a702ca127a247c093091d129623f81150e5d128e0d0848100a912863a88ba4893b049c2498e908933049c74784938222044c55340fb87ee03ea248c6d10dfd120616c8480891f15d437186f484fb116c13e448d8b7a11fc26a84cc884715d43728422891718042fa86e50daa1bd2241c20b1b95119e38082d511ad067e2bd86e307f6335c0cf86fd035a078423344718da215e437a446781ce08720cfc57b0dc6174c232855b09f6119a053c55b014e067a1b1c47106c641e2238c6010c0e41e2236c6690186121a235c4170cfa1a0400b40fd89aa2542053c55d08ca117405380fc88cf039c07e44658b2244f202ec48300b9118e777847886170f1c185444f880a10245b2426984d20c1a1b1c3631981108e2798093026a1144211444b8b26031212dc2d504b50f0e01184fb238d096e1fd825a81cf039c1e1419f87f6164427d80fd1f0603dc0cf4443805e01aa21fc719159910f638c89ce886311bc293442f89aa26c2216c66307b110ae07380c50b2603f2053c0e7014d106e38e871913590f4e04086930b3907a602381e886271d640b7400b80160c4a1e8c34910350e0608983808797020480143c381ee00b20b4c6b702d210e20edc08b0732076a1d0c8b90d2e105461587110dba01ea04ec283013a3ff2054c3ad01510e16049868f0d410e0e3e682dc86ff01ec3504033835605fc019437b82f21bfa10bc3e7042d0a968358bb90e3a0a921b3c3fb218d0d561d583d286a30fd418cc3ab20710c4618883188663428491f42a5854a47745d443239fda1ec20b8c0d5055d002e0058170801f002c007431980161ffa18bc00b102d0c4e00585f28623002c394430d8b061bfa180c6c5202d0b8e34186a885b71bc421342bb82ea44ea157cf8512950a968358128852311d43268c56850f11242be8124825304a45dc4255810e0b6a094c255025209644169093082e175c8868c68850b01ec6094255977204a4142882d04aa0a140948f470e320a1a146c57d05190a1e4d084d9081e2a141018ba1153a1d843e889a10b7a10cc2b1856b17ba0a345eb80d505ba1f7c61b8b59021619bc7ce904d050e3ef434a801b10750a3626f84490d4e1a5462b4285825208c47a38b6902121a1c2eb914b0e4a29b41f789a10dc20a1403d86a90b7a044c1c084df175d0a164628b3e82532ee438e8129175109be38e8ba884c7136c2ef4251821e0d0c12842598e321c745e74129977204a41188253881a091e34b90032136109c1df91f706620ea47f242318e322eea094c9a1046242ac09489cd13ee27a4203833d11de231440d8a1d1b7626ea094c231219a049c85589a1048e42ac4d0909b07e2094c0948a5501a613640888e531d1e137c0824253949a2ca459a889121422a72123ca311556231454f42319342091c12987190461094e12982558e32289a129c2470e322e0c54288910ed21d3454e91d5174109265368a9d1715091e38c8ad8848b1a0c7db423194162da411889a10b822c1411fc4d9045508c61fa8fb9177508ae087840701160d0440a407fa4360a2403f90fa827f04fc37e4221837a3b3a0f9c05f0d5107ae08a8e7a83c716fc26a81c788fe3eec08a868d1fd107162d8809a83770b5420a86970e7a3eb419a86b90c9e01ec7d341b18dfa1aa47c386a70c8e01ea004c26b239200220c1c64d030506a612c9208832b02bc0aa418b8afe06ea005c00b0362247a0c1cfd3088201f432f400b8016078c1f7826303fe10c4217890d11c6245c2dd87e10eb6085c063818b032a15a40c141958016098c217843103fe238c48b85bb0fc2202411585df0dae134c26a914b1222166c7eb418b8016098c217843103fe16ec3f0875b041e071c0c1d1dd111506061d386d319e904d637286df00a903a62ea8061047d002e0058262813f1bf40478fb6806b1124092400b8016229a006c6b300a9002e01a8719001a027c00580e90ad615a449e88e3127103a644c888f11c61594449400b813e17c42f780e911322234447856511261b8c01088830b82000436c8753001503a62b58310813f158c38e85dd013e22344988569124e02fc2e988c3245207ac47d409f813e433444c409f8ad2247c47189168033105c00c400d813e00d438c800d026a1afc0748489085610bc7ef862b0b5a031c0c0818b109e1f4424e84990cee136c0c1418b8e3a23ac4744181886210bc10085c104dd04d600684890ac610c421780e91fbe18ac0c685ad182e14b4063871d124e0aec49885bb0f961f8422682010106230a074c93d086e0c4204fc0350e3213fc38e8181123e10c421785d3084210dc37188c30402170439087690e2e3eec47d400d826a1c7404f400b801a002c2018194813f060404f842101d2170447188c281d310842e9842b086210bc47189251246230c2db91250402241c3f086e30d8a1f8c28c816d21ee3e0a04fc1810ac624dc49885b701f23f0c87f80e902fe027c1d59225005906060c084371282159449e41358c561c7409a892283073f7c11085ad10ce060c45b4189844216b40c1c3bd077603ac0708182826b137c09a411d87ae03cc2db80f902fe04720c0c9270aca249204bc18b0302485c05d81b3012e07ca020c041248206240bf82c4832b06a40e240bf8baa237c27985b5040e06546d68f830a52087c36783bb0786113c28d823b017e) (ReplayFast.packedGroup 6 0xe1c38c84b309f210bc0d880d906f200341c38963095a25ba06cc00d13162a8c527840f0baa0fd406c839f208e17ec5aa8b3915d205dc36281e902dd06c638c84b3036223144d241b18e3212cc006820f0782252c3a6880b085e06c42fd8430836312cc00687191316083c1e08575036113e638c84b3001a26944778b42896713e438c84b3070d12fe7e683c723aa12fa17ac95701b60bd2280c3ed0cee255c06d875b0ec2393c3d28789239d13ee4f6837d137d13e6264838711c61c64266813289ef0fd47a385e9156e2a5486d84eb8672410a271c87310ca382c56a44cd9f36238c56144c989821a1c2ac44bf8bd212fa263c4d52281131626a84328983170429044bf87ea03c42d190f122a912f62b58058826713a409944b9895a26c45a888c514fd12ce4718bb28267064c2838132895b0fd420785d51b2603646eb9053095906c66b285bd022606c2256c39f0476415c10e44a381ae28a224ec7d702c9126e3eb820108fe132c22a855709da1f8224bc68118d90c567888f03062a3cc2247c10b1b25122e24580d501ae290a245c54b12b10f06415896301b6262a151c4d90781013e02782a2818b198c062416589aa0592242c1a1091d0f4e2ff83d289070eb47e44481801a0a92076c07101d9028e09680a283bf077c2b843878e3a0e1a217c4d9085d116e22d8648870f0e1c26a8ba4870f1c745b2871d070d118e1b183a50ded10c62de85de870f0e1c218843f0856078c5d64431870e10c42e986e30c922ae42e08fbb094a3e3440485df0ad60684347848f177d116e0d0868f091d112e4ab8b4a88632724508843103c62862218c5d313921b8c252442d9f762ae21aec35d14d10e1e38e8021033d072638c8bca832713a435440618baa07240c980eb01c20b140308238832717540e4819305f60184162838683270fe40c9821c87931d243a587cd101e126c2c585de878313544d343879f260f1c22587be86c71af4368805486130fa478f42d791a211e2147d099051d058e01c816307810ace23190488547264c08a896e80471c644bf400d801a008c14dc719134909960248047070e0992006d0ab001909f62e9800684cf419c21641e98eae148c3f2880d0b12177a0e9c83d05aa0af414188391826039c1b0807a838338841518e9e83631f7c3b041658b7a4782017c2d5050600bc07383610cb5028e01c80a302c719bc47040fba3560b32074c2c922a63f8a011c00d23d215e4011405982c63d3c7b3829b1ef9008e0068023084d013e0888113155d008e00683f311c60e8c1d483ab19fe01640118425078e013c372845b0dea15743298e491a721a74251404f832e1a8418483050d36013c2fb8270804713cc1f988e304121754207802304fa065c07d4023804600547fa80e880b3003412283ab07520e8c1f9805911c6176424581e90b7208242ea840f02ca14fc35080fb0d3619a424141658cfa1a04046807b02ca1bd438186b50b560f6416b848681f714fc350869b06c617dc07d41978cfa023404986f4830f0b541f991ef1f7904fe0e08e231c62074c71a4059801a47a400682450af247747a388e307e614cc0938187032e0e8c0f68491027e06c437e83c707fe34bc67f84d3011a0c2402c80c708d20f2424284ad04ce11c42b585c10566177a1e4c30b079210f41a088b4830f0034213800d1e8e049c122857923ba238c1d48cff03d216d444f84310946061c23c84630876134c24084970116376a24bd13308c21274448810f0ed21db43e687330e322c5423f84cf1b86125a230c7191529061e44f85b509e615e422e845b08c2149c2948093030e00b2251c8b308b604ca218c4f30af244b405b80770aba023437784310d5107a62bc8cff024e14cc245805903d204cc269846908de128c24284ad04ce11c42e080a70e322d8a256c341095a3de47ba8f671efa40d484287c4895b15ac2ed822b1579128e18583c90682044c73c8eab1d4e3a947548e9d21de423c81a41338d4e001434d40598266134c2408485011601642518bc71c89128e2b5811304cd12161b6856b090a127638c8af2890b44cc2ef88090fae097c548902715291206185805902260f22099c6a9025e04cc23e44718e322aba12fc5c104be22421a6cf8706990f2638c89f886171c644ee42678e322dfa016c2d9005a1214062c02d01ce03120b2c4f90d76330402a40fb826a419c660400d801a12741fb86bd083611c438085d303421b8c19b848109461a0c7c483c5078e0f2424782670da21eac18580fb02c91276006849d0836174c91481a1004212042478f890e3a265c4c7896d1352257c24fc8271e31127600684718836174c91480210dc61c744d3898f12da1354252437386e6405a215c71917890c4e38c8b96801b003410cc71d033f1c645d640a782ee15ac18985de801b1c742e992290042003426f84d9093100360d086490d1e123c19b83c9078e0eec2e992290042049c38e84930dc6176426c80a70b723a3c34e857906120c1437a8f170c5a0032053c1a10c920cdc1e483c707761b8c01085d32452067c23880a6833f1a3c24786e30ba61c0402a84f9024e124c21580011d1e121c34e8d2f0b5615e41848e931d1a127410c815f1ced029e0d086490d1e123c19b83c70776174c01086e3033e1a042bc80a7060a1bd483b825d22850e3e1d2813e82cb)) (q (ReplayFast.packedGroup 6 0x28545d485bb093a10ba0d2c0010046042434780bf0fba060c02b9093221a121c0d280810dae175c10487010bb214340d885bb0ad20b9440487ed0a9213b42d585b909d2113461a41b194ee0df45a3405780ae119a0a7c3ef0cee0b4c17a41338fba042436e8f4703061a4c416841707e6361c7ce807b0de204cc32f8457210e0aca099cdd71a6a0aca094c3f31b0d015e7a380bf0fba042434785d7082e1c042ec910f2126109c236845700ae1df437785b901021bc4226852c804702fc011814f054a15a42dd800102661cf415186d70bbe20247c687ed072204a476b88050afa26a45a68ac6826702fc011814f02660a920a7c001004606c41fa80bf054a03742b485bb024e053c0ea81bd12d6098c2b485bb10121f5c0f48aa483ab053c0ea41e9886a044c3438e830b3a1bc46c341d589aa15a42dd85df0f4620242038f8d169a26320a7c1a70ad216ec2089047154a2a344b584d50816053a0d8c52f2156041405f82a50ad206c40de8ed71cb207a40ea84a312d507a616d873c83ab049c0f5848a836315a42dd81a7145a13145584023817e000401190cd1752048c8668132830b024c2a04023817e0004011852f037a2ea409485691dae04b40c2830f0d2e1cf476d86f10dda3b3c7688edd1db20adc31a861506a640a432b41858002008c29780bf175204ce2b485bb09aa10b42ef402380460002094c1a71571008e05f8023024613542b485bb0bbe20244058f8d0e9a142c2b485bb1f762d742198a508047008c091c6970ab1008e26a847f0046158c094812316d104a6247876109d215640c987d10d2619bc8e18c5682473eec3b4874d0491038e26a8122807f0ce46d940238b7a13340c285de8003008c0008f47033d00060948023033e475405f823121621c640de856907ea03747e685e9084e0ffc86d83930266069c7678ed70fd63b3437886f3007e000476c8edd0c6e18541b780e2826711c427b8aa2804704a405f81d50046490c0f44023881e02fc09982a50b7615a438c83c103620fc41019047004506c62b485bb09c606c452784db0706177a011c023129606c45278a410cee136c1e840238ec21d343c4880b0bbe136c4c5899300460fb433b922e8267103c2f48425077e050c09941d5825202fc0ea90b103d312e4115825912ae15a426341d5817e1c64858824d03aa080c1d181ed078a0ffc0f48aa3146a2abc33b80db05a6393c35f821283d315a40d381e8849b2d641be8a8484270fac1f88389071609340b682130ec21e2417b45078d8a40ba094c71902523e6c5d6415387f603c40a944e389c6136c14d44e38ad216ec2ef843310160fbc6178998885f20241724129817e176438c84e302522eb41fd91d1017e12fc858842f0ad2177c4048f8d0a362b0a094cbcf097e04a2271c71921622eec38c84e3175a080c0eac56909aa07542ef44e38ad21c6427182f316ea069c20381e889c715a417283f31012202c7c6874d0a3628d428381ed07460f14271451b9c66201a289c3fb01e2144a28cc69300a90e861d08cc68a2b175c20b8c3b221d119e4168c5e829f022c0a741bb8376119a0c2c80910163e343a681848a27424c887845700ae0872286c0830d02064a216c8091f1a10b45b2450b945a2a7455841859f76123a0a9cd5111ca08742c78185058a054a0eac80b0e9a07545384507946a2a7455b4505876e0dc227dd24f07a913365af843314a9123e5188a9d1565054e11c810702a5050e08d8de31001036638c8a1e817f036405f871924622eca05fc0d9028602fc91885d5049610ba1e8c3c9181502fe06c9231017e0f441c3c719070d0f4605f83d101b2050c7a3800d24621c6427d416f8e32254a05fc0d9028648c40b783d10836003425c8719070616f42ef856b0ac6123c918871d017e2f2a1c1c3831015123e06b810510b2123a0b7c3d1028603642668719246200347a383c104060df44b18a6708fe19dc882816f0d7e1b145208a83075215d437f44cd81b20f440069231095b1c645a1448f86fa29ea1e8c1430baa092c06c419789d202cc0ad414381b248c40a18719032e0e1e38e8a18832f03642068fcd137e47a44f680db12ae1d843e889ed0cee2f9a0a1c0d92462050c25682f2828703649188197095a123c26680d7001a1c64282814308060f420a1c0d709b617041c381110e921da4405822d0286072c2ef450589f248fc3b087d105b913e638e822a899b003425cc7190e3a2d2a259c6951c0112b60cb80d9091e003406e8105084e0ea438c83c11cbe2d0c1a38b08891f065c14d442f8e3210ba225c0d7148d065e06c9231032d10fe34a86a6832f065c10c438788fe170410088490f9a2d2c33b88eb0e4247f435f84ed0876141428681c885e71c7421f422b8e3229ea107c44b14f5065e06c840d1f9a065a0f4c4d50f45065e06c871911c629c438c88e3032e07a41be8aa283d31c64266819791c6065c1be8b42832f170410188e303d213542ef85630ad62edc2ac81930d2a065a0f4c80b0e9a075654e8b8e83631c644b140d9870e238c06c871916d905be06b834718161cd417940d9870e238c259800d0e320e1c06c8a1f085e05bc25c8ad082df26c40068b51067a089c2e088dd04be147411580c703aa021458a812707520dda06cc4b3001a1c641c384f9085e036421e89ed12a61754247810281b3) (ReplayFast.packedGroup 6 0x256a0c7c3d509f902ae0c780ab03f5121e2438c9086a70e9c1a94525a3ba1052198c331059514865a28565168d147e34b86a4888313a4220451b978215945df41e783ce424a286cf6b1c960a9c7bf4415882a084c1b2806d04061c74502450b8e3a2722281ca07136e255c4f041c98e3a072220ac36500da105438e836500da080c0cf4415882a1a5c39e8c9f0dc2017c34f42df85be1e52280c32d064a34840ac44f791362c2203fc07f0bbd13761b2820300d913262be8dee88eb11242708474897713a40ac449788f611f429887231c790ae62b2856914110ad615a82b91e41118e26f843f00be3eda21ac049231103f626c80fc80eb01d405b42ad9e1e0ab47954335984e08ca18ac71914490be638c8a0e84570cd44a3420f8e322b0a036d1d50e3a01b20f1c565141101b650280170022000438e8ab903c615a40d38533080e1e8c26981bd0afa01b20f1cab90ad2101c0d387a3174e201c3b587310ed2069c10085bb09de1edc25d8720838302140e041a9867212c20c8c33d20c5005e8ea8016831710243468434812f0cf417c40178002004400b80970e3a2b245e084c90549025e00b801100021c740c880bf0af6137491e82f30402083c04b818b045607240f181a91a66130423f8fbb0d0e1da43a68721062a140c432420f801a106c47784b883231c74107418b874e1b4c0c880b109d2062c62785551a85083e05f857b09ba10aa0f1c1e31f7642841074017802e09ba220c587016237f437e844103ed005e27b80110e3a067c23183f70902476c07a8497002d03ee07d86a688c71af437181a10c92017c343868f08c62cec258871309ca1aa227bc00109db1c7455c44e38af2137637181a10c921a3c1b186f4898f0e9c0d084c70c921a3c1b144cd8af648ca263c57b0df1025e2bd809684db15a4136401180222d72136c165169900468ea801083d711243368fbf213905963b3842e80ff1f6c91f4001800201fc1cf8b5c80ff0004008c71d16c90006136807f00220004887810b0bae07ac86681a321561a1c1eb8133136a277c4ff867701b6059482d8be687af175c27281a30d261c940f940018e3a07ac000807f08720042000c9fd00022e42163c4e507ad09b68ee82c680ff07ac2638f9b0bd209b414e807f2025131e0f5871d062500460f5871d00223e6c5c342c783d60a5e38e8b8680230a5c00881eb0e3a47744cb4297802207ac38e829700220d5400881eb0e3a2cbc189829506f22e4214bd1dd165e231452e401188ce004209ec297225634da008c71d03d60c4c7cd801080070b1c001906880231c740f58313098e0ea403f813d053a0044135829888bf1c645014011802a00446eb845f21f50a7638c8afe827b34d473990fb053a04f2263c1eb0e3a109c18944c38e32299a251c7191671027e2bc809e83d7128c0f583a701061b4467a41eb89461c74261852f140a00840f5843902651316404842e886b0cf40899063086a1e4217cc08b05f1130e23384a283f302c42c38dfd03f2110437e44b784ea153c58042f989b2044c17c842e89471c7438c839f17590f5e07983d70032011c0ad449d87fa0e22247ca630aca2982238c4e908e1031609d88e506ce05fc2c980c48917139407a9237050111c60588dfc88731394041867f0d5102967cc921701d6038405243cf82da120a130c3a504c223c214ad0930356443c21085d70e0208242db8295079e030c2d584390bf2020a21ac7d3085d10c62bc8f10885f136421842e389ca0b8a140c4e501ea1a0c14088da885b100c2a1438984121c0420b81090fba443c1c490928817139407981568467101c11943f189ca03cc91b43eb89d2384a1efc4e91bf9050e2078425077e050a1e8c3f521b50f0627290ea84db09b47d083919f5e1a821c5cf49225646ec69b436fa0e20dba178c3e910920bc20b5c3bd02d50e2616f8ea087070e0c55042d995420e0c55a401f92e6007c75b81cb1c49005e1e382d9002d0b1632380548473115c83640a5812216442c7823b04720f1408c82c5014a05aa1a2c39509b90cee1a2833b15e1071e2e581c68707093c549436f91a23ebc25b43118ede418a17dc5671add0bde23f82f6835f093c58341a5834a3eea062c0f1058a0bec0d780c484970f84125427984ee09e418843538162161c8944335822604444e1431f86f2279a17bc5c324550bd68138793063d0b9634b873d0dc2178216dcfbb13dd0ade16985008567274c1ca89fa84c71a0435442598d8a130a0ecc1d91e3109368358a0c84973c641ca875c830f413419a90a7030d054e0308152842707a4000871d174907a60ea90cd0265058615185de82671c740008ba503d20754109800102c202fc4168133133a29ac5b388c516790586109839f0426075484984110bae3e6c6aa8001017e17a485c845702c209ac5d785690bd2175c12584111aaa1f742b084270de2404c7618a3d02e62be2124c3990045084e0ea841103da02fc00081d5175e15a42dd8b8914d62aec21981f109a6199c5b3402380462a720f5c701082e175c28990931aaa443c88684570f060b7c08441e98a5e07560008719176506c61cb83dd083906967c783df0802228a000c71d0001015e2638956804705cc39640018002008c23380010046015c05f81090d1e1a1c2eb84170e02424c8868487034a443c3be810b0b6a)))) (q (q (q (ReplayFast.packedGroup 6 0xa540f681f305c61b74001859d0d0e2da45828b3f05a60ce418e8abe817702ec00b90cd0266005c4718035141502ee8ee80178e3a067c0918035002e0a5c05d80f3017e008432484e50d1e121438e8ab916ca3eec3b48849174e3d0418040f3806a09ba05dc035002e0a5c38e80bb01e600d45d48649066e1a1c34783ff090a05fc07a8ab916ca04547dd87690eda1d343c781a905a612c41908339096d06a65248f19168905fe01a80f301762ea4324868f090a1a1c2de86e30ba615ec55c817f14e62dbc24f8bbe82ff1354260849b14a61d6c24b40bb8e3a00d405d877507760cdc5d440bb8e0206a42bd85d30dc6192419b817f08ca1a3c1dd8d610416088c22e80ba835300d45d4417f866e0eec0d681b3017608740f0817c81e700d4010826e80af159402b405d8b7604540bf4035806a477426e803523ba017407981f105c606a20f8c4e9006a17a413d8249006a07c40a180f3056e096454e83990eb6083c5848f8d05610ade12c856900460a660d3820e84f701740798254849300d48ee80f305f107e638c8a4f067229620f8c1f901e600d48ee805d00060be4107824904e60a740f88aea84e71c645204249834e15a412a824904b31c645c742558e3229c2001c3a90d521a9c001864b039108e638c89ec83f303cc01a91dd00ba122c2f4828903520a0480981eb8e322c220d4c13305f103ce07990ab006903ce09180350bd213a407985d90a6600d41e9841123ba017411c8255050207ac0fc81a915d607c457a41a9834e15a41e981f30dba16743438249002206a459641f9951a15a454c8ab1154a093c19c83991d5a0e2c7a7835703f107ae4e382db0ed21d3442489fb07de21944a58f1902da031c0f58a0884ab04cc12a844f0b7614cc2ef85630326315c002898684ab202c3a685028473104438091dd0bae1f74084808307ae443c849842708da08e437786a9113a1df43138fca81e700d48ee805d04b2095417180f284b3477414a80f284ab00d42f4803500ba0f4c8ee8533051603cc1eb8281037a26dc5168a5b034e28e412a824f148d09567718ee105423b920fcc6f313a207ca0e4c8f100060da43c082728307113462b41558e3209ea092c719137d03ce09989b6806b1c740cf803500ba049438e84150b7603cc272829505c60c245348a050ad2069c0aa81830022101c89d8fbb022a05b43b488490afa0a1c0f5814b1d21060e0f88b6482ab069c2dd815500222e4c20382ba82ab2a740f8875f16e21f9c28340f3826626e4079812313e103ce2ec841513fa03cc5088201080e0adc09589e281e714cc30180f31425049638e805d006a0494036815505c60ff455c82e30711055602e803502662812092c82d052a084c28540f389de0962055c1830fb900d638e80ab01ea017414a80f30162161c01a83df024a3f3c2a7872316020d742ee81550b76177c2b2829916190556404880b1f1a1d347dd815481eb0a5407a40f380ba02ac14a80f282ff1e5c29a848c8157048c055812b02fd038e2dd8ba501c62d920bfc71d00ba02ac0ab81810b0216ec27480b102fa11f41d688d102fe17742898ef082ff177c1ae84d51615055e405874d02fd02ae29980ab09d202c42c383df0ab211f41318fa51e95055624b8a5281571c7402e84e90162161c1ef847d1f9e45e42a78155074e1244055845282ab14cc0ab8e3d0aca146c53a81551725055e51d8af71616055659d91cd174d03ce0798ab8825713a42ac826302a903ce000805b06ca127203bc6930d4d017638e812b00ee055c90783870ad21384907805d039201b418982e309720e1c07985d9032e0a041028399049e3bb477986f3095d055e03b81d505f204ae8ee80770bb204ac41883f1224a3e240e48281040a15941ae412ba3ba01dc27085d906a613a405885871c2637f40958fdf031a23447e7848305320812095d1dd0bb207248bc856524120954102407787d613840fc82c700ba1394079841f02ae102c095405d89ca03cc14384490afa3f5c23a807700ba43722a3c6e11b05144e59d8b01049e2e1a1f5c71d03f2084c8668a0483f31c74866853301620d4c27483df03f20fac86883ad1dde0a6458044e18246138217bc201174a0bdc5d344e18e3a03740cf427b84f6293a0a1c5e90285102e07984e5081601c40ad449984c6020a245c11921f601cc0ac444f89aa281a07ac4e101e9055600286930102061207ac0b101ea1a0c1ef81550d4601f47a58533002e122a220c3a702fb33d405883eb02fa1102134c44f17590246078867909d2056a02dc083221e424c08c81170d0206ac048805b04d104f6149813c8783100c20e40c5818a144a140c281078107a60e181e881fb03f412642138386084a1e9c5f507a50cae0088b6080db0d94036401786ca005a0eac1c303a904ce0e18132851f0f34147402f865600ba1e1c12d0931074e1fd81d28417082c1e145458e8a26c22a1c8d1237a4724623452989b214a216bc2d7059d150646888ff1f5e41c42d04531973a093c58d45058726109a1aed209016213a41ae42ef8a0a0bba294c4df1de1125e0088f1916e10d762c38496852b1394333427b94ce093c520425590c238f20bfc35d174905ae79e8082806b1604058803481f3047414a80f902d606ac12a809082d7104c13d823b02fe00cc2cc816a89fb13644b141fb89b2) (ReplayFast.packedGroup 6 0x1bfc3168080819b034400681290006049c47182a50026104469680cd164613640888a5115d60d1c41940cd8252033419e834115bd03362de88af1f1a20243b6878f0ed21e140878407040204a41b280e307ca0cc447782d303220c6c343863f0486068c81682f10b1e166c1ad86610cea28e45358317049e00fc26c842f06de1cec067851d019a3a62071c8af1f1a2024087840709b2206c217851d018e1594042805d01c6070426f8b3c81c72b941438ae281a3004c0068129154a2a644628a2c812f025c5524013801a0fd420883d3208e004c2da80d10e7a1a5c91490390dba1a842cc82e50de213ea068c00d086e238c1fa80130b7a000c1528411208e034407180e5154a09b44f740e5812e09b426c89e1067a14740428286812f271c2b48a99012e2a32071c21313de281c1bc89e081a3000c00688e30b7a0a9421b82450426029c4f78213138e017450340a7842603f42ef88091f1a0b6c4e34013801a238c2de8003054a10dc1e9801307421cf434b86dd0d42199c02f84d30426029c0f185de814f084c40587cd140e0b744f040138006003447182a5086e004c05385690aca27d2053c00d11c6000c152842f1012202c7c687e5014e09b416d40a79386141c55440138026003447185bd00060a9420883f5208e10dc06885b70572136412f85df1016203c3f2874b157a13bc053833d11a6031c112816d0d8a145a053c9c1014e2a22068c2a5042603f411580d104be159418f8a1a81a3272c08189c08027000c00688e3086e091410989ef054a084c07e89c703c6097a006c0130006119c001871d13361c740018013001a48c40718ab8801b000c093871d0926004c26c83c301a2038c0068e8916760cf45b240e3854a09b450240d18a16137c109401386ca004c068809d875a13341d08699013a3f4c2c380b505ad034600983ad099a034440883ad01c6079c16640e38106401c1b2837a81a31c745b28013016a0eb438e80d10ac61bf43708f870dfe000c15285650bba038c07289a900ba0a1c4d340e58006004c38e80d10bba0a942b283ad0ac61bfc7c386fd0dc202d407186bf0b760d9445787691092405c337805d070a0d340778bbe81c725b4563849301260a1c3478ac502060dfc54d40d180060a945b283ad0386161c05a8003052616ec37f86bf01a2266c2dd8165115d0346093896d092613642ef8eaf1d62387c404880b101e137c3eb8849158a405c24687df01a219cc83f40138006004c006923100421924371857b04fa1a1c001897106ca038c072871d15da12c457040e38dea4724809401380261c74071808301df17d426f85871959038e63e8003024e03cc24984d909be3a3a009c01307d2000c15285bb01c620b408480ab0d0e03bc2b185650e3a04cc0908a6907022e92090c083082e175c09089a88267020c20b85d716e204860b5844d215e11e2077c3e900061c7415185df10161d3453484a101e5038e07180ef07421c745348ba506fa2cea077c5dd000603bc38e83e916ca266c2038a6919ca2e92077c00312d21c745178ac512da035424982ae81c7000c2dd80e307421c740ab816081c7038c276403587ba0e542844013840e000c152870106ca00d42ee856501de20b404185d70212105c408823b0bf214546348ca71dfe004c2d683d907f625c41358f0f20261a744238ae481df15942ee856301de0e84914859901e61c745d28ba7167641d406b847f0d7e4412077c5650bba13b4079871d174a2c045b28ba7068222d40c685b5018e23bc11283fb167501761008fbb0eda1dc4399805c806b000c01a882d074203bc27680f302421c7459d834716010486079871d174a2cec33b80d702220f240a240f589da1c7417b4035800600d4077c71d054500d60018035054a03d407780e38e3a038a07ac4ed04be03ce001871d133503be38e8aa681cb1c745474035840e070c38083650106175c3ee8417015608ec2fc851518d2329c88781ab1dfe004c06185ad24260f642d583fb043625c41358eeb1d7a00d41b540bba0e246f410f40b98d32063c1e54035a25a22747be8e451ef212a47a7401788da16aa001c0170bd2005c01a91dd017e000c20a80b905c6128c00b803523ba02fc27284150502000c05c829d017617742138393241e130c22f80e5024244c2072c003006a005c8ee80bf241e105414080b901ca117c261816d02ea15cc38c853081cb105422f84c301ea3bcc0ba85750e322e7205dc2ad1de102e600b803523ba02fc9078003017609cc1858173082a0a042728133017217742b580f312fa0db42248f248173005c2138393006a477405f920f000602ec139830b153a1d7c291875b1f1a05cc27281dd010a05640ad810b01ca03bc05c84f708c103ce01a801723ba02fc90784e5082a0a0400180bb04e60c2c0b981331d823c3c0ce82e905ce13cc2ba85b31e5a398c33d808f095603bc293906d1af6024a05dc0bb002e477420a8035017e0a04272920f01e60e6454e817302431d7c291841502fe06742ba813302421774156412183ba02140904133882a04ca0bfceb91d823af415585dd03b904ce77885dd01eb3bcc75c8575033903ce00b91dd00060be205dc035002e477405f84e5082a0a0490782e300060554775901303f2103428086a6806b000c01a82308007005c05d841111c600d41e984e507ae)) (q (ReplayFast.packedGroup 6 0x13e0008715134500ae8358029a3ba0042005c001001500460008baa801706bc5a0400385aa061a000c00b0e3a000400180291571002e0148218800700a410c802b09b2002c1d080030052013c0158415098e0a940c0801100ae1c74290809f0a35015e2e082270052177c07a88088023002c914859b0e7a1b7434c8697009e1054263805f01de02e2005c02b09b2002c008871d0056000c014804f082a131c152818104be15945d3404f8e3a00a40058b868077080419a402b81e600a6292802900160962014c0290056368406e806c805300040058029009e015c4e2803b152d015e00188e3054a015c02780290016016402e83a1002101760058029009e015c00188e3054a016400085bd061e091410980a700ba27fa02cc26d13bd015e02780290016000c4a6803b130500a6000800b156200a4027802b07ea1044005800311c60f4c82382a500ae004439e86970cce1b742f084d307aa1a8433f8213013e27fa02bc029009e002c4778057042627fa02bc02b07ea104482382e1067a032c34381a30b1e03242ce86dd000600041878127021e0f4c02f80571bce237202bc05f05d9013e21b802b805200040058003005642ac20a804f13be2a5c471826d0549013e001802b00021054014800b11c617a415285bd04a6004402b800b00060cc40878407136a07ec1548a36805714bc00188e3054a00042088f91075600a4005804f002200ac5228a9707de13642038ce504be2cc42b28065166500ae005804f002200a4000802b00af2314515402b8016000c027801111c60a94014802b00ad013e208804e80af22441988f8d091e1312015c00311c60a941d580290822002c0158011009f027418c83bf05c900ae19888ef00ca297a000c00b105a0002014c00b000614bc4ca400d99962eb2005c00b043217a4014840d00160d9400191dd001a081c1fa802b054a120405f85b7019215e426f84630d4e1c0c36f86f50d6a0f6419281eb00b2177464a402ba3ba00347a380d1001600ac0ab400da3ba00a4006800b06ca000c0688057054a120405f857909be118c7db90eb0d4e10fc36f866f00fe1bd435f804f04e6049425e808e809f0f9c6ae804e811f1c645414057805210347c885bb23ba0034005808f03aa0364092831500ae08e2047c00b06ca000c26f90eb011e0554778871909f9023e01484df087e1a9c1b290eb0a66034400691dd00061764027874d101601fc0478611085d023e26c8c9480ff0cb468e883b01fe04ba027c00b0e32040a006c00d00160862006c02901ba0032015c26d041d003638e800b000600ac240804f083613e403f800d070d01fe0058003083612042dd802905aa1604122842b09b622fc06a875b0ec21f5c3e8847f17ce1ed43ef866f0876042c08886a105e61a1c34886950826132c0498185065e11541ce8cf4809f47a4014402b809e00a4001802b054a01fc05f84630d9237d203fc00b04aa00a400182a500fe1c64001800b011e2d0c91f87610fa20b745d9408f9362262c33b80fc80ff15dc1d586ff0dfa3e1c367808f00c500ae00585bb23ba033c0ea80d901c6049411c84db117e07fc03f875b0eca1f5c3a2847f0cde163435085350055033e01485330519027e06b86770b760b7442d81110f961f347c6880b045a14dc2ef406589be0392014c71d0052013e005819e807f1bfc37e81791a2a343c86587f103ed00a6005802903aa477417c4029807e00a4099403f9f1204a2014c00b095a00a41d48003007e027c152403f81a20cf409491dd1e8e14cc0de81570ad2062c0058003024e013c14c8e7e805304a47a3836502520fd42db80c901a2002c001803f054a477401482390e322a8c57485c1047d00a6068800b067a0194067802908c1033e127852880cb002c58480d123ba002c001824f02ae022c7158d3b09be15e4778804f0bba3a6a01fc71901a204a41b283f50b6e032400591dd007e15a40328aa302422ba2032c00b01a214cc0018b09049e022c7158d3b09be0192064d071237a089201fc00b087a08e4185889704020b2c203810f07ca0cf4169824f0ed21db4065878507720bc43c7803f06b20d6c330867506360324067827882af002c17c41298016095409481338e32002c5b6412981a2091400588c5095904860d382cb1c0e076a081d23f1e322d5207ec98b0a8a258a072c57d08920a4437e40e3800605ba068c00b00060a6a066d0b721e500ce10483fb1aaa0d9c0198266801b136400640cb9122043c2038310812f3e1410b400d8ad216ec219400b801600340018013a3ba119a005c00d0822091c001800d0026104404b8f9112d626342f489751f761db43c787690e9a0454203820110d626144ae82d30672252c10a902d09620bc418d80cb06b61a2c344867504ee002a04bc003001a049c47182a5002610441fa8437208e06f404b896b131a3eec08a87690fca25d41b2894f130a141c0f481a70732093c4cf8e810a8239f204bc94f007709140f44013801a0f4c20880130d2e426c1df85e90bc1004e001800d11c60a9400980cd037a025c00680032156049c068803b13dd03460878e7b034e26dc19889e0812f003400180cd2156238c15280d10752025a066c00d0b7a0f4c0098365075604a406880cd03921aa447886a109a61a3c071856304be177c405874d14a248fc59140e38dfa) (ReplayFast.packedGroup 6 0x5ee33e868f0d4903161d78e30803303c4062846b00320c1a0bac17507360e640e0417582fe0e5c0c74165800206b40ec817b03fd0006000817502c9003614e839707ba07542018227083204b438d82a9036210b43d682a51f1a48c400642a983aa106406883a1019d0a76047803283ab089c20c812d011e049c088829d03aa3a2214ec403053a0a8e1a18058853b33440d8429b8b861e5a14cc47f0f4e23aa14bd1ef015d054e03d806280f33c647d5830080c30fe4146815300c2082414a87012126443c20b80790212115c88682de852b0344008429187c60fb40d2428d811e015a03cd09300f2443a092c12f06820492143c28703820f840b2428787ba0f9c0bc410385ea040a005c00b006509ee0888113043907ae0f581db094a0caa137c0b50261036e09680da80cb0194813805884db14e44084229822603f20acc11300b10466089810e819f00441a4806c8113033c04440e9820a397c06dc27b01b606a2059c4e90166065c0ac86a70d52046c08c860901d1033606683d8843738bc1368ebc81a705cc0698ebd064e397a108c08f117e07020b0c47f045101fe13590710092056a004c21b025a00ac004818f038205946448403080a10040f581b3105a0caa004c07f025a00ac10d821104de04bc12783491b6e04b4015821b042209bc097824f07ca1e1c3c280090f3e1ebc0b0828706e20ecc4314287825e093c24482e1025a041406b828680ff04b4015821b042209bc097824f069201fa004c12d0056086c108826f025e093c1a4848905c2041406b8581001239a2143c5110a1e161c73587231ce909be1a48cdf11521d841da87890e550846170812d0056086c06b80cb011205e4108817b03f6150c096802b01ae0b84065808909120414734421187ca09bc108421b811e09120abc18d06560e5408740db850e086c06d8156850f035c069816a85030e5c019427d84fa043c204810284fb101420080fc83ab0cac1a181c082eb05d40ea427b81aa112a133c33d04cd092e0738033049603ba09dc12f01aa04aa00cc019027509e60ec8395032909de159906f13f9014e118810f080e07a200cc053003109ce835806c84df1d843af87890f3e0bba136ce731e01099e1a0818a84bf044c0c64259807e0eba12ac6270d51094e1de8d3c82df05e438d816e84a31b7436586f680eb0b0403a400180023ec2126c00106750926000824c848f000447a42458002342a121c001146508fe0008f8a8473000467d42318002167a116c00118b508ae0008bb8844700044f5421f80022caa10ec0011559086e00089ae8433000438f4213800215b2107c00117b5082e0008bb08403000456941ff8002288a0fdc001179107e60008b7c83ef00045ab41f180022f320f5c001156907a60008aca83cf000450b41e380022f0a0f0c001166d076e0008b9883b3000450041d580022e6a0e4c001173d07060008b94836700045d141af800228320d6c001137906ae0008aa0835300045a741a580022d220cfc00116a5065600089da8323000458e418f80022bf20c6c00115e1062e0008ae6830f0004549417f80022c3a0bcc00114f105be0008a8682d7000453e4165800229920b0c0011501055e000896082ab0004590413380022c62097c001147d04ae0008b12825300045bd41258002295a090c0011701043e0008b72820700045e840ff80022f6207ec001170903ee0008b5a81f31a0480440bd817a052c7cf40f58e061c1402a40e587c60cfc1cd83c0815f0eec897405b825a00aa025c011007f478c019800123c629bc000805b23c60394057859f0b0200fc0958001168219dc06d804b1c9e2c1c35f809e807f00042c0805d17620a54171803f01e70004079403f80020e4c01f8d0a815f00048f180af176a00045198001239a03e456b8b57074203d207cc4ef00ba17240ec40afa3c602ba07acf19104e2e02057c00117620a5427282e301ea02bc1d692090d5203ec304819481eb00046858ac101e72dac0d28b4080b7039402d849c81df00045da40e7800229ba072d1e301a101f603e8f4a81c700046e940d98002365a068c0011919033e0008c9a801b000400640cb80022d2482e8b94801b003456d40c980020b6205fc001208102260008b49128626aa027c3fb0cc6039c181402b800200ac9118089009d00ae1a7802a80bf093c064402b80022e34015835100bd02e60008b0680bf000401580110e36015c05c80bf177a0004416809d0e7a1a64550896707061b740648acf00be137c28f40c985ba307c6db40bf8002100c032809d1a16438c5a040b98002004438d802b07422ef2053c00119962b0204fc3ad0dfd026e3b4876d10921ccc80b8dc3099d01fe1f486771b1e0edc1b9402b80fe00ac04d922316b9026e8ee809b00fe488c015871b170d026e03f87150b62488c0158b97013601fc38a802b244626641288ab6811f0004044407f800200ac019808900ad00ee2e284ef007500ce0008b8c805700ac0e2800100662daa032c001177900ce0008033191a0192019c00100ae019401583650e0203e42eb8417194e1f742d6803300fe2f4c1bc8b5280ff00041a186c500da0b4c6c78bb080db00045a04065800200ac1aa8baa805741ac015805d80022b0202cc00116d5015e00089a2805741ac0008b6b00560944027d06b0002013c015871b1365))) (q (q (ReplayFast.packedGroup 6 0x95c0218773001e1ecc086892c8063197440f881d1fe61ecc12b8ea51ee600c47b240959e263c2c253865c80d3139c03284e9012a0a34034409589ce0194274805709be0414124828d01290416273806509d2015c08280db1d12046488780d0820b12cc2c383ad1f0e059c0a940bd80ca13a4273805709be0fec1fb80bd00d2041413782fd240d04161fb83fb00ae092404ace2f026206b475e816503a215f404a4069852602d4237847308d202b47858f111e1a3c4c7448069108618e440e8841202a3af422c906d0a763b3a05ec4df09ce0fec1ed829300ca13a402b84d302160414042846f08e611a405e8f0b1e223c3472f81471e2600f430b88430c721d2440f827f10923f1c25a8708820b041418783fb09ce0a4c03284e909be04941d68f131c5e027432e91ab103a215477e4125859a0b3c8d582ff0d4104161fb83fb09ce019427480db1fea375c09286a102120bfc0b78105016a481a092c3fb09d2137c6eb90451fea0fdc03284e70d3a46ac09280b508de04147858f151cbe12540b5412589d2139c03280db07ee0fec16683ad020a04e40b7410580ae09240cc8f810539036e02b80cf824e09ec744409b8502062a032c4e709d2015c04d834300b213a427380570136106403284df0146033c1fd81a101a1026e27384e9051a01940a0805709be134c06d8105041611fc04d805900064454036409b89ce019406d8f4700ba1724274805702220a3401984df0416041404d88ae80073d1c206800307ea10342d281d32071041606d84e709d20a3435f80651e8e139c0a084e900ae00cc36280ef0afa21e405c8341068e0164036840d0005036e273801080cb13a427384df00ae02240a08065013b015c12486a10cde0274233805d001a004204ec16f053a2a743b087d1013a1c6c0ea80fe813b07540f1406589d2139c26f80570112050406d80570112092404e812500ca0a7206dc0570346175c2e990ab048e06f408280db1cb1050627484e700ae05040dd869704e242ac12941bb89a6139c26f84e900ae1a1c10b8267037609c62f48140837706ec0e6c21d0682061a0ddc1bb068204a40e680fc84cf050427484e709be037404e40f781ee3ef20ddc267025503de1fa853f05aa03dc09f830504e206ec2fc908084cf05540e6c47f0399027602b91e90bd2027414e412580ae04a41a085e90255019602b806500ae17a4092406582e621943ad87d700c9085e0a085e90282103c1338424813b036c04e82170ec21f44036834705030b74095426789be13a42738057011209240a0840f03da0a747a3869d07e6041406d809d02e639941398e57237a0baa132c399017107362e381111fd23d620e1c00d0439050627484e700ae00441a180590d2e034209cc69d0fba2044041825d200e1bbc164846f0c6102de38d80fc803b007427382808043022c05c401da0d60084133906b0472007478e4021825a0224151401d803a0924044858709a60504438830d0dfa098c002824a803b04e4269812d03860a9c14780210b0600740a08265016e36a40398e7b039a3a420a0c12d052e25c200ec2a7051e160c0a084d31886007459242a7854e070c2698e61027203b474542a7828238c2151c28d075d00860108299069603ca14ccb0120de2e1a14bc5cf0b0621c4186843f115a1a447ea8f8706c6024c82a428f811208e2080c10505aa0402133d06b0111094e133818d068e087a04eca47068e04ba044d1dd00220a8c00880d1025a0a3404e83a101110116022804904a50a06008834b017109de8428458841f0fbc38488510ec621cc077408d811a1bf20cac17f04ee0652100c1fb040210b4107422b885a08aa13bc191085a061a134c21d085a04820a7c1a503c6053c087424b8d620b1200bd09302121f748878169002d02be1e38f4d015d08c67388e5b0a7639ba058d06b016107961e383bb052d02c60f280b100ad079609681e5075600420f2c3930172015c01581e50696039c06883e1046210743d68f8d2126029a118c231212608fa111c03301ce16cc12580ef07660dd2108ccdf042102260968088807f106401f4035867e00d20f5d13504d105a62a8816883cf0a4c1c541bb878a0a3a017c3fb005d068641681ba81e70e5c57a4021856609dc4ea4007a0d6008407980070342015c09ec05d001a06ba003c0f300ae174c371857b245204f4093827b000e133437a8e931d0e02e41538c8508523862079d23101e504de14081ae822b07641118345032903ce079811508b615ec27186e305c604f432483370dea0eec1e380b11c921a0434e8d2f08f90456010805d00b2008407984e30ba61b8c324833708b60b8c34383bb078e09242e481151f761da43b6874d10921ccc09b81db03d611fc26984d104c6115469790f8826f2a7407780e7060203c40f340f391c6004401084e3026e017401981af072e03ca09bc137027b0eb4266413789c6238c09e857b19fe09140d0824d026e087c0c6832b049e0e2c2bd86e301621bd447f8d68826f068409e857b19fe1b8c37e86f5016223fc09b80b88343238c008413d89c6238c1d780b909c60684145813c84f30044079805c849b093410f833f0315079e33780ae827f0b541f9840d07b101362778298803b04fc00e804d1c4d050e0ba827903cd046e0a191bf0236443c14a41d581aa30da0d6cfc51fc1) (ReplayFast.packedGroup 6 0x3402d8057023601240c480a5008233e400780191e2a00940d4819f03c2087c0fb84ef006a1cdc14d40258cee082a00ccfaf1dd6013c1369012801f063c0958133031606442e186c500990036835805f20d63d1c006801d008e0922006c00d04923d1c00780250032011e0ba8008803303c48388f47008e02141d780191e1100968358056801f003c01289751e8e0ebc15a4025801a03c4030802500c608f2012c00d01e2003c04280eb00c203840128063211900962d88f8301be08d4012406182360182007c00d0492003c078811b008e01861268048808f03c48388f470b6201941d78e31003341cc0798298801f09247a3805700c203144c08298801b41ac7a3801900ae007423380031e1e003438d800e803309247a3811b008e00640ba8049049a0022023c5d10b6246e442587bf0776045c06f8047240101960768151047a42340ef8f8280c705340e7406180c201cc1068d49109501862e8908d047601c41dd8d4c80bf3d1c030404f8e3603ec0aa824f036501267a3811b00920294030404982fe069408783390382032c77580bb239244ac8dd85b50a1a1b140fd4043805600667a380190529009e01380e6807b1a9c03e8476805f17d40c1402d849a043c0d2833902fd009e0b9829c80431564013807d08e1007e7dd8058803708241fe80cc801f135c0f1400d89ae03fa004c3af1e11000e26f800d0492139c274828d00ae00240518419001e019400d8f47003e000c010802d00163baa016cfaf239244ac6ac401f8492015c269827b024e3aac00f808b1c3a11bc23984691a72314c7528ea91d4e39fc74e87c50a7618e40378276803f04ac0c3818d038e0052001cf4700061a7407b401b8012137c006824909ce13a4007806500ae00bc00d80c70276022c1f9828d1f220f1c0f28e2f00920c0a00dc00909d2139c26f8065001e0034017805709a6006c1138f9107fe10342e4827b0a79006e124828d00ae0a7472f8d19003606b47e2801f011604ac097818702e2103c085810104bd007e1248e47029238943a4816502e61f342be816b02c2391400f843b02be06fc23c85551c9900368ee800989d2139c032800f00120044103805709a60a3402d824902ea00b402183fb05aa06840068413075e08fc01e8ebf0f62022c3a581471c86042c690400d80ae0034071404389ce137c274805700ca003c0048011051a016c1248175005a017c02787b109a6010a027c0bf009d017e14682490d2e02fc0ba8391246220b477582a5085a0322027c41d1d7e036420280ff00be06ca021c24900ae1d2c3e8809b0116052406c80d70e3603fa016c4e709d2015c03280cf001e139c274800900ae016c1248021001e139c274828d0012015c02d824902ea019401683af1c8500f61f1841c805b003c27384e90012015c02d824900ca004469a802d02261c6c88780fc805b0a340ba83af1d45002627384df0416139c2748065001e137c016803d009e134c073828d00ae00241c9828701aa1d443b0874d0e961ebc0a2841d0216018c021825e80c7100c1ff823f0d2e20b47ec81aa809f0a3402b84d302fe078c0e08179009e0354021809705aa042c08881e90826178c1978695230608da027c1a50012078a021c28d00ae010c0e08119012d010e146828700ae013c3a58145021609ec03180430f5e1d3410881130251010e021841d1aee055a031d10f04f9013e3b087b10422010e0ed8035025100f627384e9051a003c03282451e1100b627384e9051a003c032824902ea3c2400784e709d20a8a007c4e909ce137c016800f00ca00be0748056805b139c274828d09ce17a400884df09ce13a402b800f0bd2016c1248065005e01b40038057006200b41238220805b20b4116802d10c500be38d83e301b203fc0d982dd072e1f5439b823f083900b63d787cd04160b74036400f8bd2003a00ac65d0432200c411400f89be13a427380bd001e00b400a828d0079005616a811f005e005412d80a901821a7404e403d807a139c27480bd09be058c01682d5001e019480f804318663ff48c2832919fa0f62021c249037238bc7678247039610c201ec02d001e02f403284e909ce02d40568071006200bc81e883905863c22017c2d50826021c41e836106fe01ec221402d89ce00bc0168010805f13a4273806501b604e4084402d89ce0342007c0bd09ce0194274805709be01a402d828d001e00c4016802f01b600f41648275102207ac02783e30e36107402180fd0f5a031c089878d05a1013e0f18103021d00f605e8069001e13a4273806500ae00b401780db04ba020c01e404387c61c6c20e80ff064603f201ece8901a20462017c29300ca0c3c0178f131c5e3bf471d865c805f096c16a82e10526019426f82bd05063bac0278c130d02412c6978094805b015c02d828d00620b34167802d06ee18243508691005d00c609b8010805b015c06d8811002204dc38d82291d45003e27484e700ae0194034828d08de11a400780a1015a11cc05e82931f0e1bf437f803104ba0afc1a684ff0b6a010c06d8083005a1a84304808d044a0a94083823100c6197440f8fc7007a0564752403d8c2e00f4222406382b23aaa016c24b211200b40da819a80870ccc03140319a2a12cc142400f814202b402d82e1052601d41618eeb009e09040ae80311ed23aac7bd8f7700ce)) (q (ReplayFast.packedGroup 6 0x52010c01f000e00340108056803f002c14a401d8036002c002800f0006043c0d281c109d63ebc354401b801e002c102800f001600341488005005a015c00380210016003c00481430329002e8ee81af23aa0014006805700b2006400780330016039c25f83d109d601b2005c005153a002c3ad4019801e02e200ac1f709d60722002c00d00ae064c001866f0cce0a548ee820301ba039c1f781af006600140b982150d7e3572002c003001e199c14a91dd002a06bc004824701ba039c101803304ca008c2b1801b002a003402b80030cce0a5433780390ab210fc013802f000a1bd407a868500d61ae409f40158006199c14a80dd01ce080c8ee866f00321a9c00286950029006600186a700320e4c00d857509fe14cc0018667052a037407383ef0012090c10191dd083219bc33286f5026a108c12a82490a5a11f40b680851e020574432875f0eca148c429803303ba1c2410986c30fea1fdc27888570432171c3cb820a8037000c33382950406477406e816501ce19bc432876510a6007401940198006199c2138294802b1afc049820f03fe01e40ec400f801e106400d800d00ae000c14a8001000e01dc0028093002a006402a801f0de200ba00fc00d00ae003c20c82950006001403b81850001002e7c6800a8033003402b8003001e106414a8005000201dc36e8184802b00a436e86f6801f17a4008400b8012007c02e400980120e7c14a800d00ae002400788df01ce0fbc20b81ef0006046c36981810932001c2a3808308721f74055825504c21aa423b8239005a385c0a7822d083a1ebc3a6886502da0e3429640098012003405980568013002c0158f9b001a015c124800901ce000c08d849904fa00640c7801502fd0066005802b1f36003402b811b0006126413e8249003200240738011067e0054195402b80160024006805702364774025924101720ec490d83bb0bda052c05740198012003402b811b017200648ee804b24820914784921b016217b200cc00d00ae002c00480e70006046c1248f9b093209f400c81f50021002e004800d00ae000c08d802b005a002c025842100fe3bac02780ca8017003402b811b005600b412283af0172002c0f3402b801a015c001807f0236122c14482730056404c0c7402b8172003402b811b09d60162013c46309ea1322012d1ed0d51007618080ee801b003400e8f9b001a17a4018800d00564774012401d801a4774047801d001a04b40d78027005600d41f991d1006e061c0e6808b043500de00e81af053a039c0068035153a1d6c7c683f3084a0ffc625403580560094018c273068e02e2015c5e90019009600e81af004e023c14e80e7025a034c10d808b031500760068f47003a09ec09681270bd2000c7448c4318a63a4c74382a10171007606e800d80220a54015808f004a04b4006801d048a0f8c20e87af0e9a00c4004808301ce119c3678cdf10ca16040b6852d08a2082a018c025003a0f8c015808f048a10743d68f8d014d00ae11f840308020164416805c804b0094015812d08ce0a52015c025027a0042012c00d0b02027c35f86d300b6039c143801b0cde1c244288763079e219200dc0030d5100660d9871b038100560b988650e9a1ebc0d88ebf067e02da006c01101a2005400c800d004a0a340018057000e06bc333812704f6006c744834303850096001801900ae00340448667019d005600c841103da106402b870b2156426c1fa91dd02ca06741398ebd068e0054762401980060006354801900020094128817d00ee07ca012c01900020944014852f004900a633386a7000a0da428c4025801a001c0de8247003208e4768401980020064003800d074e0e8c1d2879d048e004476786670499000600380210001006e0f481fb03e2070408781a70d8a40bc3e482328003000486680310032003409182788003001c006801b035e091c0de80008037001c01f80288033006400d8025072600c40db8238804b003400383a105c600640d7801b0056014c1238025006a07ec1f1833f040100d602e85c9045e3e343d680e5006d0096012800d000e0e841718019035e006c0158053048e03bc01a805c805700ac0874035806a00de0f8803b03c500d629580e70b921fac0bb803501320644223812a806b072422381da804b00341d0801b003206bc1718007037a091c301802501e200ac767833f032e1842015c12103f208742238128804b001c30183e30ac600341d081af037a091c0738ecf00020e3c077861105f60cfc0904001833a0004759401b803206bc1d0800d000e06f41238411219a07b41e985051fde039c0ce800105163adc0eb88291d6a0a7c30840198122477400382e30882012a00bc17b00271464353400d801e119c849910f001a003c02b828d00b602242eb841704121c0441680830fba31a428a8ca702d2030c00d802b01f200442dc8245044602e2007d10f022e1f74849816902121a3c2eb82090e02003c00481090d26046c04182610165003e21c8486801b004c21c8f470bae082438085b9002d0026006800f001201441464009801e00347a38019028600947c48061001100ae38085d70b5500960068019004a3d1c1d74025801a16dc7c480bb1e8e003c02b801d00323c247758175022a032a00cc11d0055003e01b800d801a0714006804300b6003c0308056801f) (ReplayFast.packedGroup 3 0xc00285e7000100162c18001803200042f6800d00ae000c000815b000e00140078861108a11dc23d81fd0d45001e000800d0976015a000c0130012002c007800d00ae000c14a8001000e05ec1318081002a1b247a883cd008a00942d186f704b2004200ac263002d004e004800b001a015c0018295000205ec131808106be004a004c00b052a0054007800b000a00b40068057000600240008007030208e41248291002208ac02e4015801e002c002802d001a015c00180090036007c00380210286092400e83e304d20054468826b225600f421a401587c6002477580c9085a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29719 : (runProg 6 (evenMask 217) (s29719,get4 s29719 0) p29719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  intro h16 h27 h39 h46 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4986,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5984 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6658 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z960 u27 27),Z5173,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1905 109),Z6134,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),Z7057,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z295,Z4403,Z295,Z295⟩,⟨Z1140,(R (R Z5352 u27 27) u91 91),Z1140,Z1140⟩,⟨Z2138,(R (R Z6308 u16 16) u80 80),Z2138,Z2138⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z488,Z4799,Z488,Z488⟩,⟨Z1348,Z5572,Z1348,Z1348⟩,⟨(R u124 Z2284 124),(R (R Z6472 u88 88) u116 116),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z720 u80 80),Z5036,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6020,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6742 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u100 Z177 100),Z4132,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z996,Z5217,Z996,Z996⟩,⟨Z1961,Z6178,Z1961,Z1961⟩,⟨(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),(R Z7101 u116 116),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z347,(R (R Z4512 u27 27) u91 91),Z347,Z347⟩,⟨Z1174,Z5411,Z1174,Z1174⟩,⟨Z2178,(R (R Z6334 u16 16) u80 80),Z2178,Z2178⟩,⟨Z3317,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z510,(R (R Z4843 u27 27) u91 91),Z510,Z510⟩,⟨Z1451,Z5642,Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3857,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5087,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1734 u36 36),Z6060,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2589 49),Z6811,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z5253 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u39 Z1984 39),Z6218,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2952 62),(R (R Z7194 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z372,Z4691,Z372,Z372⟩,⟨Z1207,(R (R Z5449 u27 27) u91 91),Z1207,Z1207⟩,⟨Z2206,Z6394,Z2206,Z2206⟩,⟨Z3359,Z7492,Z3359,Z3359⟩⟩,⟨⟨(R Z563 u91 91),Z4922,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1487 93),Z5719,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z6560,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3986,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z924,Z5120,Z924,Z924⟩,⟨(R u100 Z1845 100),Z6092,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2682 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z275,Z4280,Z275,Z275⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨(R u100 Z2069 100),Z6264,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u124 Z3030 124),Z7307,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z5516,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,⟨Z3455,Z7562,Z3455,Z3455⟩⟩,⟨⟨Z594,(R (R Z4954 u27 27) u91 91),Z594,Z594⟩,⟨(R u29 Z1503 29),Z5886,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2483 u80 80),Z6604,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4995 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),Z5992,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z6668 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z147,Z4068,Z147,Z147⟩,⟨(R Z983 u91 91),Z5193,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u39 Z2803 39),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z299,Z4451,Z299,Z299⟩,⟨(R Z1145 u88 88),(R (R Z5362 u27 27) u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2146,(R (R Z6313 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z496,Z4804,Z496,Z496⟩,⟨Z1355,(R (R Z5589 u27 27) u91 91),Z1355,Z1355⟩,⟨(R u45 Z2302 45),(R Z6480 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z741,Z5058,Z741,Z741⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6032,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6767 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z181,Z4156,Z181,Z181⟩,⟨Z1000,Z5228,Z1000,Z1000⟩,⟨Z1968,(R Z6188 u88 88),Z1968,Z1968⟩,⟨(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R Z7111 u88 88),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z351 u103 103),Z4534,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1191,Z5425,Z1191,Z1191⟩,⟨Z2184,(R (R Z6342 u16 16) u80 80),Z2184,Z2184⟩,⟨Z3325,(R (R Z7459 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z536 u27 27),Z4852,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u124 Z1457 124),(R (R Z5657 u27 27) u91 91),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2326 109),Z6534,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5091,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1749 100),Z6068,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2613 113),(R Z6824 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z250,Z4227,Z250,Z250⟩,⟨(R (R Z1038 u88 88) u116 116),Z5262,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u39 Z1996 39),(R (R Z6236 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2975 124),(R Z7203 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4735,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1215,Z5459,Z1215,Z1215⟩,⟨Z2212,Z6410,Z2212,Z2212⟩,⟨Z3393,(R Z7501 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z573,Z4926,Z573,Z573⟩,⟨(R u93 Z1491 93),Z5733,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6572,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3992,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z928,(R (R Z5127 u27 27) u91 91),Z928,Z928⟩,⟨(R u100 Z1851 100),Z6106,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2719 113),(R Z6947 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,Z4327,Z282,Z282⟩,⟨Z1108,Z5326,Z1108,Z1108⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6276,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3042,(R (R Z7398 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),Z4770,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,(R (R Z5526 u27 27) u91 91),Z1316,Z1316⟩,⟨Z2249,Z6442,Z2249,Z2249⟩,⟨Z3462,(R (R Z7572 u88 88) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z601,Z4960,Z601,Z601⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5956,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6616,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z5003,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1583 93),Z6004,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6692,Z2522,Z2522⟩⟩,⟨⟨(R Z165 u36 36),Z4096,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z988 u91 91),Z5199,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨(R u120 Z2817 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4479 u27 27) u91 91),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1149,Z5372,Z1149,Z1149⟩,⟨Z2156,(R (R Z6320 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z3259 u128 128),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z501,Z4817,Z501,Z501⟩,⟨Z1359,Z5599,Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z5067,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6040,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2574 u116 116),(R (R Z6782 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u100 Z185 100),Z4172,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1004,(R (R Z5235 u27 27) u91 91),Z1004,Z1004⟩,⟨Z1972,Z6198,Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R Z7152 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,Z4551,Z356,Z356⟩,⟨(R Z1196 u88 88),Z5434,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2188,Z6362,Z2188,Z2188⟩,⟨Z3333,(R (R Z7470 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z545,Z4875,Z545,Z545⟩,⟨(R u29 Z1470 29),(R (R Z5675 u27 27) u91 91),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z6544,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z905,(R (R Z5103 u27 27) u91 91),Z905,Z905⟩,⟨Z1755,Z6076,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z6863 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z260,Z4254,Z260,Z260⟩,⟨Z1042,Z5284,Z1042,Z1042⟩,⟨(R u39 Z2003 39),(R Z6246 u88 88),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2987 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z392,Z4742,Z392,Z392⟩,⟨(R Z1225 u56 56),Z5480,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2231,Z6418,Z2231,Z2231⟩,⟨Z3413,(R (R Z7506 u88 88) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z580,Z4938,Z580,Z580⟩,⟨(R u93 Z1495 93),Z5746,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z6580 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,(R (R Z5137 u27 27) u91 91),Z933,Z933⟩,⟨(R u100 Z1859 100),Z6114,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2742 62),(R Z6975 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨Z1117,Z5335,Z1117,Z1117⟩,⟨Z2107,Z6288,Z2107,Z2107⟩,⟨(R u124 Z3088 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z465,Z4784,Z465,Z465⟩,⟨Z1328,Z5535,Z1328,Z1328⟩,⟨Z2269,(R Z6456 u88 88),Z2269,Z2269⟩,⟨Z3467,(R (R Z7637 u88 88) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z611,Z4968,Z611,Z611⟩,⟨(R u93 Z1527 93),Z5964,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),(R Z6632 u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z715,Z5011,Z715,Z715⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z173,Z4119,Z173,Z173⟩,⟨Z992,(R (R Z5210 u27 27) u91 91),Z992,Z992⟩,⟨(R Z1946 u46 46),Z6164,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2831,Z7084,Z2831,Z2831⟩⟩,⟨⟨Z331,(R (R Z4494 u27 27) u91 91),Z331,Z331⟩,⟨Z1167,Z5398,Z1167,Z1167⟩,⟨(R Z2161 u46 46),(R (R (R Z6326 u16 16) u80 80) u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z506,Z4837,Z506,Z506⟩,⟨Z1427,Z5620,Z1427,Z1427⟩,⟨(R u109 Z2318 109),Z6504,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R (R Z5076 u27 27) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6052,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1008,(R (R Z5247 u27 27) u91 91),Z1008,Z1008⟩,⟨Z1976,Z6208,Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z363,Z4651,Z363,Z363⟩,⟨Z1202,Z5442,Z1202,Z1202⟩,⟨Z2197,(R Z6378 u116 116),Z2197,Z2197⟩,⟨Z3351,(R (R Z7484 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z559 u91 91),Z4910,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5693 u27 27) u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2381 u126 126),Z6552,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3633⟩⟩,⟨⟨⟨Z87,Z3890,Z87,Z87⟩,⟨Z920,Z5114,Z920,Z920⟩,⟨(R Z1789 u36 36),Z6084,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z6917 u16 16) u80 80),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z265,(R (R Z4266 u27 27) u91 91),Z265,Z265⟩,⟨(R u93 Z1077 93),Z5302,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2039 39),Z6256,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3020 u60 60),(R (R (R Z7301 u16 16) u80 80) u116 116),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4754,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1260 29),Z5498,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2237,(R Z6426 u116 116),Z2237,Z2237⟩,⟨Z3434,Z7527,Z3434,Z3434⟩⟩,⟨⟨(R Z588 u16 16),Z4946,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1499 93),Z5810,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4028,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z943,Z5143,Z943,Z943⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6124 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2757 u56 56),(R Z7041 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z291,(R (R Z4376 u27 27) u91 91),Z291,Z291⟩,⟨Z1121,Z5343,Z1121,Z1121⟩,⟨(R u109 Z2121 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7408 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z476,Z4790,Z476,Z476⟩,⟨Z1336,Z5553,Z1336,Z1336⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6464 u88 88),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3495,(R Z7653 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z616 u80 80),Z4978,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),Z5974,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6644,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4990,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1556 29),Z5986,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6660 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z968,Z5177,Z968,Z968⟩,⟨(R u109 Z1906 109),Z6136,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),Z7061,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z296,(R (R Z4422 u27 27) u91 91),Z296,Z296⟩,⟨(R Z1142 u88 88),(R (R Z5354 u27 27) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2140,(R (R Z6309 u16 16) u80 80),Z2140,Z2140⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z489,Z4800,Z489,Z489⟩,⟨Z1349,Z5576,Z1349,Z1349⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6474 u88 88),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),Z5037,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6022,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z4136,Z178,Z178⟩,⟨Z997,Z5221,Z997,Z997⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z7107 u88 88),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4519,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1186,(R (R Z5419 u27 27) u91 91),Z1186,Z1186⟩,⟨Z2179,(R (R Z6336 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3319,(R (R Z7442 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z511,(R (R Z4844 u27 27) u91 91),Z511,Z511⟩,⟨(R u124 Z1452 124),Z5646,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),Z6520,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5088,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1735 u36 36),Z6062,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2590 49),(R Z6818 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4211,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1029,(R (R Z5257 u27 27) u91 91),Z1029,Z1029⟩,⟨(R u39 Z1987 39),Z6220,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2953 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4706,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1209,(R (R Z5453 u27 27) u91 91),Z1209,Z1209⟩,⟨Z2209,(R Z6402 u88 88),Z2209,Z2209⟩,⟨Z3373,Z7494,Z3373,Z3373⟩⟩,⟨⟨Z565,Z4923,Z565,Z565⟩,⟨(R u93 Z1488 93),Z5720,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6562,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3988,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z925,Z5121,Z925,Z925⟩,⟨(R u100 Z1846 100),Z6094,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2705 u61 61),(R (R Z6938 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z276,Z4309,Z276,Z276⟩,⟨Z1096,Z5318,Z1096,Z1096⟩,⟨(R u120 Z2070 120),Z6268,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3031 124),(R Z7308 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4767,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u91 91),Z5520,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,⟨Z3456,(R Z7567 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z595,Z4955,Z595,Z595⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5894 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6606 u116 116),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4996 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z5994,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6674,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z158,(R (R Z4075 u27 27) u91 91),Z158,Z158⟩,⟨(R Z984 u91 91),Z5194,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1925,Z6144,Z1925,Z1925⟩,⟨(R u39 Z2806 39),(R (R Z7071 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z300,(R (R Z4470 u27 27) u91 91),Z300,Z300⟩,⟨Z1146,Z5364,Z1146,Z1146⟩,⟨Z2150,(R (R Z6314 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3211,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z497,Z4812,Z497,Z497⟩,⟨Z1356,(R (R Z5592 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u45 Z2303 45),(R Z6484 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z742,Z5060,Z742,Z742⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4164,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1001,Z5229,Z1001,Z1001⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R (R Z7112 u88 88) u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4535,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1192,Z5426,Z1192,Z1192⟩,⟨Z2185,(R (R Z6344 u16 16) u80 80),Z2185,Z2185⟩,⟨Z3326,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z539,Z4854,Z539,Z539⟩,⟨(R u124 Z1458 124),(R (R Z5658 u27 27) u91 91),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),Z6536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5093,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1750 100),Z6070,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2614 113),(R Z6826 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,Z4234,Z255,Z255⟩,⟨(R Z1039 u116 116),Z5263,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u39 Z1998 39),Z6238,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2976 124),(R Z7231 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z380,Z4737,Z380,Z380⟩,⟨Z1218,Z5463,Z1218,Z1218⟩,⟨Z2223,Z6412,Z2223,Z2223⟩,⟨Z3395,(R Z7502 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z574,Z4928,Z574,Z574⟩,⟨(R u93 Z1492 93),Z5737,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6574,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4001 u27 27) u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z930,(R (R Z5129 u27 27) u91 91),Z930,Z930⟩,⟨(R u100 Z1853 100),Z6108,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2720 113),Z6952,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z284,Z4328,Z284,Z284⟩,⟨Z1111,(R (R Z5328 u27 27) u91 91),Z1111,Z1111⟩,⟨(R u120 Z2076 120),Z6280,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3051 u91 91),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z455,(R (R Z4772 u27 27) u91 91),Z455,Z455⟩,⟨Z1321,(R (R Z5527 u27 27) u91 91),Z1321,Z1321⟩,⟨Z2255,Z6444,Z2255,Z2255⟩,⟨Z3463,(R Z7575 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨(R u29 Z1508 29),Z5958,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6620,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z5005,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),(R Z6006 u116 116),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z166 u36 36),Z4099,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z989,Z5203,Z989,Z989⟩,⟨Z1940,Z6152,Z1940,Z1940⟩,⟨(R u120 Z2818 120),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4480 u27 27) u91 91),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1154,Z5385,Z1154,Z1154⟩,⟨(R Z2157 u46 46),(R (R Z6321 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3260 u128 128),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z502,Z4825,Z502,Z502⟩,⟨Z1413,Z5601,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6498,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z750,Z5068,Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R Z6785 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u100 Z186 100),Z4192,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1005,Z5241,Z1005,Z1005⟩,⟨Z1973,Z6200,Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,Z4595,Z357,Z357⟩,⟨(R Z1197 u88 88),Z5436,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨Z3335,(R (R Z7472 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z547,Z4897,Z547,Z547⟩,⟨(R u29 Z1473 29),(R (R Z5679 u27 27) u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),(R Z6546 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,Z5104,Z906,Z906⟩,⟨Z1763,(R Z6078 u116 116),Z1763,Z1763⟩,⟨(R Z2626 u116 116),(R (R Z6886 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z261,Z4256,Z261,Z261⟩,⟨(R u29 Z1044 29),Z5293,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,(R Z6248 u88 88),Z2030,Z2030⟩,⟨(R u124 Z2988 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4750,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1226 u56 56),Z5489,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2233,Z6420,Z2233,Z2233⟩,⟨Z3430,(R Z7508 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z581,(R (R Z4940 u27 27) u91 91),Z581,Z581⟩,⟨(R u93 Z1496 93),Z5797,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6582,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,Z5139,Z934,Z934⟩,⟨(R u100 Z1862 100),Z6118,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2751 62),Z6984,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z288,Z4351,Z288,Z288⟩,⟨Z1118,Z5339,Z1118,Z1118⟩,⟨(R u109 Z2110 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3094 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z471,Z4785,Z471,Z471⟩,⟨Z1329,Z5537,Z1329,Z1329⟩,⟨(R u100 Z2270 100),(R Z6458 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3488,(R Z7643 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z613 u80 80),Z4970,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z5968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6636,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z716,Z5022,Z716,Z716⟩,⟨(R u64 Z1624 64),Z6014,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2527 49),Z6735,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z174 100),Z4126,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z993,Z5211,Z993,Z993⟩,⟨(R Z1948 u46 46),Z6170,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2839 u103 103),Z7088,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z334,(R (R Z4495 u27 27) u91 91),Z334,Z334⟩,⟨Z1169,Z5402,Z1169,Z1169⟩,⟨Z2170,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2170,Z2170⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z507,(R (R Z4838 u27 27) u91 91),Z507,Z507⟩,⟨Z1430,Z5633,Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z6508,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3850,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z5077,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R Z6054 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z6794 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4203,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1009,(R (R Z5249 u27 27) u91 91),Z1009,Z1009⟩,⟨(R u39 Z1978 39),(R Z6210 u116 116),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2939 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z365,Z4655,Z365,Z365⟩,⟨Z1203,(R (R Z5443 u27 27) u91 91),Z1203,Z1203⟩,⟨Z2198,Z6382,Z2198,Z2198⟩,⟨Z3352,(R (R Z7486 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z560,Z4915,Z560,Z560⟩,⟨(R u93 Z1484 93),(R (R Z5697 u27 27) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6554,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,⟨Z921,(R (R Z5115 u27 27) u91 91),Z921,Z921⟩,⟨(R u100 Z1799 100),Z6086,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2652 u36 36) u60 60),(R Z6920 u88 88),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z267,(R (R Z4268 u27 27) u91 91),Z267,Z267⟩,⟨(R u93 Z1082 93),Z5306,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2045,Z6258,Z2045,Z2045⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7303 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4755,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1261 29),Z5502,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2238,(R Z6428 u116 116),Z2238,Z2238⟩,⟨Z3451,(R Z7533 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z590 u16 16),Z4947,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1500,Z5838,Z1500,Z1500⟩,⟨(R u64 Z2441 64),Z6590,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z957 u27 27),Z5147,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6128,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u120 Z2763 120),(R (R Z7053 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z292,Z4379,Z292,Z292⟩,⟨Z1128,Z5345,Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z478,Z4793,Z478,Z478⟩,⟨Z1342,Z5554,Z1342,Z1342⟩,⟨(R u124 Z2278 124),(R Z6466 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3496,(R (R Z7654 u88 88) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4979 u27 27) u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),Z5978,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6648,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4991 u27 27) u91 91),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),Z5988,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z6664 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z141,Z4060,Z141,Z141⟩,⟨Z969,Z5182,Z969,Z969⟩,⟨(R u109 Z1917 109),Z6138,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2785 u126 126),(R (R Z7068 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z297,(R (R Z4424 u27 27) u91 91),Z297,Z297⟩,⟨(R Z1143 u88 88),(R (R Z5357 u27 27) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2144,(R (R Z6310 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z491,(R (R Z4801 u27 27) u91 91),Z491,Z491⟩,⟨Z1353,Z5580,Z1353,Z1353⟩,⟨(R u124 Z2287 124),(R Z6476 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z722,Z5041,Z722,Z722⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6024,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R Z6752 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z179,(R (R Z4142 u27 27) u91 91),Z179,Z179⟩,⟨Z998,(R (R Z5223 u27 27) u91 91),Z998,Z998⟩,⟨Z1963,Z6184,Z1963,Z1963⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7108 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z349 u103 103),Z4527,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨Z2182,(R (R Z6340 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3320,(R (R Z7445 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z512,(R (R Z4848 u27 27) u91 91),Z512,Z512⟩,⟨(R u124 Z1454 124),(R (R Z5654 u27 27) u91 91),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2324 109),Z6524,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1736 u36 36),Z6064,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2591 49),(R Z6822 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z4212,Z244,Z244⟩,⟨(R Z1036 u88 88),Z5259,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1989 39),Z6224,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u62 Z2965 62),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4707,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1212,Z5457,Z1212,Z1212⟩,⟨Z2210,(R Z6404 u88 88),Z2210,Z2210⟩,⟨Z3375,(R Z7495 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z567,Z4924,Z567,Z567⟩,⟨(R u93 Z1489 93),Z5724,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z926,Z5122,Z926,Z926⟩,⟨(R u100 Z1848 100),Z6102,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2708 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z4314,Z277,Z277⟩,⟨Z1106,Z5320,Z1106,Z1106⟩,⟨(R u120 Z2072 120),(R Z6270 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3033 124),(R Z7314 u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4768,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R (R Z5521 u27 27) u91 91),Z1307,Z1307⟩,⟨Z2243,Z6438,Z2243,Z2243⟩,⟨Z3458,(R Z7568 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z599,Z4957,Z599,Z599⟩,⟨(R u29 Z1505 29),Z5942,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6608 u116 116),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4997 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z162,Z4079,Z162,Z162⟩,⟨Z985,(R (R Z5196 u27 27) u91 91),Z985,Z985⟩,⟨Z1931,(R Z6146 u116 116),Z1931,Z1931⟩,⟨(R u39 Z2807 39),(R (R Z7072 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z303,(R (R Z4471 u27 27) u91 91),Z303,Z303⟩,⟨(R Z1147 u88 88),Z5366,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2151,(R (R Z6316 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u64 Z3216 64),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z498,(R (R Z4814 u27 27) u91 91),Z498,Z498⟩,⟨Z1357,(R (R Z5593 u27 27) u91 91),Z1357,Z1357⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6488 u88 88),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R (R Z5061 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6036,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4168,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1002,Z5230,Z1002,Z1002⟩,⟨Z1970,Z6194,Z1970,Z1970⟩,⟨(R u49 Z2901 49),Z7120,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z353,Z4536,Z353,Z353⟩,⟨Z1193,(R (R Z5431 u27 27) u91 91),Z1193,Z1193⟩,⟨Z2186,Z6350,Z2186,Z2186⟩,⟨Z3327,(R (R Z7463 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z542,Z4858,Z542,Z542⟩,⟨(R u124 Z1459 124),(R (R Z5662 u27 27) u91 91),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),Z6538,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z5096,Z883,Z883⟩,⟨(R u100 Z1752 100),Z6072,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2615 113),(R Z6827 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z4235,Z256,Z256⟩,⟨(R (R Z1040 u88 88) u116 116),Z5267,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u39 Z1999 39),Z6242,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2982,(R (R Z7293 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z383,Z4738,Z383,Z383⟩,⟨(R Z1223 u56 56),Z5474,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,⟨Z3397,(R Z7503 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z575,Z4931,Z575,Z575⟩,⟨(R u93 Z1493 93),Z5738,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6576,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4004 u27 27) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z931,(R (R Z5132 u27 27) u91 91),Z931,Z931⟩,⟨(R u100 Z1855 100),(R (R Z6110 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2731,(R Z6971 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z285,Z4334,Z285,Z285⟩,⟨Z1114,Z5329,Z1114,Z1114⟩,⟨Z2083,Z6282,Z2083,Z2083⟩,⟨(R u124 Z3081 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z459,Z4773,Z459,Z459⟩,⟨Z1323,(R (R Z5531 u27 27) u91 91),Z1323,Z1323⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6452 u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3464,(R Z7582 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z606,Z4965,Z606,Z606⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5960,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z5006,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R Z6008 u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z167 u36 36),Z4102,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z990,Z5207,Z990,Z990⟩,⟨Z1943,Z6154,Z1943,Z1943⟩,⟨(R u120 Z2820 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4487 u27 27) u91 91),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1155,Z5389,Z1155,Z1155⟩,⟨(R Z2158 u46 46),(R (R Z6322 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3261 u128 128),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z503,(R (R Z4826 u27 27) u91 91),Z503,Z503⟩,⟨Z1424,Z5603,Z1424,Z1424⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z767,Z5072,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6046,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u100 Z187 100),Z4194,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1006,Z5242,Z1006,Z1006⟩,⟨Z1974,Z6202,Z1974,Z1974⟩,⟨(R u113 Z2928 113),Z7175,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z359,Z4603,Z359,Z359⟩,⟨(R Z1198 u88 88),Z5437,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2191,Z6368,Z2191,Z2191⟩,⟨Z3337,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z551,Z4908,Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z5688 u27 27) u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R Z6548 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z5109,Z907,Z907⟩,⟨Z1765,(R Z6080 u116 116),Z1765,Z1765⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z6889 u88 88),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z262,Z4258,Z262,Z262⟩,⟨(R u93 Z1070 93),Z5297,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2032 39),Z6252,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2997 u126 126),(R (R Z7299 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z402 u88 88),Z4752,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1227 u56 56),Z5493,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2235,Z6422,Z2235,Z2235⟩,⟨Z3432,(R Z7516 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z585,Z4941,Z585,Z585⟩,⟨(R u93 Z1497 93),Z5801,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6584,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,Z5141,Z936,Z936⟩,⟨(R (R u100 Z1865 100) u116 116),Z6120,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u62 Z2752 62),Z6994,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z289,Z4352,Z289,Z289⟩,⟨Z1119,(R (R Z5340 u27 27) u91 91),Z1119,Z1119⟩,⟨(R u109 Z2115 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R (R Z7405 u16 16) u80 80) u116 116),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4787 u27 27) u91 91),Z472,Z472⟩,⟨Z1330,Z5541,Z1330,Z1330⟩,⟨(R u124 Z2271 124),(R Z6460 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3489,(R Z7645 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z614 u80 80),Z4972,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6638,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),Z5023,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1627 u16 16),Z6016,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),(R Z6736 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z175,Z4128,Z175,Z175⟩,⟨Z994,Z5213,Z994,Z994⟩,⟨(R Z1949 u46 46),Z6172,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2869 120),(R Z7095 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z340,(R (R Z4496 u27 27) u91 91),Z340,Z340⟩,⟨Z1172,Z5403,Z1172,Z1172⟩,⟨Z2176,(R (R Z6330 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7436 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z508,(R (R Z4840 u27 27) u91 91),Z508,Z508⟩,⟨(R (R Z1437 u27 27) u60 60),Z5637,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2320 109),(R Z6512 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z5079,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1730,(R Z6056 u88 88),Z1730,Z1730⟩,⟨(R u49 Z2587 49),Z6799,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4207 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1017,(R (R Z5251 u27 27) u91 91),Z1017,Z1017⟩,⟨(R u39 Z1982 39),(R Z6212 u116 116),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2942,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z366,Z4671,Z366,Z366⟩,⟨Z1204,(R (R Z5445 u27 27) u91 91),Z1204,Z1204⟩,⟨Z2199,Z6386,Z2199,Z2199⟩,⟨Z3353,(R Z7489 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z561 u91 91),Z4916,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1485 93),(R (R Z5701 u27 27) u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6556,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3980,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,Z5116,Z922,Z922⟩,⟨(R u100 Z1800 100),Z6088,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z6932 u16 16) u80 80),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z268,Z4272,Z268,Z268⟩,⟨(R u93 Z1083 93),Z5313,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6260,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u124 Z3026 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z406,(R (R Z4756 u27 27) u91 91),Z406,Z406⟩,⟨(R u93 Z1286 93),(R (R Z5509 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨Z3452,(R Z7546 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z591 u16 16),Z4951,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1501 29),Z5842,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 Z2452 64),Z6592,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z958 u27 27),Z5160,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6130,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u120 Z2764 120),Z7054,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z293,Z4380,Z293,Z293⟩,⟨Z1138,Z5347,Z1138,Z1138⟩,⟨Z2133,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2133,Z2133⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨Z481,Z4794,Z481,Z481⟩,⟨Z1344,Z5567,Z1344,Z1344⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z6468 u88 88),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3498,(R (R Z7667 u88 88) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z618,Z4980,Z618,Z618⟩,⟨(R Z1552 u126 126),Z5980,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2510 113),(R Z6654 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4993 u27 27) u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z5990,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z6666 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z146,Z4064,Z146,Z146⟩,⟨Z972,Z5186,Z972,Z972⟩,⟨(R Z1920 u103 103),Z6140,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R (R Z7069 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z298,Z4427,Z298,Z298⟩,⟨(R Z1144 u88 88),(R (R Z5358 u27 27) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2145,(R (R Z6312 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7421 u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z492,Z4802,Z492,Z492⟩,⟨Z1354,(R (R Z5587 u27 27) u91 91),Z1354,Z1354⟩,⟨(R u124 (R u100 Z2288 100) 124),(R Z6478 u88 88),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z724,Z5046,Z724,Z724⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6030,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4143 u27 27) u91 91),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z999,Z5224,Z999,Z999⟩,⟨Z1966,(R Z6186 u88 88),Z1966,Z1966⟩,⟨(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R Z7109 u88 88),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z350 u103 103),Z4531,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1190,Z5422,Z1190,Z1190⟩,⟨Z2183,(R (R Z6341 u16 16) u80 80),Z2183,Z2183⟩,⟨Z3324,(R (R Z7451 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z519,Z4850,Z519,Z519⟩,⟨(R u124 Z1455 124),(R (R Z5656 u27 27) u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),Z6528,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5090 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z6066,Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R (R Z6823 u88 88) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4219,Z247,Z247⟩,⟨(R (R Z1037 u88 88) u116 116),Z5261,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u39 Z1994 39),(R (R Z6234 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2970 u60 60),(R (R Z7200 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4734,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1213,Z5458,Z1213,Z1213⟩,⟨Z2211,Z6408,Z2211,Z2211⟩,⟨Z3378,Z7497,Z3378,Z3378⟩⟩,⟨⟨Z569,(R (R Z4925 u27 27) u91 91),Z569,Z569⟩,⟨(R u93 Z1490 93),Z5732,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6570,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,Z5126,Z927,Z927⟩,⟨(R u100 Z1849 100),Z6104,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2714 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,Z4316,Z281,Z281⟩,⟨Z1107,Z5322,Z1107,Z1107⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6272 u116 116),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3037,(R Z7336 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),Z4769,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,(R (R Z5523 u27 27) u91 91),Z1309,Z1309⟩,⟨Z2246,Z6440,Z2246,Z2246⟩,⟨Z3460,(R Z7571 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z600,Z4959,Z600,Z600⟩,⟨(R u29 Z1506 29),Z5954,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6614,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z671,(R (R Z5001 u27 27) u91 91),Z671,Z671⟩,⟨(R u93 Z1582 93),Z6000,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6680,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z164 u36 36),Z4095,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z986 u91 91),Z5197,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1936,(R Z6148 u116 116),Z1936,Z1936⟩,⟨(R u120 Z2815 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z308,(R (R Z4472 u27 27) u91 91),Z308,Z308⟩,⟨Z1148,Z5368,Z1148,Z1148⟩,⟨Z2152,(R (R Z6318 u16 16) u80 80),Z2152,Z2152⟩,⟨(R Z3258 u128 128),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z499,Z4815,Z499,Z499⟩,⟨Z1358,(R (R Z5597 u27 27) u91 91),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6494,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3540⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R Z747 u16 16),Z5062,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6038,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z184,Z4170,Z184,Z184⟩,⟨Z1003,Z5234,Z1003,Z1003⟩,⟨Z1971,Z6196,Z1971,Z1971⟩,⟨(R u49 Z2902 49),Z7145,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,Z4550,Z354,Z354⟩,⟨(R Z1195 u88 88),Z5432,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,(R Z6354 u88 88),Z2187,Z2187⟩,⟨Z3328,(R (R Z7466 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z543,Z4871,Z543,Z543⟩,⟨(R Z1460 u91 91),(R (R Z5674 u27 27) u91 91),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2357 109),Z6540,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z5101,Z894,Z894⟩,⟨(R u100 Z1753 100),Z6074,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2616 113),Z6831,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z259,Z4251,Z259,Z259⟩,⟨(R (R Z1041 u88 88) u116 116),Z5280,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u39 Z2001 39),Z6244,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2986 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z386,(R (R Z4739 u27 27) u91 91),Z386,Z386⟩,⟨(R Z1224 u56 56),Z5476,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2225,Z6416,Z2225,Z2225⟩,⟨Z3399,(R Z7505 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z579,Z4936,Z579,Z579⟩,⟨(R u93 Z1494 93),Z5742,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z6578 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z932,(R (R Z5133 u27 27) u91 91),Z932,Z932⟩,⟨(R u100 Z1857 100),(R (R Z6112 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2734,(R Z6973 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z286,Z4336,Z286,Z286⟩,⟨Z1116,Z5331,Z1116,Z1116⟩,⟨(R u45 Z2084 45),Z6284,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3082 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z460,Z4783,Z460,Z460⟩,⟨Z1327,Z5533,Z1327,Z1327⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6454 u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3465,(R Z7612 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z607,(R (R Z4967 u27 27) u91 91),Z607,Z607⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5962,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2497 49),(R Z6630 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z5007,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z6010,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,Z4117,Z172,Z172⟩,⟨Z991,Z5209,Z991,Z991⟩,⟨(R Z1945 u46 46),Z6156,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2822 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z328,(R (R Z4491 u27 27) u91 91),Z328,Z328⟩,⟨Z1158,Z5397,Z1158,Z1158⟩,⟨(R Z2159 u46 46),(R (R Z6324 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3263,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z504,Z4827,Z504,Z504⟩,⟨Z1425,Z5607,Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z6502,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z5075,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z188,Z4195,Z188,Z188⟩,⟨Z1007,Z5246,Z1007,Z1007⟩,⟨Z1975,Z6204,Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R Z7176 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,Z4619,Z360,Z360⟩,⟨(R Z1199 u88 88),Z5438,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2193,Z6374,Z2193,Z2193⟩,⟨Z3339,(R (R Z7481 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z556,(R (R Z4909 u27 27) u91 91),Z556,Z556⟩,⟨(R u29 Z1477 29),(R (R Z5692 u27 27) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6550,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3889,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z5110,Z908,Z908⟩,⟨(R u39 Z1783 39),Z6082,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6902 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z263,Z4260,Z263,Z263⟩,⟨(R u93 Z1076 93),Z5298,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2034 39),Z6254,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2999,(R (R Z7300 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4753,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,⟨Z3433,Z7518,Z3433,Z3433⟩⟩,⟨⟨(R Z586 u16 16),Z4945,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1498 93),Z5806,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z6586,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z942,Z5142,Z942,Z942⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6122 u88 88),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u62 Z2754 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z290,(R (R Z4374 u27 27) u91 91),Z290,Z290⟩,⟨Z1120,Z5341,Z1120,Z1120⟩,⟨(R u109 Z2116 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R Z7406 u16 16) u80 80),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨Z475,Z4788,Z475,Z475⟩,⟨Z1335,Z5552,Z1335,Z1335⟩,⟨Z2272,(R Z6462 u88 88),Z2272,Z2272⟩,⟨Z3491,(R (R Z7646 u88 88) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z615,Z4973,Z615,Z615⟩,⟨(R u93 Z1531 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6640,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z719 u80 80),Z5028,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6018,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6741,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u100 Z176 100),Z4130,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z995,Z5216,Z995,Z995⟩,⟨Z1957,(R (R Z6174 u16 16) u80 80),Z1957,Z1957⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),Z7099,(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z343,(R (R Z4511 u27 27) u91 91),Z343,Z343⟩,⟨Z1173,Z5407,Z1173,Z1173⟩,⟨Z2177,(R (R Z6332 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z7437 u16 16) u80 80),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨Z509,(R (R Z4842 u27 27) u91 91),Z509,Z509⟩,⟨Z1450,Z5638,Z1450,Z1450⟩,⟨(R u109 Z2321 109),Z6516,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,Z5083,Z776,Z776⟩,⟨(R Z1733 u36 36),Z6058,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2588 49),(R Z6806 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4208 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1018,(R (R Z5252 u27 27) u91 91),Z1018,Z1018⟩,⟨(R u39 Z1983 39),Z6216,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,(R (R Z7191 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z369,Z4675,Z369,Z369⟩,⟨Z1206,(R (R Z5448 u27 27) u91 91),Z1206,Z1206⟩,⟨Z2203,Z6390,Z2203,Z2203⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩,⟨⟨(R Z562 u91 91),Z4920,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1486 93),Z5718,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6558,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z923,Z5118,Z923,Z923⟩,⟨(R Z1817 u103 103),Z6090,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z270,Z4278,Z270,Z270⟩,⟨Z1091,(R (R Z5315 u27 27) u91 91),Z1091,Z1091⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6262,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u124 Z3028 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4757,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z5515,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,Z6432,Z2240,Z2240⟩,⟨Z3454,(R Z7553 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z593,Z4953,Z593,Z593⟩,⟨(R u29 Z1502 29),Z5874,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6596,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z959,Z5164,Z959,Z959⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6132,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2772 120),(R Z7056 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z294,Z4388,Z294,Z294⟩,⟨Z1139,Z5351,Z1139,Z1139⟩,⟨Z2136,(R (R Z6306 u16 16) u80 80),Z2136,Z2136⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R Z7412 u16 16) u80 80),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨Z486,Z4798,Z486,Z486⟩,⟨Z1347,Z5571,Z1347,Z1347⟩,⟨(R u100 Z2283 100),(R (R Z6470 u88 88) u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3500,(R (R Z7675 u88 88) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4982,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z5982 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z6656 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29719 ok29719)
