import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s32171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 1044943972181147718) (lf 57349)) (node (lf 1302683) (lf 6641602571436743295004) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 1130494775062216712) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 1130533264412213352) (lf 15906676901) (lf 15906676901))) (node (node (lf 40134926016521) (lf 918841537910636588) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751766537) (lf 123155906297886) (lf 2751766537) (lf 2751766537)) (node (lf 57729259986953) (lf 1130512367651176462) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976937) (lf 1044909887320686600) (lf 7449976937) (lf 7449976937))) (node (node (lf 96216999387275) (lf 6346382602065745772560) (lf 96216999387275) (lf 96216999387275)) (node (lf 3020234769) (lf 7527082324569524437036) (lf 3020234769) (lf 3020234769)) (node (lf 53331750363153) (lf 16845668388) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089211) (lf 130851950936086) (lf 2089211) (lf 2089211))) (node (node (lf 117110136348821) (lf 6420178589958019465240) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7896107282434980642868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 891813891691561016) (lf 1810587) (lf 1810587)) (node (lf 3457325) (lf 130857722298476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 9664225296) (lf 1204363) (lf 1204363)) (node (lf 87421510402190) (lf 109961632350236) (lf 87421510402190) (lf 87421510402190)) (node (lf 565315) (lf 1130534357481406472) (lf 565315) (lf 565315)) (node (lf 108203214782563847118569510) (lf 78074452492296) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 900799099506311300) (lf 963869282075697204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016811) (lf 810743593928343592) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 738675560972320788) (lf 128106595147913) (lf 128106595147913)) (node (lf 16309182643) (lf 81373390077966) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973577) (lf 918813493921382416) (lf 1140973577) (lf 1140973577)) (node (lf 8929043885775664726162) (lf 7896125292435443646508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 16846258284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3195139) (lf 135250937036836) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546404981246148614) (lf 7527046284777389129752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 8265096208204882935862) (lf 101717107974297) (lf 101717107974297)) (node (lf 794655) (lf 936856485035114564) (lf 794655) (lf 794655)) (node (lf 3227973) (lf 7305793448880598712356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 783715955829489692) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 918821190502776862) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 828747552983023628) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108541542600) (lf 135249057988616) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143965709) (lf 13691543628) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 864791188308672552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 1130533258775068692) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826975260727) (lf 675621313871790100) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 100067235512366) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 137999715860516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195149) (lf 130854232637496) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 7084369463003828371480) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 8265105220901695832128) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 108862053744710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293529) (lf 891803991590617126) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764852231) (lf 107215269134376) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 9371756724247253647390) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118210990497927) (lf 1107970729880502284) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307833233612) (lf 828737104132898824) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112711552868493) (lf 17046683715) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 1008918473160097832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 891797948437413910) (lf 130306155323533) (lf 130306155323533)) (node (lf 140204310421687) (lf 7231952420594004721684) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 46732801187861) (lf 9371846788543219826704) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 7896161322331974303790) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 936839992360697894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3473693) (lf 135253218738246) (lf 3473693) (lf 3473693))) (node (node (lf 48929945329673) (lf 9371900836136794882072) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 139652339056726) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 1062963871671484496) (lf 7315726437) (lf 7315726437)) (node (lf 3457393) (lf 891820484265033796) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155655) (lf 1597475) (lf 8707908146763358076998) (lf 155655)) (node (lf 156134677913620) (lf 9371720694350722990108) (lf 156134677913620) (lf 156134677913620)) (node (lf 12953575599) (lf 1130511267736879112) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 1108013062084804712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79791760605869319544422404) (lf 963864884029186092) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 8265105202209998159902) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 137998239465486) (lf 57730333745221) (lf 57730333745221)) (node (lf 909417) (lf 8781695088973470040072) (lf 909417) (lf 909417))) (node (node (lf 96217938911371) (lf 711647908646338576) (lf 96217938911371) (lf 96217938911371)) (node (lf 368657) (lf 8264952087519248678956) (lf 368657) (lf 368657)) (node (lf 123709085556881) (lf 16845832248) (lf 123709085556881) (lf 123709085556881)) (node (lf 25502253116) (lf 828744800714293270) (lf 25502253116) (lf 25502253116))) (node (node (lf 7822230220957885309074) (lf 774702701744554008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 139650057355316) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 101165472350264) (lf 2056395) (lf 2056395)) (node (lf 3211577) (lf 6789149506826970382372) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1089541) (lf 963877532305375248) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1130538755527983112) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 6789077433839769534472) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 12885450816) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 11677319208) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 828747553519894548) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852679221) (lf 107761669537806) (lf 7852679221) (lf 7852679221))) (node (node (lf 44531361882121) (lf 1143993478645350416) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 16846323828) (lf 64327403610133) (lf 64327403610133)) (node (lf 3293443) (lf 114360350015526) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879251) (lf 9371720692151699734552) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 109964048269376) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 1044942876092203076) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 8560181053094384680996) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 7527046288075924013086) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377182341) (lf 1130512367516958732) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 954875284275494988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154436111) (lf 963870381587218472) (lf 3154436111) (lf 3154436111)) (node (lf 1495254455284244548) (lf 1107970730417373204) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 13798700558169410289718) (lf 108861583835156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 105564793733166) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1071946881670430756) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 114362363281476) (lf 3244303) (lf 3244303))) (node (node (lf 7896026205551489900690) (lf 7379562404179991855128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056383) (lf 117661166649416) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 1062958374113345606) (lf 1876163) (lf 1876163)) (node (lf 3490145) (lf 1062940778773020710) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597689991) (lf 112161125400616) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 7379562407478526738462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1130485979371716622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307430383788) (lf 7674728314962298044424) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552966797) (lf 1008922877850550356) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 17046683688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 85222218203158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9372058511608756486326) (lf 8707691946493453205524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235091) (lf 117657408552976) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 9371954891426951331886) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 1044926383417786406) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 130855843250256) (lf 3178789) (lf 3178789))) (node (node (lf 10330573028832560988180) (lf 86871887822876) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 1130480481410842632) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 1098992668690514000) (lf 7852630117) (lf 7852630117)) (node (lf 3162487) (lf 9002902928456405270596) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1138821) (lf 107212047712272) (lf 1044949469739286608) (lf 1138821)) (node (lf 990878240020267148) (lf 8264952078723155656732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 1130517864806744072) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 1099009161364930670) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499207) (lf 1144008871808360492) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 864785690750451752) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852041) (lf 1071941932995690510) (lf 48933703852041) (lf 48933703852041)) (node (lf 893009) (lf 108861046964236) (lf 893009) (lf 893009))) (node (node (lf 783705509597364358) (lf 86871082516496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 532497) (lf 7527136367765052981292) (lf 532497) (lf 532497)) (node (lf 114912656949392) (lf 16845946950) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114718399) (lf 101166076067876) (lf 17114718399) (lf 17114718399))) (node (node (lf 1237015) (lf 918817891967893528) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 105565330604086) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 1130533261190987832) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8707610890496253411364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 918817891968114712) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 7896161312436369653788) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 698140415009931276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781959) (lf 101164197019656) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 963877535526600768) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 819754091852234792) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 891797948303196180) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662549) (lf 127552879132686) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059469) (lf 7379472327789397770256) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 9371900847131911159852) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531287650886656020) (lf 1130494776941264932) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834823) (lf 95667712540696) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526425) (lf 8265060184905422045248) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 1071964473856475204) (lf 843877) (lf 843877)) (node (lf 3293511) (lf 7231952430489609371686) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 10603749406) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 6715398556030482104350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1044920335097200652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 6789149491433807593480) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 1144026463994478659) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 1008911876090232872) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 738675561106538518) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880247) (lf 129752305074196) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 7896026197850478526480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1107975678689460260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 130855037943876) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 8265105225299742343240) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 1098987171132375110) (lf 1892547) (lf 1892547)) (node (lf 3195235) (lf 8707746009480191049784) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134610055) (lf 116561319460904) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 7896071241543333707806) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 1130493675953225742) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485231) (lf 8781532959386884407304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980976582794) (lf 684626310882066448) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 385069) (lf 7084333445201925619756) (lf 385069) (lf 385069)) (node (lf 8707854107422429315212) (lf 1130533258909286422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023657) (lf 936830092259754004) (lf 2023657) (lf 2023657))) (node (node (lf 86321931657349) (lf 702645107438092312) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 1071947981182058534) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3309861) (lf 15838576728) (lf 3309861) (lf 3309861))) (node (node (lf 101715094446217) (lf 810733698323644444) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 1130484879457419272) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 138004279394392) (lf 7852564517) (lf 7852564517)) (node (lf 3342711) (lf 1062957271447437380) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1138823) (lf 878297594512916496) (lf 1062977062656868440) (lf 1138823)) (node (lf 1302559) (lf 7896071240443822080028) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1130531058946473992) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 1108019659154571380) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 918829992434565166) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745468587) (lf 954857684640038952) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 698140415546802196) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 135249326424076) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 783705503087001616) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 7527172396562072010796) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 2056280) (lf 14430150867) (lf 14430150867)) (node (lf 1843393) (lf 11006574628) (lf 1843393) (lf 1843393))) (node (node (lf 47832447000599) (lf 1008889885857480728) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511056563710617616408) (lf 116560447045686) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832738461) (lf 1107986673805738040) (lf 14832738461) (lf 14832738461)) (node (lf 3522881) (lf 828752497295687716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 1008913529116033048) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 774706000279437342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 738675560435449868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047028777) (lf 9127526408) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 12080021544) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 85222083985428) (lf 13758980235) (lf 13758980235)) (node (lf 16443416757) (lf 6125057700878335901710) (lf 16443416757) (lf 16443416757))) (node (node (lf 936828446616682632) (lf 6641611572038928285712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740181) (lf 6715425586424339398702) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1130511269615927332) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 114361557975096) (lf 3260681) (lf 3260681))) (node (node (lf 118208171532435) (lf 7084360455804573614104) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 123158187999296) (lf 1564861) (lf 1564861)) (node (lf 942183) (lf 1107993270875504708) (lf 942183) (lf 942183)) (node (lf 3424597) (lf 8560118003799113007142) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 107213926793256) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 7895990176750040891422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664485213765386246) (lf 1071941932861472780) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315497005) (lf 8560036922513145774088) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 963880277192015912) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 828747553654112278) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781975) (lf 7231862348601457147924) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 9371810759746200797200) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 135254360342726) (lf 882796796832153638) (lf 135254360342726) (lf 135254360342726)) (node (lf 3424537) (lf 13288276038) (lf 3424537) (lf 3424537))) (node (node (lf 31337759301641) (lf 116558433779736) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 9371909871923351961676) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 114359611883600) (lf 1925283) (lf 1925283)) (node (lf 3211625) (lf 936849883469054008) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 112160789856286) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 1130504671069667342) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407344877742) (lf 8707754990291166740488) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603766799) (lf 83572547584016) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362461201) (lf 9371729710346070769708) (lf 4362461201) (lf 4362461201)) (node (lf 6510223437) (lf 1130537656955863062) (lf 6510223437) (lf 6510223437)) (node (lf 2007225) (lf 108861718052886) (lf 2007225) (lf 2007225))) (node (node (lf 117108257235077) (lf 8264843990133075312664) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 9371810779537410097204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210304249880) (lf 1107976778201088038) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227943) (lf 129757942218856) (lf 3227943) (lf 3227943))) (node (node (lf 828746454143238280) (lf 954848888546983964) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864795044384964764) (lf 16845438984) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15638241477) (lf 134150821412952) (lf 15638241477) (lf 15638241477)) (node (lf 3375485) (lf 8781695121958818873412) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 1062958370959065158) (lf 90117)) (node (lf 1269907) (lf 7527046286976412385308) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 828747552714588168) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 1071984265065775208) (lf 16443547845) (lf 16443547845))) (node (node (lf 79790579942186610048679940) (lf 11544059948) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766629) (lf 139648580960286) (lf 7046766629) (lf 7046766629)) (node (lf 48933703852101) (lf 936833944174329870) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976913) (lf 1062924286098604040) (lf 7449976913) (lf 7449976913))) (node (node (lf 87420906365063) (lf 7084252365015470014480) (lf 87420906365063) (lf 87420906365063)) (node (lf 368681) (lf 98967589650476) (lf 368681) (lf 368681)) (node (lf 6510223377) (lf 11141341222) (lf 6510223377) (lf 6510223377)) (node (lf 2056435) (lf 135249997512726) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283269) (lf 7084261376612771282968) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 112162266251316) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1130512370469748792) (lf 1728715) (lf 1728715)) (node (lf 3424565) (lf 135255768875116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (node (lf 104464276209814) (lf 7822320292945868685340) (lf 104464276209814) (lf 104464276209814)) (node (lf 581699) (lf 1098963530357309448) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 5534689829625983565832) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803497552822404) (lf 1008913530995081268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15771984011) (lf 864786790262095912) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 1130493676355878932) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224480056519836713138) (lf 90169483231246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898505) (lf 9664004112) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 8265060173910305767468) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 15973179502) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 94568200896536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 8265105215404137693238) (lf 12416639157) (lf 12416639157)) (node (lf 1040471) (lf 1130517868833275972) (lf 1040471) (lf 1040471)) (node (lf 3260741) (lf 882795692824231972) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 900827138327379996) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 10603528222) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 882790748511567884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 6125057697579801018376) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 13690830915) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 900819985864507432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1071941933398343700) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826975031351) (lf 90169885884436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 7822203192758487072784) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7896026214343152943150) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 1044925283906158628) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 134152767569976) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145159) (lf 7379517368183718068248) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 9371909865326282195008) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 138001997561926) (lf 1892581) (lf 1892581)) (node (lf 3342681) (lf 8560181054193896308774) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617434119) (lf 109962102112296) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 100066161770526) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 1130538755796418572) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307833233580) (lf 8560117987306438590472) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293049477) (lf 17047249022) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 1144026463994478632) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 1130512368188047382) (lf 130306960629957) (lf 130306960629957)) (node (lf 140204310323415) (lf 7305739396888977145876) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 83418980840614172431630340) (lf 112159850332176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 8265096203806836424750) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 1130517866820010022) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 13959364688) (lf 3490077) (lf 3490077))) (node (node (lf 48932092846101) (lf 9371954879332323426328) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 139653010145376) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 1130533262801600592) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 8560181070686570725444) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 684626312694005776) (lf 8781695123058330501190) (lf 548871)) (node (lf 156134677913612) (lf 95667980976156) (lf 156134677913612) (lf 156134677913612)) (node (lf 12953575583) (lf 891797947497889800) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 1130538761970434152) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869320014209030) (lf 963877534184423468) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3825541129) (lf 9371954882630858309662) (lf 3825541129) (lf 3825541129)) (node (lf 48933166948361) (lf 1044920335231418382) (lf 48933166948361) (lf 48933166948361)) (node (lf 909393) (lf 78074720927756) (lf 909393) (lf 909393))) (node (node (lf 96217938911367) (lf 6420178585559972954128) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362412049) (lf 9371756731943835041836) (lf 4362412049) (lf 4362412049)) (node (lf 123709085524113) (lf 13154607172) (lf 123709085524113) (lf 123709085524113)) (node (lf 208914994790460) (lf 891795195497594902) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7822230218758660702340) (lf 810731499300388888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 7896161325630509187124) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 138001058037816) (lf 1663131) (lf 1663131)) (node (lf 3277113) (lf 7305658340891777351716) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 1008913528579162128) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 117658213859356) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 698136016963354636) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 675614716802023432) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 13087801408) (lf 1006739467) (lf 1006739467)) (node (lf 3020201997) (lf 954858784151683112) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249747652) (lf 1130504671472320532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852564565) (lf 108861181181966) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435957261) (lf 6420241635954756255760) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 16510050422) (lf 64327135043605) (lf 64327135043605)) (node (lf 3350935) (lf 11140792358) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301511) (lf 6641611576436974796824) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 7822320312737077985344) (lf 106115288703129) (lf 106115288703129)) (node (lf 193520556769360) (lf 1130531062973005892) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211591) (lf 1044925280483475492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 774706001822973982) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049378) (lf 94568603549726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172896167502018) (lf 936833944040112140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943819) (lf 8707601867903835865096) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720907) (lf 963882476215304259) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449468967) (lf 1008906378532012072) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920055308) (lf 1130538756333289492) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13798732086115580952630) (lf 114359142055956) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7896071250339426730030) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 1130534359360454692) (lf 65426915254343) (lf 65426915254343)) (node (lf 3490067) (lf 13154058308) (lf 3490067) (lf 3490067))) (node (node (lf 7896026202252887867526) (lf 105563317338136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 123158724870216) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 1130533262130511942) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 1071947978161979430) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 112163272884264) (lf 10134560903) (lf 10134560903)) (node (lf 2751782949) (lf 7527136360068471586846) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 10403037198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 882780299661443080) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 1144030862041055299) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485289) (lf 1008923970718318632) (lf 3154485289) (lf 3154485289)) (node (lf 8117504253868195217548) (lf 137998776336406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 8707745989688981749780) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626131) (lf 123154966773776) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 7084369478396991160372) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130531060959739942) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195173) (lf 134154378182736) (lf 3195173) (lf 3195173))) (node (node (lf 84122774184073) (lf 8264852999531353325596) (lf 84122774184073) (lf 84122774184073)) (node (lf 499741) (lf 698136016694919176) (lf 499741) (lf 499741)) (node (lf 7315693637) (lf 1130537660848177232) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 936856480538820676) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 774698305241579536) (lf 8707908152260916215888) (lf 1204357)) (node (lf 990895282651873428) (lf 8264961085922410414108) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 85221278679048) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 1130537662861443182) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370119) (lf 900815587817930787) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 900814488306286632) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1130534357884059662) (lf 57729796874249) (lf 57729796874249)) (node (lf 860241) (lf 114358605185036) (lf 860241) (lf 860241))) (node (node (lf 783713206245908618) (lf 7822131135164449013776) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 123159329734800) (lf 13959913552) (lf 123159329734800) (lf 123159329734800)) (node (lf 1148555360443678910) (lf 107763145932836) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 17044108140563) (lf 10200875032) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953542169) (lf 7896071254737473241142) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1071957876786708536) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 8781397866791225835556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 918841536568459288) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 1130485979237498892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 1144019866924638272) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 864790088797028392) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044949476249747592) (lf 1130512368053829652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662517) (lf 129751902421006) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697059465) (lf 7527046280379342618640) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 8265105209906579554348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 828752501791981604) (lf 134704470319301) (lf 134704470319301)) (node (lf 3178761) (lf 135251071254566) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879239) (lf 7822203197156533583896) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495992472) (lf 9371864829330008408128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 942181) (lf 1130534361507938372) (lf 942181) (lf 942181)) (node (lf 3342663) (lf 7305739406784581795878) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 963857187447791646) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 7084333437505344225310) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1130531059214909452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893035) (lf 7231871349203642138632) (lf 893035) (lf 893035))) (node (node (lf 112710479093899) (lf 1144026468625399884) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 918844280247222312) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 1130493676490096662) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114783975) (lf 130851816718356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 112161863598126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 1130538757407031332) (lf 135804116164807) (lf 135804116164807)) (node (lf 3277079) (lf 134153572876356) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 9371810764144247308312) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 9371954905720602493000) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 1130537660177088582) (lf 1892515) (lf 1892515)) (node (lf 3342691) (lf 891813887195267128) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208351879) (lf 117653516083240) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 8265006123018195828766) (lf 3825541159) (lf 3825541159)) (node (lf 57729259987013) (lf 747682759824424974) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 7674737322161552801800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980775231620) (lf 6346364587667236257808) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362461225) (lf 7379481350381815316524) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898083468) (lf 1071941933532561430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023609) (lf 1062930883168370708) (lf 2023609) (lf 2023609))) (node (node (lf 99516339658901) (lf 6420169582758764707864) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 7822284277342989189172) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565912) (lf 1130534359494672422) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326245) (lf 15972810840) (lf 3326245) (lf 3326245))) (node (node (lf 828746454143238280) (lf 864776894657396764) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 698140414741495816) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 138004547862616) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 1071964470836396100) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 878300893047848976) (lf 8781713156148537688168) (lf 1204359)) (node (lf 1288063580368977934) (lf 8265006121918684200988) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 1062934733338279944) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 1130538762775740532) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187435657) (lf 11678277678) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 963864884028997672) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1130485979774369812) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662547) (lf 738667310608580620) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 819734300642836496) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 7896107278036934131756) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 15570526312) (lf 14295916691) (lf 14295916691)) (node (lf 17047486656) (lf 127554355527716) (lf 17047486656) (lf 17047486656))) (node (node (lf 30238650327059) (lf 1143997876691861528) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511025036863824265240) (lf 117659958689846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008927826794610844) (lf 1130538758749208632) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 1143997876692082712) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 783713199668396062) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747322053) (lf 1130493675819008012) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 127552476479496) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957888523) (lf 13423370312) (lf 24740957888523) (lf 24740957888523)) (node (lf 846771849111306380) (lf 954862082686615592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 137998642118676) (lf 15772246155) (lf 15772246155)) (node (lf 134705544077493) (lf 1062927584633487374) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114358941237388) (lf 7084333429808762830864) (lf 114358941237388) (lf 114358941237388)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 891802896575283236) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293449) (lf 12348751928) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 7379508360984463310872) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 139650862661696) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1130538759554515012) (lf 843843) (lf 843843)) (node (lf 3178841) (lf 8707691956389057855526) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4764803079) (lf 95668450738216) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 8264925058224903012382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 1130534357749841932) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315497005) (lf 8707610875103090622472) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787525) (lf 14362894422) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 1144024264971190312) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1130504671606538262) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 738671708655091732) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 7527172381168909221904) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211594469526) (lf 1130511269750145062) (lf 118211594469526) (lf 118211594469526)) (node (lf 3375389) (lf 127556637229126) (lf 3375389) (lf 3375389))) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 123159530176596) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 138002668650576) (lf 1990851) (lf 1990851)) (node (lf 3260777) (lf 8560226100085774745656) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13356032135) (lf 878297596391964716) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 8265060166213724373022) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 882790748645785614) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017663150) (lf 8781541966586139164680) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 81604190059559036492267526) (lf 7822104113566684741648) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 532527) (lf 6715425585324827770924) (lf 532527) (lf 532527)) (node (lf 53331750395921) (lf 1107970730551590934) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443580601) (lf 114359276273686) (lf 16443580601) (lf 16443580601))) (node (node (lf 117110136316053) (lf 9371648634557661675544) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 7527172400960118521908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 1130538757541249062) (lf 1810643) (lf 1810643)) (node (lf 3309863) (lf 130857453863016) (lf 3309863) (lf 3309863))) (node (node (lf 101165338640520) (lf 963856087935942684) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592311) (lf 738675560167014408) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 138005084799064) (lf 15638241445) (lf 15638241445)) (node (lf 3391869) (lf 8781713136357328388164) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 1071965570348023878) (lf 155653)) (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1130504670667014152) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 1130534363923857512) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760533807327459983364) (lf 13087637548) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 8265096195010743402526) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 1130517865209397262) (lf 57729796874309) (lf 57729796874309)) (node (lf 909421) (lf 1071931485487562760) (lf 909421) (lf 909421))) (node (node (lf 96216999387271) (lf 85771570872336) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362444817) (lf 7822230229749414133804) (lf 4362444817) (lf 4362444817)) (node (lf 123709085556937) (lf 16845684774) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056427) (lf 6789140491931134230550) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 86871619387416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 8265060178308352278580) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 936849887965347896) (lf 2056403) (lf 2056403)) (node (lf 3359031) (lf 135255903092846) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 954870333050617872) (lf 1597587) (lf 1597587)) (node (lf 104464276209806) (lf 112160655638556) (lf 104464276209806) (lf 104464276209806)) (node (lf 1614019) (lf 1130537656016338952) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 81372987424776) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609030) (lf 12214362166) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8633859947400709554314) (lf 900815587817930792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 747682760227078164) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 954842291477217296) (lf 5435957263) (lf 5435957263)) (node (lf 64324987412517) (lf 9371864818334892130348) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 16846274670) (lf 64327403610181) (lf 64327403610181)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301523) (lf 7895981166252251250712) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719513) (lf 9371909859828724056118) (lf 106115288719513) (lf 106115288719513)) (node (lf 712735) (lf 107762542116932) (lf 712735) (lf 712735)) (node (lf 3293509) (lf 8560172045895129923620) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 918841536836894748) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 1008893184392364062) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1130511268005314572) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 6789140484234552836104) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 13691805772) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 918834384642424872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 1130534358286712852) (lf 59928820162573) (lf 59928820162573)) (node (lf 13798732086116386390102) (lf 101165002326036) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1234013787166769171) (lf 8264925050528321617936) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 134702591025317) (lf 8264961095818015064110) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 1062939682415673380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 135252279214136) (lf 3162383) (lf 3162383))) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 112163608428616) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 1044943975603830854) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 9002902911963730853926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 109964249595944) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 8264961087021922041886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 698139315632504846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1067481769849749676) (lf 8781478916191355863048) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479093893) (lf 963886874261880899) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 14362001448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 936833944711200790) (lf 121509793800333) (lf 121509793800333)) (node (lf 140204310192311) (lf 828743701202665492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86321931657363) (lf 7822338300747308433424) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 9371900848231422787630) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 91269867700262) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 127557308317776) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846089) (lf 711654505716105244) (lf 48932092846089) (lf 48932092846089)) (node (lf 499765) (lf 9371954912317672259668) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 1071971070926241872) (lf 7047258181) (lf 7047258181)) (node (lf 3178869) (lf 8707755023276515573828) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878285499884830736) (lf 9003056051943247773766) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 7084360458003596869660) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 1130512367248523272) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605869320014209028) (lf 1008900885470511148) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7046897705) (lf 783720896249823272) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 1130531059349127182) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726417) (lf 90169349013516) (lf 7315726417) (lf 7315726417))) (node (node (lf 6420178585566483398790) (lf 7084261372214724771856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 532521) (lf 8264961094718503436332) (lf 532521) (lf 532521)) (node (lf 123159329734856) (lf 16845930564) (lf 123159329734856) (lf 123159329734856)) (node (lf 2089087) (lf 8560181045397803286550) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957683957892) (lf 864774695634141208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 8265105214304626065460) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867216195738) (lf 1044936279022436408) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3359035) (lf 747687704002871332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 774702703288090648) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 698139315498287116) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 954868679756505152) (lf 2885787659) (lf 2885787659)) (node (lf 7315234853) (lf 963865983540641832) (lf 7315234853) (lf 7315234853)) (node (lf 936859236700815496) (lf 882790749048438804) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7852433461) (lf 114358739402766) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957257) (lf 6641602564839673528336) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864341) (lf 139649520484396) (lf 64325255864341) (lf 64325255864341)) (node (lf 1531287650886656068) (lf 16846340214) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 3482023) (lf 127554489745446) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 6715398552731947221016) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526453) (lf 9371846814931498893376) (lf 12953526453) (lf 12953526453)) (node (lf 15101305041) (lf 1062957274601717828) (lf 15101305041) (lf 15101305041)) (node (lf 3227975) (lf 1062939679261392932) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 864777994370547742) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8264916051025648255006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 85221547114508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943787) (lf 8781388844198808289288) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 1008918477656555596) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468943) (lf 918839882200645672) (lf 7449468943) (lf 7449468943)) (node (lf 1495254455284244492) (lf 10403102742) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 17114783987) (lf 9932832788) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013723795) (lf 7084369458605781860368) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 8265006131814288850990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1098968479434702884) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 127556503011396) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551489900678) (lf 7822284261949826400280) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 139651399532616) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 1071965573368102982) (lf 1925351) (lf 1925351)) (node (lf 3539297) (lf 8707908129171172032550) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 1335336) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 105563719991326) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 16845488142) (lf 1646665) (lf 1646665)) (node (lf 8523735147) (lf 8560172030501967134728) (lf 8523735147) (lf 8523735147))) (node (node (lf 7526974222789667537028) (lf 1144030866671910996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362461229) (lf 1144037459110920232) (lf 4362461229) (lf 4362461229)) (node (lf 8707800064226900869260) (lf 1044920335768289302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896681) (lf 891794095985967124) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108525670547) (lf 139647641436176) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 8264961099116549947444) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1062940781927301158) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227941) (lf 135253889826896) (lf 3227941) (lf 3227941))) (node (node (lf 101715094462613) (lf 9371657643955939688476) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 1130481580922486792) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 1130538760359821392) (lf 7315693605) (lf 7315693605)) (node (lf 3277175) (lf 8560226106682844512324) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1335429) (lf 878296495001272336) (lf 8781695128555888640080) (lf 1335429)) (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 137997836812296) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 1108016360619688046) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432581) (lf 900815593925050414) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 918828887084204072) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 1107970730014720014) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657385143260479568) (lf 9395961868) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 783713206245908614) (lf 9371657637358869921808) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691421747) (lf 8265006130714777223212) (lf 3691421747) (lf 3691421747)) (node (lf 123159329702032) (lf 16846028880) (lf 123159329702032) (lf 123159329702032)) (node (lf 2089185) (lf 108862657576996) (lf 2089185) (lf 2089185))) (node (node (lf 30238650343447) (lf 954846689523728408) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638497305) (lf 8265006136212335362102) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832804045) (lf 1130534360702631992) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 9002758795676143108132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9371900838335818137628) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 10403020812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 108860778528776) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 918844280247222307) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 900818886352863272) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249731208) (lf 936833944576983060) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443547861) (lf 130851414065166) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697043081) (lf 7822194185559232315408) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593222676) (lf 9371909854331165917228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 1130504672546062372) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 107764488110136) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 8264925054926368129048) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 116561118134336) (lf 516147) (lf 516147)) (node (lf 827459) (lf 1098986071620747332) (lf 827459) (lf 827459)) (node (lf 3457357) (lf 7674674288259443916838) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006706695) (lf 1144001175226966046) (lf 1006706695) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 95668115193886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1062934733606715404) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 7674593206973476683784) (lf 893005) (lf 893005))) (node (node (lf 112711552835723) (lf 14227767363) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971407) (lf 13422362664) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 747682760361295894) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783959) (lf 134150351650836) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944596496403) (lf 7822284257551779889168) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 7822338317239982850094) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 828753601303609382) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 135253084520516) (lf 3326231) (lf 3326231))) (node (node (lf 31337759301653) (lf 7822320290746845429784) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 116561923440716) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1107994370387132486) (lf 1990891) (lf 1990891)) (node (lf 3408231) (lf 8560181064089500958776) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13355835527) (lf 117660831105064) (lf 13355835527) (lf 13355835527)) (node (lf 2751782921) (lf 9371810767442782191646) (lf 2751782921) (lf 2751782921)) (node (lf 40136939708425) (lf 1130494775464869902) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017663206) (lf 891787498916200456) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7527046286980976582788) (lf 7084234350616960499728) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3154452497) (lf 95669054717996) (lf 3154452497) (lf 3154452497)) (node (lf 1712209) (lf 1130534358420930582) (lf 1712209) (lf 1712209)) (node (lf 16577798329) (lf 90170020102166) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108525703317) (lf 7084252369413516525592) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 7896071253637961613364) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 1098969578946330662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162407) (lf 16375513176) (lf 3162407) (lf 3162407))) (node (node (lf 84122707067016) (lf 918820090991149084) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 1130485978969063432) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 130852286480472) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 1107993268392230980) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 819734301515366416) (lf 1335431) (lf 1335431)) (node (lf 105014031999119) (lf 9371810766343270563868) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 1130533257969762312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 76974940848136) (lf 7986798631) (lf 7986798631))) (node (node (lf 684626317392527492) (lf 13087653934) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772000427) (lf 1008900880973791272) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 10403086356) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662515) (lf 891789697939456012) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 864770297587630096) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 112161729380396) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 16846225512) (lf 16309215443) (lf 16309215443)) (node (lf 3162371) (lf 129753378816036) (lf 3162371) (lf 3162371))) (node (node (lf 47830836371475) (lf 6420241640352802766872) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511056563710483300376) (lf 123157516910646) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 794711) (lf 891820488761327684) (lf 794711) (lf 794711)) (node (lf 3178821) (lf 8707691955289546227748) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 89620666974236) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 864777994169024542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 747682759690207244) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257865) (lf 129751499767816) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 954873085252239432) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 1008905279020367912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 1044920335634071572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1103514964915290292) (lf 82473304375316) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114358941237384) (lf 7379481334988652527632) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322573477) (lf 8264952088618760306734) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 1130512369127571492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 127555697705016) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488007) (lf 98966247473176) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 7896161332227578953792) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 936857584546742342) (lf 843811) (lf 843811)) (node (lf 3211609) (lf 8781478932684030279718) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1543626759) (lf 107214061027368) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 98966650126366) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 1098963530625744908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307900154029) (lf 9002758780282980319240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458745999) (lf 13690830888) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 882790749182656534) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577650871) (lf 8560027921910960783380) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 109960827043856) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 123156980039726) (lf 34638441930791) (lf 34638441930791)) (node (lf 135254360342678) (lf 891803996086911014) (lf 135254360342678) (lf 135254360342678)) (node (lf 3391773) (lf 129755660517446) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846103) (lf 139648178307096) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 139652204838996) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 1044949473161969744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309929) (lf 8707908139066776682552) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7305658333200028598407) (lf 864785690951942188) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 116558836432926) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 1130511268139532302) (lf 57730333745223) (lf 57730333745223)) (node (lf 139654017630382) (lf 936823495189987336) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9961448974183116652550) (lf 9371630615761105649680) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385041) (lf 7084360466799689891884) (lf 385041) (lf 385041)) (node (lf 5436448785) (lf 1130538756467507222) (lf 5436448785) (lf 5436448785)) (node (lf 1908921) (lf 10067050518) (lf 1908921) (lf 1908921))) (node (node (lf 99516339626117) (lf 711652306692849688) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 109963242962996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 882806692436803640) (lf 1810635) (lf 1810635)) (node (lf 3326247) (lf 134155988795496) (lf 3326247) (lf 3326247))) (node (node (lf 101165338624136) (lf 1008892084880736284) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362592303) (lf 1130493675550572552) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 138005219033176) (lf 16443613413) (lf 16443613413)) (node (lf 3416479) (lf 936857580050448454) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 1098987168514900038) (lf 90119)) (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 882790748243132424) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 1130537662458789992) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605864921497911300) (lf 954857684640227372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 9371900839435329765406) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 85221681332238) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944145) (lf 8707908112678497615880) (lf 7449944145) (lf 7449944145))) (node (node (lf 96217938927759) (lf 9371648630159615164432) (lf 96217938927759) (lf 96217938927759)) (node (lf 532525) (lf 7896017206044386557996) (lf 532525) (lf 532525)) (node (lf 114912724066449) (lf 12349300792) (lf 114912724066449) (lf 114912724066449)) (node (lf 25502318652) (lf 7305649325995941199894) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822122132367603810436) (lf 8264852997332330070040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813353) (lf 123157382692916) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1130517868027969592) (lf 1728667) (lf 1728667)) (node (lf 3178809) (lf 135256305746036) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 963849490866397200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 8265060165114212745244) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1107970729612066824) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 82472499068936) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609028) (lf 918841539252813888) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 918829986595848232) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 1130494775867523092) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679253) (lf 101164599672846) (lf 7852679253) (lf 7852679253))) (node (node (lf 1140957193) (lf 963849490866176016) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412501) (lf 116559775957036) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 16375832692) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391))) (node (node (lf 100615582834835) (lf 8264916047727113371672) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 9371954895824997842998) (lf 12953526455) (lf 12953526455)) (node (lf 1040415) (lf 138001863344196) (lf 1040415) (lf 1040415)) (node (lf 3342661) (lf 891802892078989348) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1144001175226744862) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 891797947766325260) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726091) (lf 738665111585325064) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000833945388945089052676) (lf 954875276826345539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 12214255656) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1130537656821645332) (lf 59928551661581) (lf 59928551661581)) (node (lf 13798732086116386258998) (lf 107762072190996) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10134659219) (lf 9371729694952907980816) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 9371765740242601426990) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653250196) (lf 1130533259848810532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211535) (lf 108864805060676) (lf 3211535) (lf 3211535))) (node (node (lf 7895918115861830975622) (lf 8264961083723387158552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 116561655005256) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1130531063107223622) (lf 1990885) (lf 1990885)) (node (lf 3408225) (lf 8560226090190170095654) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 112155286634531) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 9371765731446508404766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 698140415144149006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307833036972) (lf 7305793433487435923464) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 112711552835717) (lf 963886881576763476) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 15033172008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 1130517865746268182) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805189939383) (lf 8560117993903508357140) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516071190675) (lf 116557896908816) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 9371909855430677545006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 137999850078246) (lf 48934106603545) (lf 48934106603545)) (node (lf 3359007) (lf 129756331606096) (lf 3359007) (lf 3359007))) (node (node (lf 10330428896601853558792) (lf 7084261378811794538524) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 698134917183275016) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 1130534362313244752) (lf 7047258149) (lf 7047258149)) (node (lf 3195253) (lf 8781541999571487998020) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1106053) (lf 89619861667856) (lf 8781713137456840015942) (lf 1106053)) (node (lf 846763051944411276) (lf 7379508363183486566428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 936833943771676680) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 1130537662727225452) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432583) (lf 1008913530458210348) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046766601) (lf 810742494416699432) (lf 7046766601) (lf 7046766601)) (node (lf 57730333810761) (lf 1062934733740933134) (lf 57730333810761) (lf 57730333810761)) (node (lf 893033) (lf 107761535320076) (lf 893033) (lf 893033))) (node (node (lf 711647915559436422) (lf 7379409277394614468624) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 335889) (lf 7379562415175108132908) (lf 335889) (lf 335889)) (node (lf 1008921229187940496) (lf 13288824902) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783983) (lf 91270471270436) (lf 17114783983) (lf 17114783983))) (node (node (lf 7822230220957885309060) (lf 900803493189976088) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772715033) (lf 9371954894725486215220) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 1130531062167699512) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 8560036937906308562980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 864774695835664408) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 139648446742556) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 1130484879725854732) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 963875879145463872) (lf 9597722763) (lf 9597722763)) (node (lf 7315234829) (lf 1008901980485435432) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 1130511268542185492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13724904574675183108148) (lf 9530179598) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724190736521) (lf 7084324422609508073488) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7896161321232462676012) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531272257522401300) (lf 747687708499165220) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3514795) (lf 129753513033766) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 7379481339386699038744) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 112163071557696) (lf 12416622745) (lf 12416622745)) (node (lf 15101296848) (lf 1130533261996294212) (lf 15101296848) (lf 15101296848)) (node (lf 3260743) (lf 8707908128071660404772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 918821190502998046) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 9371720695450234617886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 137998105247756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 9002749773083725561864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 1008918479804039244) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 12885426216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495254455082844172) (lf 16845553686) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9371810776238875213870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 1130537657895387172) (lf 65426915254295) (lf 65426915254295)) (node (lf 3277077) (lf 129755526299716) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551422750854) (lf 7896071238244798824472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 7896161336625625464904) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 1130534361642156102) (lf 1990887) (lf 1990887)) (node (lf 3162467) (lf 7305793459875714990136) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355786375) (lf 1597480) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 7822284265248361283614) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 738675560569667598) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735087) (lf 8707745983091911983112) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 1144031961552699459) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154485265) (lf 6641611587432091074604) (lf 3154485265) (lf 3154485265)) (node (lf 8707854109071898132620) (lf 1130531059885998102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896633) (lf 8707754996888236507156) (lf 16577896633) (lf 16577896633))) (node (node (lf 117110136283283) (lf 9371900831738748370960) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669463) (lf 7379562419573154644020) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 1130533259983028262) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260709) (lf 15570108504) (lf 3260709) (lf 3260709))) (node (node (lf 101715094462601) (lf 783712100156768284) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 698139315229851656) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 127553751547992) (lf 7852564549) (lf 7852564549)) (node (lf 3309943) (lf 1044942872669519940) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1597573) (lf 783715955024183312) (lf 8781713142954398154832) (lf 1597573)) (node (lf 8117414155484147122316) (lf 7822284264148849655836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 1044920334828765192) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 1130538762373087342) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499205) (lf 900815587818102830) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 11543085096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 1130538755930636302) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 774698303698042896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 9371810775139363586092) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229187940496) (lf 1269848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089153) (lf 114360215797796) (lf 2089153) (lf 2089153))) (node (node (lf 47830836387863) (lf 963853888912687128) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953443865) (lf 8265060179407863906358) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832803997) (lf 1130537659237564472) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 7305739405685070168100) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 954870333587488792) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 9371954881531346681884) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 16845471756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 114358336749576) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 918844288233209928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 918833285130780712) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1130517865612050452) (lf 15772262603) (lf 15772262603)) (node (lf 16443547829) (lf 135249460641806) (lf 16443547829) (lf 16443547829))) (node (node (lf 79724123619464) (lf 9371720687753653223440) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 9371954890327439704108) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 882795697320525860) (lf 134705007206597) (lf 134705007206597)) (node (lf 3227913) (lf 108863999754296) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 9371729699350954491928) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371881738282) (lf 117660629778496) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 827427) (lf 1130537660042870852) (lf 827427) (lf 827427)) (node (lf 3490125) (lf 828753596807315494) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543577607) (lf 94568939094056) (lf 1543577607) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 7822203200455068467230) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504451858498) (lf 1130533258238197772) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 892973) (lf 747672310840082440) (lf 892973) (lf 892973))) (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105872015) (lf 954873077803057192) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114783927) (lf 135249863294996) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190509587) (lf 8265006115321614434320) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 9371864819434403758126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1130504672680280102) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408153) (lf 114362497499206) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346069) (lf 112160387203096) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 139651667968076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 1130538759688732742) (lf 1925315) (lf 1925315)) (node (lf 3178857) (lf 9002902921859335503928) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 139646432993320) (lf 11208417415) (lf 11208417415)) (node (lf 7046766631) (lf 109961766567966) (lf 7046766631) (lf 7046766631)) (node (lf 48933703852103) (lf 828747553117241358) (lf 48933703852103) (lf 48933703852103)) (node (lf 1144045712696983726) (lf 8560181037701221892104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 7379382255796850196496) (lf 1171471) (lf 1171471)) (node (lf 385065) (lf 8264925065921484406828) (lf 385065) (lf 385065)) (node (lf 5436448841) (lf 1098963531296833558) (lf 5436448841) (lf 5436448841)) (node (lf 2007273) (lf 101165136543766) (lf 2007273) (lf 2007273))) (node (node (lf 99516071190661) (lf 7379400274593406222360) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 8265006135112823734324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 1130537658029604902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211559) (lf 16509747288) (lf 3211559) (lf 3211559))) (node (node (lf 101165338640532) (lf 10469310492) (lf 101165338640532) (lf 101165338640532)) (node (lf 12684992669) (lf 10402988040) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 138004682096728) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 878307490117713936) (lf 1597575) (lf 1597575)) (node (lf 855771350710796430) (lf 7527172387765978988572) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 1071941932593037320) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 9076428662987640897544) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379382255801213173892) (lf 12080144436) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 1144008871808172072) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 16845537300) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577880243) (lf 1062926485121859596) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 900799095143464976) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 7822338316140471222316) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 15838961772) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 134151425392676) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 7084324427007554584600) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 139650191573046) (lf 106115288719541) (lf 106115288719541)) (node (lf 1040481) (lf 1130512371275055172) (lf 1040481) (lf 1040481)) (node (lf 3195205) (lf 8781478931584518651940) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 878296495806578716) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 900806791724859422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 1130494775330652172) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241481) (lf 130851011411976) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957921293) (lf 1144024264971190339) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 1144013269854748712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 1130531059751780372) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543))) (node (node (lf 114358941221000) (lf 7527055287578597376016) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702322573461) (lf 7379517380278345973806) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 90170356072484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178765) (lf 129754720993336) (lf 3178765) (lf 3178765))) (node (node (lf 118208171532423) (lf 8264952076524132401176) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 8265096213702441074752) (lf 1548443) (lf 1548443)) (node (lf 942147) (lf 1130517868967493702) (lf 942147) (lf 942147)) (node (lf 3277145) (lf 7305793449980110340134) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617368583) (lf 100059182333987) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 8264952079822667284510) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1130537656284774412) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497500845) (lf 7231952413996934955016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780147877691534) (lf 954875276826345512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960662733) (lf 1130511268676403222) (lf 130306960662733) (lf 130306960662733)) (node (lf 140204310421719) (lf 7305658332095684329492) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29139004465157) (lf 7822320286348798918672) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254360244374) (lf 1130512369261789222) (lf 135254360244374) (lf 135254360244374)) (node (lf 3440925) (lf 130855172161606) (lf 3440925) (lf 3440925))) (node (node (lf 31337759285257) (lf 7896161310237346398232) (lf 31337759285257) (lf 31337759285257)) (node (lf 532541) (lf 123159664394326) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 1130531063778312272) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7674737355146901635140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 918828892922937388) (lf 1122313) (lf 1122313)) (node (lf 3825541157) (lf 117658348077086) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964745) (lf 891797947900542990) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144045712696983726) (lf 8560226073697495678984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87420906365067) (lf 702640709391581200) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362444841) (lf 7379508371979579588652) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 11007123492) (lf 6510223433) (lf 6510223433)) (node (lf 135256306679992) (lf 129752439291926) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108525670533) (lf 6346391613663047041048) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 7822320306140008218676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1130511270958104632) (lf 2056413) (lf 2056413)) (node (lf 3162411) (lf 135255500439656) (lf 3162411) (lf 3162411))) (node (node (lf 1286299) (lf 1144000075715117084) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 747682759421771784) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 1062977065811017832) (lf 15906676933) (lf 15906676933)) (node (lf 3441021) (lf 8560226107782356140102) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p32171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445615083d68d9744543cf46c78d9616e4363519b806245f28ccc2290c3e09628cbc629219946561178266a3270b2412b5191858e045a8c7c4230c36152c22e518d8832088a8c5c7dd0c75458e3ba9162a3131f143bd51878bc218ea8c2c73d0f221ecc22d51838c76460687c87d6a2ff0b2c12b517d884217bc2928436a20b109c24d9104a11f01ec847517b8a3215728bcc6990c0617728bbc527086d1e662128798a2eb0d948b151738c36154422e5171a2aa016c3ee916f81121cee3e2873a86ff01ac051437d86fa0f0c1bf50e5844e43928b1c22922c545b61638114a2d708a4164825701f61fae3bc87498fd61d228b4c013001e07128b3c00f038d4596114827904ae446404451638c26018c12c4463884e118a3a9c7df0ea50d5e03a846686a70d5c1dd8352a0e301ec8385161835e15728afc1750b2e15020e6c1cd1d8a078479d41cd83be079476641c9839a006c0e4515d845a012412449c1872a0e1c1c889c0a2b7456c7668f3b03aa3bf28add15b1d8a077475e515b83c6075c77b5159828e06128abc58f0b5d19a601080d3205d199e33485c50ccd1e063f18780a2ab184431d51538c0e09428a8c2b11609453e29a858ca29b103c1bb514b828e071a8a4c5c30b8a19da8a3c70102291ea63eb87f50f52116a11ec227006a0ac411e5145828e062a8a1c0af01dd440e1db91030ff144e60b6913884d318cc13451418812063a89fc111053602bc161513d884a163c2c88452a277109430184530b2e14ec81051398b2e408289bc3750dfd08560ff8214a26b02bc0765133840a07fc07647e78fee1f9a898c0af021d44be3878674a25b08c414d8026a223016c888512b86c20962894c409083d449e1638678a24b00742ee51238c3e116e211845aa243108c033845ca23f0c5c1eb511d877e0f4415d511b845e18bc2ee51198cf61cca132c62f00da099270fc12b025a387a88bc0870ed71dac88ac7f70e69444e33d87d6a223108c22d8087221f1ea43fa8732a21b006c010810ea2170a6416f51098a06248a883cd970652331a296c52d0ffe1ee63f987b8a20b01142285103900e1e32880c22720d6090287fc3dd083910d62108434a1fb108c22b50fb8ed243e63fa87a8a1ef43dc796826b1e3543de14182771e1d43d62c0858b09d52b0e1b08ac2a1e7089c11e50f1851623c2877c2df0cf1439e38190e6a1db10842f28485086943ae3a1876ca1d319e414c83d6a1cf1a6c2c650e58652179c01c823ea1c71794244863a8eeb0e6c3ba87f50f0d4386870812b023a3ab2870ce8b024a3a4a07ac147030d03c6078801101e940ae208902aa1bf165421d84eaa1bb0fa432d870884470804111418f85320b920c4c1890026063a053c22d008618141a2824e814b029c00780a4a1b701ac05250a1809e1132391c7350e430034391872088d701e423547598fe61d62005c00b00024282235c4270aae18c423550d9882e1c4a86bc5f9089543562fd8640a1a7179c11e50d1845e0992866c22f2199433e117863504c943361b58266a19714cc29b858ca19308bc3148264a147002c00090a2a18f1ae437f50c5809e062a861d0ad0f111efe01081c68e4f1c9c3df8574a183051c0e547138e021c4a85fc7df0f1509861178260a17b10941168051004d42ee28c858ca173148c2ba50b7893242a285ac5ff09c6114a831c0090002418a3a6c7f70e9932466498c910b1942ce85687d8a163181c028844e8f4b1f143d2506382c6418c2ba50af8f7a42b63fb876aa1571274854c6272131429e29389d4a14b05241eb4773809a0d2c0c5472b8e561dca05bc205016d428e2f2863b20c210da850c57520ca10da84fc7db213b1f7c3df509b816a043a232c42708c942662138466a12f18d41705095845e4252847c427211d425613386290c6a12c2849c021038942463228674a11f18d4233508d8c66099a845c22f04d142260a681c4a10f051c0e250858a0a16ba3b1c5930ec5420e1fb8212a10305fc0b6802682f305a40bc80268427165c109507f8b2a14fa83ec42708d541ee213863508d541b60ff906ca0f308bc31a8268a0ef1e843a1c7eb0e8541d60b187a30e9f1f7c3a75063a0c61d32839c7f70f3d41c631a8266a0df1c7c3e3506d8b320fc410a506b8f4a1f143b8506987de410a833c57520cb1e7c831c7f70f7903a62cc80e8a0c31e7c3fb87d8a0bf0804102810ea0bb1914331505b8f061fcc3ff50599ef21a147bd505785320b8282ac5cf0baa19d2829c5c30b8a19d2828c72f1005413e05c865120851f860c184470a8d1cb639687e0a09b0f9c81d504b87de107a824c3ab2045411e0728214a08b08c411983d6a0870a6416050418eea1fd43ce47fd80d20284008810e8eff40d420e475d8f2a1c7e3fe875c852f1c7c3bf8296844b042c112503f885210ac2c6503d82a61a942a0503b8cae1c2281cc317206f0a641f983d6a06b1fec3ca503387ea05cc810503187e60b02817c21504220fd40c5502d82f607f2815c201035a088a3ccc60308a119f63b4867b8fea1dd208ac67b0b9a19f2089c11300320452398c7310f311f3e38f87cf0b8140a60a38026a04f080411250258a3215023fdc7fd0ff51d9e4038766a0470fb420f40e983fe03a43b1c3f704291cbe3978762842707fc0ba8212a04307fc109501f87ba082280ec4b709d1) (ReplayFast.packedGroup 6 0x2b640cb8a3ea4870b2412b5241808a48fe2fc844ea47b0b243f5523b87e2408291cc7af213a15da91bc31902a148d65ad819f168148ce03680a0a2cb45947cd82771f1148c629f858309d53eae227844d0c0615023a7d22b1f561d3c5e4922f9e2a3c642a68ef4a45b14ec3cc522b80de11928e7c06f21a53eae7d5806f239d3eae7d590d3239f473c78b4fab9e2e48ac0378faaa4573c5c2328faaa45312e405b52199a7634f42c647298e521dea7d2c4c308691d3e3a792289f4317d4320474f8e9e486401f8fa51e2d1d3e0358fa121a64864022874f1e2d3e867d0922980d6486400981cb22e745cc0e34fa19e2e4864022803f1f423e9604a895d1d46047c7464fa180d611947d28fa9090a3e8290cc06b2432028c0f78f10a44f017c164861304ad489689191892331486678b806b08ca3c648e78f151792152c7908ad50eaa47d61398f0ea1db130c8764fa588f211bc7d2519380c2464a8b5d16b224547b62ff844ea39f3c6423b8f14a37b188c320871520a546ce0658026a327448c30f82c922d545e60a3914b039645ce2089026a2e30d64374512b8b2608423f5c0fd0fd6095a7d5d12b1f4e11e47d5516b8f661df412b5165851a09cc7c74fa38c5e43423a7c74f1f4e11bc7d1474f890611dc7d0400d8e9e0032895c48f08ee3ea2234c63508d1434e31384688ea3075c3a8504783ae473a81cc05f22d540be02c9164900f12048b847f783fe40ba3fac61322551fce21292188fdb11f48f647e380aa47d23f0c6230c811f7e02c91928fab018c8de47d3884a45e23e5c06723651f2621191728f8b089c86947c18b2a1f823dbc599208d08ee113823a8483089c1204239844e08e211fc227047d10c62108430886710842194439884210e212dc22904b50956114825488bb108c22e42578452095a112c41504491e6e24490388ecb1e6c3b241458f9605123dac7cb0f911e463e587b68e7b1e4439e47298f8a1ca23d8c7c50f811e3e3e287b08f0b1f8c3da47838fe61e0a3a5c8070f091d063ef87ec8e4b1fdc3a0471d8fea1c72310c7d50c4117063e985c0876f1e3c1db41458e960512006c72500191c7638e800c8e531ca400652238baa198a8e2c1ff238946be03091aea443164c2d7519980ce46628d4c47f23510d5e2138356a2a708b48a9423d8bda08f2891c0672245439614390e4a1431094850521f8812412a85ac4252169435e21290d6a19b01dc866521d8c5243523b1c1ff0ec5054610181508d471c0c35142a584620a92131c22f04c512f621484bc841f07fc107421183fe084210bc1ff042d09461168250849f08b4127424b845a092a126c22d04991136212844c88a71094229464f8e0a193a234c42708d10c8611983208a4310ac2904249845a0922110c2010441087e100821ea4370fac383444f884a113a225c42508951d5603b8754a3c318c48f0519780ee465a83cc07b20f142c621290b09d7301840338eb8a4331374227521787960f141bc44578c22108c8c18456a42b069401350db81fe009a830c48920c10b160f790da84b3184c114920904b10afe15f83bd0589419624d90988af345f48328578a42701bc83e5177891245da908c6312131483e05580fca07300ec8bb44e580de0b66316909885a717fc2724267881e40e2132c06d045e099431782d305b2099a906c323031546ee03691a48efb1e443be436984f646ea133c26706d20f5a830c03b21c641848bb520b80da028a895c27b22564826889863aa11b027400881108eab08bc1ba908c83431d540d05207845e0db431982628cd3166433451a5845e4692902c32302c545de21085e522ed480e2a58ad8a3ef108c8fb514f80f641ea29cc539229d48062fe8660886f108421b51ff845209628ddc2290c2646ea8fec61108b547ee08d808684d301dc117837504d141c61179070a3f300b40f08088a3ef153422e517f845245fa838c36b20e147d63099192a3e702c42c651f180ea41f28f7c127010d47b62f19154a34b18cc8d2512f8c8a44ba8f5c6470b1947a63228660a3cf1b2c04451cd83e247328f2d1190105478e313846d2131478621380790aae11a28efc5950a8147763138467884e01bc23347458fea1d123c6c8070f1a0eda3c5c78b0fbe1ce28c9c22904ea464a8edc5f50119476639e87910f6611662118458a3af175433c479f8842078c3cf51d5884e189c2508466a3a708bc83851d18dba0df23f7c1eb0145151e020809c8a87150c2bd85468f3f149c01d85750f7a1f043fb87c50f3e1fbc21b85b30d91473e0a18527034215d43aac7550f221f0a8e6c0410145472e36e855e88a3109422851c988b6471e07e87490f5947162cb8210a387171433c51c18b0615628dfc3cb05bd1d4601d8527028610dc0d0879d0fea1d428dec5b70b6246ee1af825889cb109402584e486830d0419c83d6a347016c8d18088a25708a489551b9868e06228dbc5d10ba6009a8dac2c7022146ce211836522e646648c4d1890f6146c621385f500961264272c4e7089d135627284d50b19154e2a9858ca35f185c22d51ad836a07ea8d5c6750d9a17728d4c05b231d469e24c86408fa31fdc3e885c08fd31fd43f4512b8c3a44aa046c6450cc9022e0458001011946961b68266a3471cf43c887b3224546863228678a18307b4860519f8c4619e28cec70f0229)) (q (ReplayFast.packedGroup 6 0x1ee4298514d84ba4532917c407245d4e5e1f286ad0e0d4e561fb80dd041e05940b8808f225a4dea9c9c5090b2216ba9c8c0d9019a009a9c7c5ff08a11e463c884c8a71b05ec2a0538b8b261d8c810804701a20594013505b87ca416c38353898c06113a9c3c59320414e1603982e4a7030fdc9c053838a3605429c0c59326b14dfe1d8841ea6f70374107937b05814df69bc82baa6f70aec0b893798c02093a9bbc5190ab54dd63528350a6e70374107537180e6009a9a8c5c726a14dbe1a1804d049d4d7e09d813f057601a49af536d880e4dae1d3841ea6cb10549b2536982b2082282dd05b06654d9e1e282bc9feb06048104325885e15947fa42b3864a0aca9b2c107204d4d8e08382e4a6c3414c3f047578c52098a0f3c75703cd4d7e02180a2a6bb18c423347918f22200a9adc4bd0b191336400878509994d6606e82148eaf1c7c3ab535785764d5614e8660a6a7013c8f653518baa1982811c407073e408a9a7c04d04914d362fd824aa697164c10a534980f21192887c05908fe187c044910f08b94d1e2f992bca29707ac8a5534584fe4cd29a1c1e30a4e00ec8338436a68317ec99fc04304994cf68e784a1036a028a8e7c4a1239d4cee96b832b21854ce602a812101054cde0ef92bb0ed6022a99ac03d25ae41ac8be420d808e06340ff820d0b1940a60389028a667052c01353318c3e095a997d2bd024e445a996c73b01154cae0a48320a4cf01cc9335329805e049c88b92faa64f499c16d81c1022d4c960f29323824e022a990c11922214c7e03a82d8a63b188c86a531b806207948f3d1e722f94c6609f8920a48f14ac9234fa380e63e8a98bc6130c754c5630990e2a62702ac12a931181f6066c390530f8e6619ec3f151d78b9e475a986c02d09164a7211cc3290471469e2fc91a6a5e7181c979530b850217c4197808326131dac11f52e3809a4b8a906c5f324194c1e007824e8d3b1a741905305a1a2099c8ca5303809a0d2412483f722b14c0602686050696093a97fc04b08994bf60909110a5f7179c95e52f98c0e0144229464d80564442152c64d05494bde0188088a3f700ac02a91faa5eb051c1a1818aa5e70144228518b8e76462a978c4970fe54bbe2f9929ca28717cc21a90f3097e0a9c8a152ed8bf2128c3f952eb80a24a4a916c04f24591fce02587f2a5d300c488852e78be24af2964c5f9259145fe30c917ea5cb0aac06452e38bf60d0c12752e180f642da96fc6190fbd4b5e19592d6a5bb01e485452db897e4b662f98434a59b189c96652d78be208fa7d2c5f31f494b5630b802b02524442327c4b70c9d4b4e3138640a5a30c5c1bd50c3a1860e6a94ac52725294b3e043911904ad4b3624e8356a59701dc94952c98932113a963c02b02364b1602a91af221e0212961c46f23254b062618ad2a57f01a409780af23694af601a82ab21e54aee01d92b9865208fa95bc06306be47fa951c03d08e64a8c11f527ba4f61f6295ac317081e0dea959c5c321314ac61f99042a55f038427652ad83520542955c06b03de028a954c04300da4a4a953c5fb04994a9613b92432226438a951d0ad0fb24552950c03d0be64a74194929f8f4e1cac11f529d8a4e10da94dc6b90a854a660f5809ca52f01ac050439d86524394861839ca52b17cc879906b086d4a4e31485fb25234654868824f04ce0932947c607049d4a361f7841f25170f141605289808a129405052878c0e0932942d1f70a9a1c9e39387aea50701ac0f7809ca503010c124527f808a028293ec06d013949ee856823ea4f301bc25080a0a4ef01bc8ea5275808a129c0504ac987060df41af8ac8a4e7127c050527180d20272935c17307ea1664810520d807a10dc11f8523241913ce309827d04ad13b6276857d09e5492e33d91b523320084925516b8c3e019c165916aa4d300ec93451b58c3e019c33d91b504ad499e16d862f2115436e0a390db22953e8e16d8fa2a4c718443d45239a4c643f28fbc06523ed3a8e34b917d0d921d043d145b38b663a8a917c3a5083d45e603091af059a471a78fc2a10bb93bd60a880268b6716cc78c4ec38a76114a3a7c2cd128116ce93380611e2e1154935806d0e9e11b4938842d095618a48689195058e0d6477a8ec32376465c790922f231e16cc3d7909d0ae2149478f4ef5824a3c5a761c74f24d6499c22a8f1700da49c421684ab00c211b493a92731e2248e40e881dd1d8645e477a527580da18a48ca835921a20b1c23685b324e71bc479045b380c2186c8c7854b0f561eb43d790730e921d0407e86c9000616cc27c8434a4e349c43a78f13094e3c6a938c6931e2d49be2e68660a4d749ac751526d8d7214f2935cf0f1e2e0494933874f08da49ac2538f131e32018489182c90f5a1d2407e80030f5641cc8be919304e63c4478fc6fb1e3d49ae3a7846d24ce464c13b8f1aa0ef17ac0558037055e032483b8434a4cf1d3c9338f170d263c6a934c5270865499e2508f14a4cb104c1eb5263a13a1eba91cd18f0a9648e21b4c06306d149861a3853ca4bf18b483e525d8b1e14fa92dc79d24b343e489151838c22116c2f29182a4af106481352558bca18ea929c59109d149463eb9154a49f179412c524da0e61f64871524b86b2072a761cec31e22078c78c52498bc618ea876c03721d9491e2f78436a48b066422e4a3f931e) (ReplayFast.packedGroup 6 0x14fca008097163e24046d093e9025624ca480c4a912012c7e15784c7163e24cca04811d025631946b68cb4a803161c2c08045008214fc2c584f11bc20abca0384c7163e502465c940105b232c2a04c5271a2d501e0228d0aa80b02ac08e80c8a803162c2c0842d08e213c458c53ef817a2fda9f5cd0f08e6346a6f0cbe7008a010c02093eb0d1e314437b8c2d1872310c1df8581079a161c62e83550a8a378205ec0bd1869280630f93f4817b02f43478d1a92031a3c6d4487f88da124c98f8dc482ab1dc439d9322817b049c157887b107e00a41df83d10582162c0ff8581079a21fc11a82270bda0a0495e87690ee21cec37b93ef09de2404211805b265e020c23a847b1b4237a40278355196a0cbc5008b01017a055438e49018b16160427786f7050217b495e87710e761db43a18769044e049c157807f00520efc1e882c1280e11b4a008083120204e498f9404920300a40ff89331202204c26293e9017a013c38e815519695006003805501921314a005407850217b495e87710e761db43a18127055e4cbc8fd8007019213149f48c831b7a126498f53ef90fe0a042f692bd0ee21cec43d883f0052081410090ab280e4cbc8fd805b00b231fc9f78d5ca80f1bdc14085ed257a1dc439d81270052501402d847508fe020c6d2804f1972077c37e8d88a80b0efc15783d10582374411a83bf0b020f342c38dc10916367402783551962150419785291609500ea018dbd09223702a01c47b08fe3762a00cc83263e36f2501c1ff140616042c381610a7e2c7a9ffc43513431b2c043487f9342049c157807f10f60efc1e882c110fe37fc48b86230b16160434886551e2e2a542788507134b17e4320487f855e20fc1df83d10582162c10185810b0e081485e804d0bf64d3427889a510fe092c2a293fd04ea35646528d75098e14ac58f53fd8caa2a5243fc2af1aaa35f413a887e934b0efc1e6838327f9268643d883f077e0f4416083cd134a0e0c4d0804d269a4ff637b83509343188c8ca8fa318de02ac4d053f1840a08049f7c2db022d26861458127055e00a41ac89a10e6a1ce439290bf0192131c69b804f194235141cd832d27db1bdc6a649a590f6188c09382af077e0f441608203040a3e8c8ca89a5217a4d3490e83a308da31dc6be9077898e41da4d2c623232a0efc1e882c10b0e34cc8cb91a519a2354469f855d0a9e076c1d489a49bc314ac1978b049b5b0dac8b44d45840608040e881df03a634cc668836b038926864d08d452645268609393eb0052162c2c0858708da351499c808318de016c02b921919a24b3423481b509de3c5c26289a09a8b079469f4c55809e328260dd3f9026d221602c917e9107081410093ec90ff131c54a487b8d0a348a41fc3bf07a20b046478883077e0f441608203078e08149f793eb10fe21ec17282e1045e009c41f88850d0a3162442c425098e342a41fd3eb03fe20fc2128c551a8a36b406084c3102a378409993f10502306a43dd3eb10f608141008117040608149fd822f11094fae9fe93eb18a94fbe44183bf07a20b042c58203078e160410284f1084a009c11782e127f24fec43d93fd27de31529fec2ab055e35129fdd3fb059a0b246b853fb8b1616042c38c73059632429fcc2050402045a9fbcd59059231ea9f7cc3d185630e416482ad10f5323e101820527dd220e64783bf07a20b04101820511060ab415793ef18714fd61028201022e417c1638119259d4fce88c8086a7df093411685c9004d220e1df83d10582220a440c3ff083921fe101820510fe220401353e9a7d213142608c42a7d3312c2638da09107080c1028883110b221401351919b92129c6ffcdff04d60a045ff4dff9a5e09d45fd4dc99b920a0c13b8d2e9b93350c1358d689adb04cc82f4c8f877e0f441608203040a31546478027045a35141558882991f0efc1e882c11bfe35b462a8205040210942138dad1b9200dc30f806727d2351415585f304d643cc3b4867b2486095c8c88c8ea7db04cc0864dff8b16080c2c08205045e009c21285c909e24fb462a8dff049a35126ffc4251b5a172431782ab1102130c6f093ef1bfe4fc414086410952306a9f8c2ab10b14fbe1418858a7db16042c5842509e24fb42c0858b084a13c4156865511014fb62e4842527da0abc44084c7049a34da9f6c24d187121ee101820510f621e401353eb855a30e29f4c5c904994f9e102820101164ce408c810f18551c9e2a58727231d092e1a2824aa7cb031410553e38bfe17f429e53e18efe1c229efc6dd038215729eec7050c9616329edc231045e0b7a9ecc597016a02bc2c683c10429060e0c1929aa7af06e40df8026a7ab146429f42e786960b9a9e9c425085213a29e8c4110382088a9e7c4b5095a189c83e53cd882206b410f53cb835e08829e4c1af04454f1e20881bd043d4f162c1855ca7870f9c05f820aa783191c25e4e4b9c963ebc13e8f90a77f175435e42e78c0a0942171c2e7078a0b8a9dec17523894ea61fa93a8a77705d429f53b9a42e0b829dbc1b303f540ce2c99032a76b037c10853b388120b829d8c63304c54ebe28f8150a75b010405053ab80e60982298c5310ffd4ea60b9820ea6eb054c9ba53a7881241229d2c36b00ee421a9d1c07704c14e860a9820ea73f037c836539d8cb61c2a9cdc6f30abd4e66356905a8a63))) (q (q (ReplayFast.packedGroup 6 0x50ac693541b9a464b346878617040608041a38549038e33342a68d16a12b4b34687805b040a080c85e8d0b00620f441e3820103a2021439a9073022e0b8490e90951a2e0ea48cd81fd2602349a859c5270e4d306e05e9421283642cc1cc80bd2842506ca14941f0bea0f441e38c1b1bc20b8260dc39918364fe4a16541f8a0e507c70c83d1078e0b94a16d42d21924feaa16c92b06062462a15d247233632e2a14c6670179509e30b9110a84b0a041458d32a843136c333541b8732307c5f380bd0bea0f4410183c7040a198c33385d70bb21734013941b28422ffc170861927f22fac055811d00be48f41398dff0496300aa10c399017a17d433386630b9a0f441e39420a1d743ac064541b87a20f1ca0d9421a842508e17290d0a8431904a0fc50720bd506e6038c230bde307c1e883c717fe0b8416593f917d6047402f941b17fe2fec6ff92bd0cfa45faa0dcc23180e16042c3804d17de1514320852b0a0e250a518c27f146150663788c2694631bf46014399817a19141cc8b8b14615056a0a847f08ea3692a0acd9d09163702a07c02f005630e25c5c5f50cc528c60038d1a85cf01341734399800e0e6468d48b18a920d1a40fc6230ce90e661cc88b10b0e188c1df83d1057602f4300822d0c8a0f3437b86a30bba19d431180bd077e0f4415d86010c8a081410087170cc21904283810f1c322044186881e9163188c05e8645077e0f4415d8601040a080c85e8581079a161c10086f50dda14f4458824f06a2505433a81fb0daa1b5c0e748b18c4608b400b91aa8733001c05e8645077e0f4415d8601281e081410190bd045a16042c38c07182e188c8558c0b18260e6401385dd009a090c5f7853f0a4e28c45ff80670de2304c60581ff0b0e309c2ac88b09463304c60581ff0b0e46547d186d117d6309c2ac80611163152c3938b8b02b228c21ccd0ab1816188c1028203217a180400b88b117fe46541278fa307460c8c5f580610de2300c1ac8c131816080c1e383cd0b0e0804613855906f6152c8c781c710ea1ebc0e8830d217e0e62458c0171826302c3008587049e506461385590a9621d4186827311620eb460154199826301c2c085870dea1bb4601853d184609cc2928870a81f081410190bd08da0b64a0787e1182d503e236940f08ea1f846e2540f88da1f846d44007817a0f4410183bf040a001ca079419283642f415d860ca83711b416c941b283b12542468da4a837302c2398c06a833001ca0c8c0f091e304aa0cc007092a124c6ec540f800e503c24a86891be9503e3448c1ea7cf1a246d8509787a20f1c1028201022e425c1ab4007800e345a9d2c055190d4c9e3448dcca64b310c306c5ff0c194bee16393f8a4cf184488851b9825a049c62550b3824e30d270cc121024e30aa70ac13f20bd3666055811d22f11db6315912e86db0a0c97d41ed887e009a003c203040a07b40038be7180e42f45fd828325f61a248568c1f0fb2081410190bd17f60a0c2f391550d26302c1b68c0e800f342c14780bd07a2080c1df81ff040a42f415d80071872179c017876d0fb21f74856873b047e4f9c19181d103b607846188c2d1aeb013c8ac476d840a080c85e8c390bce1a248aa869318b2311c625836d892e0b62003c5ff051e1db41b680068edb081410190bd0bfe1a243498d491e2e183626d808c86db179c97d90b32819001e093802b051e0aac97d93290d121db43b8800700b601643a1873b019212fc332836d0c8a37320f6c1ed01790db66ba862d0c6238521a3c05b08b907b6992828f03da1cd439d90730fba386487141eda64a0a3c30685e503da41cc3ec868921c650348aa860b0c260d1c6ba8c471b9a37546ae91fb06da499c63f4d758b0e081483e8d751af2157470a8c61264e47ec64a4d7588d644bc62c940f19e50d1e6c9912f1b3107b614780310bca1e6c21b917d0a46341c0f681272646021c0e8834700b207fc6ba91b919490d1e9d281ed83fe30b462e8347031207440f6808900ae30c29d2c1ff0402049c991808703a2076c02d9419274a06241a38cf6a83332c48388c98a82b080c0ff804d030d4c963068be7180600dc992828304ee2fec5ff94150f3645f45f79301184550568d28c270c1e161c3ce90f90d12307c31790cd17e615748fb907d18154c96992860f0c26309c8d28bfea64b00dc2f2820303fe18ec83087d917de41cc856843722fa4d1c2918c2317f60d1c026818c8c1b179410181ff051a183431d90610fb21f7483990ad0e76505c5f38bef006e4d1c21b917d17f6148c611804d06960632306c28d0c16183430794190e6a4c94a0b9414a83341cc70c54178062079499193e6a64b307c9928c589c33183c306860b0bca386460f9415a25e309a70cc031233610d425f94151c2244bc70c54158bfa1bac8f48e14a827191488d5261840607fc2c08587030e49840c254118bfe5022a07c1db26455036307863aa817090c15d540989b6113aa00c05b050a5002a03c2792803079404451b7840608148db53ef8d9a1bdc35153e987a20f1c10282010c4618a41708116a20314fc2938ade9bc318a43204b1f86c22ac20aac1550479280e216846d1406440421a49018256130c49940bd817a347a43dc3a3232920fe02b81d3010502f641f83bf07a20b042c585810b0e21ec05e8de1055e4fbc022804109e2) (ReplayFast.packedGroup 6 0x2a5442c8a9303da43d2173c0bb00560e648dc80070c2a10cc05e858b07a2080c1df85810b0e081445a82bb2432016c45b828b1bfe5094173822f232e46943d98cd10ac2354439e8551010a222c5908d45004e315487a48b78bea4b5445b48b58b160e642c08205040642f42758615040a080c85e879f895a2f122dbc2050406092e85e84ad243902ee0158399017a001c30a84330bea162c1018581040a0a9c155879f0e6a1ccc83990f901760b9c85e84eb23b6081410190bd0d1636c42578d93248e092c70842e78b1616042c392191a66016c2db9197234a33443e48d5081771e7c39a82ab054e00ac1cc91b9017a001c30a84330bea0a2c45a80bb25aa0b9c45bd05d1a9116de8918d2e85cf4b5483982a70056162c1018581040a42f427591db1b62055e43f8434817741cc15582a70b16080c0ff8581040a34ec85e84eb1b3a108421a85b70bde37441738cb113ea02ec0ab48b585160e648dc86150b16080c2c0820500b634ec85e84eb26311e7e15582a7073246e4003861508661e7c02d805900ae357469d8ce1191e465c0268d8119620a2c0ef808a8f3f00ac1cc91b90606021a257cd491b264b8c66144338b16080c0ff8581040a08046288c171bba371401591b908f6108c02d8c1b16f60aac6a1822d217a13ac2578da9143e22d445b80bb004e013465e81570e6a021c0428275051607440e98d690f3e36320abd0730e42055c2194b7b98a2305c6ee8dc52372306c02d847b0056162c10181ff0b0208146118d43045a42f427584af1b52287c58c88b7004e01341218cbd16f605640b080850d9610ca611cc1b00b611ec015820504020a0496a8087265e380c39a85b10e4a501464593f5022e0b6c6b44c1b80b611ec0158203040a130c6d490bd1a860a04609d32f10ff16c48884615800e346c43f8399017a18542fa86450c6a162c2c091a709d619825f7c22f1555185643f83990b0e42dc30a9071234a15749e790d28c2b478c30a4b5596aa36942438dd896ab122c2488da08c2b185485b82050406109c43f822f004e00a45aa8c411886313414594170e6a41cc8be86f718b92d5630a90b7040a080c213887f045e009c014839916aa36846c28dd90516505c39a907322fa1bdc6f44b558c2a42dc1028203084e21fc117802716aa1a2c6d84b5596aa1a2c6fa4b55898600a43458d930516505c39a90731f4a49a46a4804d1985185685b887f183e18546034aa78576199a30acc13040a080c213822f004e00a437886f723a641ec6138c2306b2152430a8ea292cb32e40f28ca890ff21fc8f18b55073225946078be7084e162c10185810b0e0814553822d217a009c2758c07009a130c5f7910118252a9e05e887f154e19141cc85f50b160f441df858105762a845ffc4eb0cc92a9e5aa896517fe0e645f3887f07a2080c1df83c7040a0b8460f82cb154e42f424c82bb17f60aac5794aa7981e2f9c2c5858109d6301c2618aa696ab25945ff8399181e2f9c43f8627017a109c2c583d104060f1c2c08587040a09cc6ff8c03045a42f497184eb180e2fbc29f8c130986149c55582e1183e0b2c5aa4aab8bea0f342c386450bba1bec37a86a292cb21fc1cc858b040616042c3820523722aac13a828b1bfe30f46b08d55217a4b8c2758d590a7e32946b284c30a4e04fc4b24aab873246e443f80bd0bea162c2c08c1b187a01648f28aab09d6425404387330cf645fc8f48c58a5bf021c88c917ea3cb306c1cc8c4b090e2aac6214c1b90fe478c60d4e1980b247948bf4d279f4202f260dc399237221fc05e85f50b16160455584eb23d200ac2138203040a306c1168027009a349c02c80870e6a1ccc839867b22fe37946d88cc3098649a46fa4d27983608141018427045a009c0268d611ab232942618d270e6a41cc9348d649a4f022c0f08d64983700ac60d8d611ab234bc9a3906b1f49306e0158059010e1cd439990ad0cf645fc6a493471b612fae6b08d591a5e130c1558b18955742dc43f4aa18c4e469a43fc4550732001c1e88203077e08146288c171bba35a4015812704ea01643458e03154236a485e82bb1a860aac48b813910fe4cbc2d893f49543016413a81270056130c24380870e6a1ccc839867b086a16c43ef825725f6322a4f7c13712310e6600383991a3522761458d8c8f3f36b46764399873202f41e883bf0bea306c15d889d17ce27bca108c0b183e185c1028203217a301c01b83d1078e19042368d9918262fac9fc82e1232a0d64a0c864108da152c7518c230df64c04601879f17dd27be60f8205040642f41e883c70c52189c31291b717fe0b8402682cb17de309c6058c070b02161c60985590a7e149c2a58b60913b507c69383d107320f1c172889d0c52189c9fd942904ea2aa244ed41f1a4e38641e88399078e0b941028203077e306c15d90bd212a08b405e85f503fe16042c3942121a24fec44e80270486013429f942904ea01644f78aa1010e2aac39981610cf6330c96f8c64a85330f46b88d5d1b3231ca44ed3fb1139508624e8640a83f081410183bf07a2306c15d90bd017a17d423692d32829349e1df83d118360aec1cc83c71a4e11b490e941b85c24fe284ac02b0062310a693d2cd040a080c1df83d118360aec85e83991a16343c61a803100b6049c84a941b0f561ecc839873d010e0a2c68386fb25c6)) (q (ReplayFast.packedGroup 6 0xa3449080a2943f11cc69d4921a36e33fc6818d07049e0e848ca48b5a7d6342a441c5d70b92141c33248599a3618561258007017a0f441df83c70bea12a432086230c5246dc170804311060aec9fd8aa907a20f1c170830315e90e66552830315e5092e00380bd0b1616041cc822f118213ac30a88b5049628046ee424b800e0e6411788c1116a368430a862f017a080c1028637232a092c3008043049e009c2138dbd08e6216414683a31b09216621384ab10c9092e45a8c4b073218547d18c83023a001c11788c11b4202f4322858b0b0213ac1e883bf03fe161c15d88591e2e0a0c1258a9500822484549842f0cca2a642fe8544940741ac21a48b58d2602f41cc858b0b02001c11788c109d6185450088b502560f4410183bf040a36a42618037143e109c013804300820aec6a18cbd055617cc5018b19090637ba50fc8c11b52080c1028dc508de23145e28963012e009a500c645114d22d61cc8615017a19142c58581000e08bc46084eb0d263144453c5f50cc118566898007073208bc46080bd0406081430a86010086093c8db8027232a408c4538d0b098630d2453c58b0b0213ac435830d114d185600383990c2a22d411788c107a20efc15d858b0b0213ac58e8a971402130c61c828318a128066d482831a6d22d615380bb10b222d4628868718b122d6155868b1a91216662582ab1e2d16de2db8c428c2b0f441e383990c52001c86882e5040a0804087822f0406216430a8097115721bc013485987a20f1c1cc8629000e43441729195045e080c1028201021e185404b802710b20c344554859877e0f1c9b54615873218a4693443399fe09fc683439987321e7c1cc8615077e0f4421982bb000e21646e488b5143e22dc5004a1f89364c7a45ac0071a2610cc1df83d1057621642c5858109d630d46858d1b090a22d245bc58b0b02161c62382ab2431216642c8399877e0f4421982bb1a26001c05e83c705be22dc1cc93fb1082372443c82ab11320db43b887a5140243b49fb4a01808a092a44ccc8b059235a243ccd2f059231ba420c645233d0e6645b83c707a20b7c30a83bf08660aec00381ff0732174c43c88410556031469d889920ca43d2480cd2f1b92489c6a143999a2622dc1e383d105be18541df84330576001c460839908da24046e48a8d055634dc2428d429203162c2c08587155242a448048c1840608142128045004d0e6668988b702560f1c1e882df0c2a0efc21982bb000e162c10181ff0b02161c10284eb0732009c4608dc914021284480c9011ab928066e4858b0b02161c8548beb120309ac90c48c192422a9245bc3c707a20b7c21988c08c2b10cc1e883c7116e0b7c30a88c1987a30ac61c826b11370b245544615878e0f4445b82df0b1618541df84330576344c00385811136287c2758a010986230459082ab1632025c4804b21825634bc75c8c6f0c3e02ac16491c89183080c10288c1004d287e1e383d105be226c1018205008a46dc01385d9143e19e49fd4a1f912a464442d489b840608142378a01008a46dc01385d90cf24fec44d4a019a6e31ec6ac82ab05922bd245bc3bf07a210cc15d8d13000e162c2c08c350f3e216445b84eb116a11e42378da8916b372409581ff116a24849608d0a9243025c47f8921018a245a45acdc9116922de6e48045116b33fc155824a90b302f41df83d108660aec00385f527d2476c87a84a70c811e7e1e883c7283518561df83d108660aec05e858b0b0210942e485d717fd16de1558d368867344c1028203217a162c2c084eb000e30d41028203045a010c01390bd1a1616042c384c310d6340c13b82731a36341c971853f1a2e327429388c88733109c687424b8406081442b8859004d02ee0218c8e800f0f441e3820504020e6405d8c0f2372092c6f2800705c2358408b82cb02722502173c32b151d001e1cc80070c2a10cc314824b07a20f1c8688e1505c9092e1cc80bb181e001c30a8433040608141738275050235841258f1685cf1e7c05e8645000e0e6430a84330c4619e405d8c0f1b7a016c17383d1078e16dc16f8a011ac116de05e80070732185421983d1077e222c2db82ba911719145c5479f8732185405d9403181d07b613a861f222102ee0f680bb05cf080c102940f217a425205dc1ed0c2a02ec623847b073246e405e800708660b9c30586170c3631648978c6085cf016c888845b04ea0a0414587b3187a30e4620873d25c6465c0428c2d03a630c205dc0070732185421980bb09860b9c25f80bd0bea1a2c8f48db085cf07b40158399237202ec25f80070c2a10cc05e83d104060efc10290bd0576476c34584f71a923734140805b182507b605d84bf000e0e6430a8433017a0f4410183bf040a2f9c2618c07217a0aec8ed868b183d02ee1cc86150b16080c2c08205017607b45fd90bd09d6302c1028203217a301c237879e83db02ec5f386151816001c1cc843307a20efc2c3823505560aec0f6827f1bfe300c8cb91a517e615846138551165107b605d83bf07a208d415d8be705562a5a05dc3990c2a500c1cc91b9000e18542198203040a02ec62381ed04ea0a0461e824b187107b602d8203040a07b461c90bd212a310c0abc0870e6a41cc0ab41ed817a17d41e883bf046a0aec345905d18b102ee1cc80bb05ce0a041df83d1046a0aec101820510ae) (q (ReplayFast.packedGroup 6 0xf1c100911d281e183404387350e6642b487c88b70846300c16382df04ba0b9403b80fb1a8631446458ced044e4cbc15580ab0e4216c451c819d08b903ee21180bd000e014c05d940f010e1ccc3a290f9223a184422e8ca518de30e466880ab01f606740cf885f0e39329605e800700a602ec3088d1f26521a4c9749325189522de6e288b70f8a34ea306d11d18ee3714249848d1b7a3674306932698ef120423f8dee980702ec88e8c02984f31bc8d78d4898072a5c1788aa8913b02f405d889c97f7125ca084a319ad21a246b849ef892e21ea0cdcc8319ca312c6b088c1005602ac164819a918347ec61a489d8272248a437c007078e01d41e8807b05be02f403f80bb10de4fec4f7487b89b642c2437c3c7000e01d41e8807b05be347c3a3c6450c5a19e239bcd610592320a05dcd1f0176230443d87470496001c03d80bb11821d1c125800710de21ec039807707a20f1c2c3828f1b8a33b46458737192a0b9470185611c120b346134747851e0a046a147378c8a02ec1e6858710f618bc43790cd051e0a046e28c8b19da350c211805b02421804125800718a2007c007802b0156446c127824d06860d141538cbd0d46074c0a19207058e03f43a387490e4a1c843d68737280a16f46018085097e36a423690b090df0a3c44e40bb8bea28c4116824b000e007c5fd86250176218e32291aa817702ec5fb8ca510c60a2c6c94863817628c45fb8ca510de218c236921c90c728c4125800701762fdc652886f00e601ec431828b18ed329637a8bfb97f6218e05d8a3104962fdc003807710de218c0038071078e01dc1e882df017a4fec09b894097f72fec05d8bf70c521bf44374bfb8dfa17d4518824b000e003c127801f01762fdc11683d1078e0f342c3837b10de01cc13182e50c8a177435986a290df09d4437424b8092092a518c0bb194a2fec05d8a30994b1bf4a124c9587a20f1c90393852349323e2e6866298ef336463b8d811b1231040ed92c698ab17fc2128d3f092a08bc2c582030b02161c102804f17d6009c90c80770c2233440ed854d23ee1ebc84e90b9271e114c26d84b2983712fc33348c181762fda219c1b503ed092e30082b9049902ee4608d0300da092c00380bb0865230612582731a0d0dbe25580a08497161c12581d103e207bc1b78c1b045e4694460855d18aa323c23488b5199a343c68b8c9d1a1634ac03290b2991f08bc46081ef03e2080c102846d013246dc0139195084e0d646668d0f193a01946858d170a9a411a62ec4e12265315631483a923291bbe377855c9887417c441c12f000d0dbe12581ef00d201b403788830b0e156c1e883c7079a218c37a82e907020dbc6818c4318fe37546e68dc1059e0d942a78b429887348c1008c31190e32542a68365173530c61678c1fa46a29521b7c3d1078e0ba42c3855b19d2319c66a8ce119e633ec2a582cf16b5092e1e883c70b02161c125836f001e01a4036806b05be3354633827704d60b246768cd125c6029c60f8c9919ee151466e852b16b10dbe12582030402001c01f80a3236e02ec6218ccd038e07141b78c30988737248668cd1050633b205dc2b9017530c62c38c1789421562125c24b13bf003c01f8006924317d496945d9840608142eb85d9004d092e49089df1862092c034806d00de06442c38c16849730c449089df0322161c051809d049604bc6218dc90942305e2ad9261182e09ac2d94c438322080c2c38205045e469401384270ac216cc14186fd1a3530c649089df1862028c460822f232130c60c883d1078e161c034806d00de0b7c6e488630dea15842d9826b27f635746bc8c278aa22d6a490c9df0c0224841264c238c5619e260fc5810b0e129c2a0938e92430ae40038069078e0f4403682df017a24844318c1f27f602444a049219242001a60fc3d1077e4d7c05249df93be04d4003806d18371bf444149df8c2a06442c08587014a0274254849f00da156c930853f182e09dc6d48cbd1b8a277c6f74c178b0e160429f81910ab635946ae8d59194a277e2a6852703ae277a609c6cb23f1302e1638c0a981f07844034c0b8cf6095a0cdc19b0e65301e13a82c903b20d7c99c911904a9300e23a845a97ff04d401f80a097e709c456a4beb84060814117807b004d2f9e2f9803d16f7445c8794b2184de021a58cc3430a811fae16786190fd5066e11487450cf6095c12a80fb0b76066c38e4af3801e045a555cde522fe358254cc3eb0e112a5603d90ce943f4fec4a04a0382b62d62490c06d1107346c13b8d0290f709d41478d6890df0a2c6aa486988f64b52431c01d003e188c55548598bea1f820b1c36516850036006816290af1b542ac45b783b6153488740bd800e30d408e812718d601a45fb4007817a001c12586150b6d20f601e85f314064d1a407c05f247918562ff8045094a50222dbc8590c2a092c00383d1077e21bc116822f0576372442b85b7101e0aac6b6822f187a0f1c9ed8c2b0592216a407c1ff107a174c1168c39018a02fc434880f0a0e426450f886290df001c43780410052216443d8c351a1632741b687710f4a45dc68b487b808633fa437c859000e080c102802710de0a34141827710f602742e4892090f721641028203004e21bc13b828d0b9246dc1258007017a0f441df8a9511060aec1278d0710f6340a54ac2770506) (ReplayFast.packedGroup 6 0x193402c86270092011c0258029002a003c00b8d1f0bea02ec5aa860d0fbe328465a812d010e2f9c39a8733054e41cc33d92d922fe12fc8ed8cc28fbf012c5aa8059009200a405d8d1f0fbe1cd439990730cf645fc3f1812d12024c3421a8d3f1bea12fc5f382a723b524060248d1f0be61c746a447e39e2e4bbc6ec47df810e47e40968dd88e3b17d434cc6450cc2039c331460d96aa016405d8d1f195a34dc6d08da50c1a04b48fc8e1926161ccc6d88db50cf619142ee86991b7218743ef93f518f514ee03e800f215614ea366c1e1214d14ee29d807d001e001c0248047009602ec38e812d0dfa1b3238ec07d001e001c024853b1a06012c01480bb0e3a1f8c48081e101161cd483990ad12ca35f49778d3292cb003c003804b009200a44b28d37248e4fb24b2c0bb10be4b5c37b8db49203369469f8d89118317cc99b485f8be64aea3f1c587001e189c00b8d1f232e2fbc64a855d20f51c760078007008e3272366cda1196a3c5c6c292a11bb11936313849d1f4118360f08da48a77003c8f1807d9a3e01f429d846d05a6507468d453b9a3601f468f81ff040a14ec349864d005200c401787cb0c1a03cc480885e8c9b1a4c29d807d1a3e1b3438e87e30c9a1c7468f87cb084e02ec5f593f10096011c0248c7b195a34dc02a81211b4a021c0f08735261642b44b28db48fc701f429d86cd084e1f8c5f5804b27cd1f8e03e853b0d261b3438e80bb1a3e1f8c48086891bc91f8e6ac88c100b231ec09087e3010d24062ff92f08fc74fec480471d9a3e1f2c05d800f00a601ec03a91330fc604645fd80871ab24c3c63d46cd8d2614ec03e80bb1a3e0f440ff83c7040a1b3438e800f00a601d416f87e309c21d1c62e80f302320a9c15c808717ce21e448047e38fc6358238ec6cd0d2614ec03e8d1f0e3a19363268d6100b2302a326c3d1078e1d1c32682de9817184c60547e3990604849f987e2981702ec68f83d1078e1d1c9fa82de8e3b1b34349807d017623049fd871d00aa2404518c121010d2406399867b09e628c2366c6930a7601f4366890100f6048438e4901884e2fac024804700f64fc445b8901180704846414901823202ec68f81ff09c203c4153812118de4a5464348b782423192366c07d0a76109c5f58049008e18d42f280bb1a3e1b3445b8689198650348978cc8916f02ec29d842717d601f402486931a3e22dc39a9073215a302c923879b120202ec68f8d3f1bf225963e285fd054e0232480c07b07a20f1c46082e51529230607b871c916f01ec043808b00aa07849d293f10e3b1a242c585810b0e32443268de48d9b003c10087d90fba41cc856873b086e021c045805703a21b3464c8dad12c91b366a2815d047d199602c8d028c1b092c69b453b80fa01fc68f871d0cca00a4018802f005a183429d84f50d9a139c68546cd83fe081407982b91a6e12cc169453b80fe02ec68f81ff040a1f2c36680f3057234dc65085ff08a614ec69f8c551a9a240488987ec8ccb02ec68f81ff040a199434988b7023203b462e80eb18160a9c15c87a711823c5a45bc6930cca22dc6014c0b897e19fc3e54c038176347c0ff82051b7a138462e813101e631fc15382b900aa34ec043876b0f89199668f86450176003c0238c0b0cca12fc06d8c0320e619fc34987ca98170124023800f01760a9c06c8c03215a1f1467f4c039806080c10087350f56021c044812103a2343c308845d0a92417c0e38c6503a6319a601c2050402016c02c80551aba31fc16d810c8ccb0124023804b017607fc10080f10232199439a80870116016c02c805703a236746588d3b1aba33842f293371b5a3602332c0bb1a3e42b46018cad1a6e179c11f8665065e17f46da4c03a0e622dc658879b1b81230639587c48e3b01f438e81191a3e162c2c08587024204b43448c911bca3174007905e8e3b01f438e9327116f02ec933486f854e03ca366c7cb03fe081436680ed01e604c442fc2b91e2d1f2e27084e71b411c7668f8029006200bc344871c8c1b162c0ff85810b0e081490c860d1b391c760ff82051b6218346a446cd83fe081463d860d18dd1936098905e8c1b139c07dc2b901e501f6003807d00e603ec51880bb000e01f403980fb1a3e21bc306864d0d9a00ac3448c588d9b001c02980bd0176021c399867b09e60b2c05d8613017a44446e6464d800e014c05e8c511ad2380c01592de81f721bc68f80fb0c1b183463b86cd1b8903ee03e8d1f0c8a001c038807310de014c05e80bb01f619346238d5d19c200ac04387330cf613cc8ba82c718463752326c0bb017a001c029886f00fa01cc0388d1f0c8a03ec61a86110176193207dcdc518a235a4676802b0c3e1f2c0438e090e66302c611407d90de001c02980bd0176347c07d807d1b8a31fc62380ab0d9a47ec399867b0e8a489c6ae80fd058e0b346e6862f23411b362498dbd08da123443d8d9c80fb001c02980bd017601f424086110c9a184424080bb18564614460467f8bca10d203ec00700a602f405d8c51191600ac63b80870e6619ec03e8ced00ee35a40cec61f0fbd01f668f8c8b18a2001c63b8d991c06191405e8053017600ac043873321f203ec300886f003e01fc0c887c900fa3824317911b033a0b1c366867e833b31dc02980bb0056021c3998745241d03ee437800700a602f405d8d1f07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc38e407d93be02ec68f820303fe081409c846d017a001c014913301d6183425f84e7054e055c1178027188601f44084157817a001c1009131017a001c4ef8d1f0c1a04e4236913309ce08140ff80eb054e12fc01480bb07a2080c1e382df00fa055c43c88171032009a0abc0bb027211b468f89df017a001c0149133097e139c10281ff01d60a9c2ec858b094216f46d4407d8336162c03e40bd827211b44ef80bb1a3e161c037806d012601a4035855b079a02f40ab91330c1a139c2ec85b2879b0f1c1e882df040224644788909124e065c38e4139817604e400380bd078e01b41e8806905be24641e6806f1a3e2264332891e8e3b33541648c668ccb22d430a873708f2123c6e043cd8272001c68f87e3000e01a41e3806d07a20b7c05e8a1e8273277c68f81ff0b0e081401480eb0c1a0b4c1538139236e014c037806d00d201ac2ad85b30bb222d431183cc8bb308140ff80eb054e44cc25f80bb0b16176209ccd1f13be0b4c09c80a08b1717cc2c5413993be44cc68f820503fe03ac32e82a70052014c037806d00d204e41e6453b8be600f429d460d83fe081415c80ea8bb336746ac919318f516f63498da08b1700f43cf453ba48e0cbc94f44af8c3e019c33d912704ad0f3605d84af1a3e07fc10280eb05720f32257c58b0b02161c6b88db11bca37349618c90879b4fec1e883c705c2250403e819b003a1da433d917f15560494639419b9b42049463d407d9e2e04946374029826a317200ec03d0be643ca00acd1f002a0074014807d282a1834a0141578232317405e40fb86ca2d02014c01d08da347c490807c803b005468f807d01760f4410181ff078e081400e860d01f600a42138beb093a4b3416f874727f62254013805300f2055c2708c5d01e6046415382b910fd055e1e383d105be4fec4498897079a02f404387350e6619ec3a2815722fe30f46398cd50b7a1bf41bb8b3e82af162c2c0858718b235c4648931319e5007600e80298052343a09cc3d1078e43ba00ec01d002a01f405d8d1f084e2fac8d8819b02ae417c08c86651a16109c5f582050406009c116813903fe00c4043873520e64fd42d88435097e03cc153886e827304e46ac4157884e00545f5815700b201546394157878e109c00a8beb07a20b7c10282030336009c11685d9003a01f468f91b10c4e02ec33c8156827307fc1028d2f027214ec5f3419b803a01f468f91b1084e00545f580bb07a20f1c029807505be066c12581568337189c8d04157916e055c3458da1155600c49f9415783fe08146a48db1005e2f9c04382a70e6a03cc83992da827334bc6ac802f13424b6200ec19b017600540148007017a055c00e80531a3e01f42fa807f188e00ac04387330cf604e40398d5d22fe47a46e64139817a0f441e38c7f02721c846e682e50e9d066e003807f00ea22720abc053003e36f45f5807900ea066a00ec007003a007c05e80151a3e01f42fa807f07a20f1c25781570c4e2fac03a82df027224f49fd86450cee1f7c2ee4157800e00a403e8d1f0fc6055a257d0f50052005403e8d1f09321c840abc68b1b9900a600a807d0176347c02d8029005600b407d8157017a503c6168c4b25c6313462081e501161ccc87c918f18c21894345912f18b1055e014802f19fe092c68f40fb805e00c40ff82050c1a425469b84e101f500a602d801500fa02ec68f81ff040a12bc0ab80290c1a138462e813101e6046415382b9010e1ccc87c8c2717ce31ec8d78db08053055c257805b002a02ec68f87cb04961c7445b80870e6643e4613805b0176021c39a90731a3e07fc10291110052185c15380f3097e139c96c8db08e3b02ec10080732262046438e47cb87a20f1c10082e112021f2c99081128f97240445b911082af12bc68f807d0bea02ec32286610cc612fc27084e7054e0ae40ab8d1f09c2188c3228679058e1f2c16d8863116f04b460147cb9a3e139c27084bf00b602ec45b812d1ac21f2c998904125b122de02d808717ce1ccc6ac867b2661055e02d8f171a6e04b40ab487f9a1621be5f38cfe90c7016c05d80870e6a42b443f90f28e73007c89244af9a3e01f400a84af0e43001c00e85f50c46007c32285dd079a161c39086a30d66093c88e86628e4300742fa8623003e218a2dec0ab262112be02d80bb017a021c39c90bf0e6643e433d8735000e108c00a8d1f00fa17d42c583d1078e16042c3886f05ca22dc3148077222216c42de861718b23244679932f0156309c390824f0286098c19184af06b207641cd486f817a001c039886e9203185c30f8d70916f1154a1493fb266121be0f691110c2e35c23f1c01d003e17d432286230bba19d43efc3cd0b0e4fba3cfc43520d643ca306c4a3282114ee25f886e802b003c03e83d1078e14ec314860d002a508a34cc85f03be45bc3b840298e6a1ccc85690f908b616c430b90f31a91005600a860d0d32003c01480bb20be0464687871da84e348a34cc00f000e012ca0a460d80fa003c003871d1a3d14ee29d8015001e001c68f807d0bea02ec34c800f000e012c6ac8d5d08ea00a46b8879f0c2e4bf4639453b802a003c003804b00fa02ec68f825300b2505429d879f27f61834399867b22fe095c30f8dcc8c1b003c00380470052021c0448121116e0784643453b801e1c740034015801e001c03e8d1f0a76) (ReplayFast.packedGroup 6 0x1c2a83bc041030d41ae03881c4a06b40d490d4e598b2a13a2728c1c1043d1c8e39180889bff1d946ff4d519aa20dea721ce511c860a1c72c4e198b0a15fc29f4dcd9b9a38647185047955e0c0457b4ddd8c463772820c75d083936966f4803f1b493fd61ee8fa582b6082278fc2711e453826034806d05bd32966528e089d8717442eb86749d730fcc1218db09ca70064130474f87d61d3a70cc28f04ea3ee26ecc2731ca537261888dd91b9210345dc4dc9862237245dc46a38a3a1b3c35986a29b933764205830f1b9138563798c8a9bb30c446ec8bb89c230c5c1bb4e09969a0bd45684c9d80d63272701c42f1fd536f605c8dbc9bff20143854dd9875a37626fcc22300e2409a6fac3f302fa038c1074def85963e126f4c03f01393796602828d1831378603581c49bbb18943894dd986220fcc20f8bb89bab00fc04f4d518c6635426e8cdd1050a09e47874dd19c5e09b47164dcd9b9a09ec13c8e3a9b9b3cb41488e2e9b9329142d38aec9b8b3dc47b986811edd079e1f581e704110cee19d83d69b8301a48464dbd8e5e28fa6dcc3170dae0de26dac06b039536c601f82ba9b5b102c20f4da980da46526d2c01901d93686236863a9b3b01041a94d938dba07041bd4d8d801e09826b8d3b120f2098403b855e9a930c5c6a482670e0635c26c4c3fb071a10726c2cd85072e0e345654d85938e0e2c4cc4d818632051c1a64d7d87be1c1a6bcc6e50e2535c618b8267081e1c1436d4d6d8d7235a60bd83529acb18cc6454d61a3a6157a6aec1b308c2157a6acc57b0b0613c2119c23319e535568288a3e9aa301cc8684d4d8e0a0a741eb4d4987e6091435b834e9a8b06ac90a4d4380d2028269fc1a5270534ee0fe929703ed34de28c915e9a67080c18c90369a5f0fac697820899cb18fc6724cff821633fa697d0512435349e81380af1969348e0b5817d004d346e1fe83ff14b5345e9eb82229a1f0fcc1e5833b0575341e2e191c29a0701dc8684c5d8cbe3172666c3cb077a0f446664cff8212009a67dc167004d2e8e4e38ba3032e2992351c31b0d45223e6748662911b223444785dc9647195c5914cf78daa4362679c319004d33b632f82450c7e1adc62e4ce98bfa17d437f4ce58d6e1bfa633c5950876319c29e48b78b320fd445b87b7204208943348ce182d6009a66ec30b060a2a7266cc2e119860b9266acf651e2e09c47944cd1809612d2666d0451e3e0f5a664c3ff07f62992661c073232932f639c85dd0046044262acc5506a932e61eb9045053a177265ac223204e01c40884cb1a27e32c403a84b2996301a489f4cad8096114a654c0210395329618582f9155d32862708512993b01a42714c9986222ee264ac4b5242612aa648c06d04c1322e20c8712990f0f7c6324c838ce6177263fc3370585220e2cb88828c9f0a743274c7b87f61dfa63bc731083931ce338864e98df10441eb4c6b87ea22da633c58309d1319632a870898c305ec2a14c5d887a182262cd04d20a24f0a36dc5dd0db6097c1bc4c5587960b0a3e8c33b05851a9e35387d08db71b4436d85dc98a30fd48104c4f85024cba626c8192729312e01c930a988f11bc9314c438c264a92390c4730e4131062548de0839f187c0e746cd89161b32603c059180d30f60ff93d898730f7c9f04c2d80b2501a615c47f2801309e1419328984717cc95143c789120f1a605c473230519a600886689807178ca064bfb8a324eea41fc02d107d2fde08e907697df0f8c9b44beb84f64c5211cc03904712d5601a8fa4967f00ec94e429780be490a115c22b052d2aae1f393e4947f0fac105466580de199250fc03d25b1277e03393309343122c8cd49658076491a493c06b229524861f4939c92030fdc9ac48b78b2e3fd245ac277244d1f2603287c89157102c81347b783fe1eda112c201044922761f8821284a3180412845bd8c0616f244dc051250d2266253924088d301ec234489780a2454a44ac40b2791224e85882d30575220e8108215015e420243fc17f042d21e61f5871f0ff608249ba921a90df056c431c3eb0411216e1fb938a903303749d4481781be4ef2403c6d706f51fae6278c4d0b190036055803300191f8e35c938c8fbf06b420883768f970b8417280af26e11e7e2cc82148e9f030410544e38832087a128c04905720942269c4d309c6163239bc5fd28251c8601885e5100e18442f2915500621f643eb907321f210dc2b383468e3b00bc2f3880689e701642794665893e2ffa306c601056e09322ecd073215a48322dec04f1d850f3625391dc878f09ec927425980d6051c0f581ca839f47dc8c492b6833718b433a41578b521c6a09cc35f04b102f626d866080fb01c40e7402980e2045a00ac01517ee01f40148069110500a61e383d11a3e02f4014806d05be02ec09c8c871136359209ccd1f00fa02f4014806d00d601bc08c81390c2a03aa09cc5870ab60f1c1e882df08da02ec68f813905a6055c6de873719ca1534556415780a602ec68f8477091e31fc6238d5d1b8a02ac3f187eb1b9900a623689df000e46dc01482d3213204e609c8dc11b7a120c6ce41398272369423b8da0827311c42378dd881d7342c68b84711a1d02f603e80bb017a277c101820511560f1c11793db10b6340c1648c6a817b0f441e38587040201bc048806d00d6023c16f855b154a)) (q (ReplayFast.packedGroup 6 0x1c148f5524b882a495c11181a519fd425e31e84aa8a634e5c35685309b73098c13085c3260d34fe1d18db88e3b0a2438e4c73a63e425a615c02f185505a60b48d3e85430a8463951cb87a2005432883bf058146160339184a28701c492547cb807a450a118c2310f95436e1fb937a959306445644bab80e2436a3a8c4210ea10d561fa8d2304660d524e4d1cb175615b44e451cb8ade15ac4e6420b87ba082a61cc3fb1871445635c9115030649b49998542968f10041fe83fb168d43fe73584851d013ec6916834c9e6306d48e54a478b3e16845234d6d875e35b2079c019001e03ca105d0410415397e0b38f309bb337647d882751cbd37661458dd8922b167c2d08914a143414486e4e8b87fe43fa710c6350bb9047e08f8e21024e3a2a656c4e7195923de85088f6a52f1d542ac4e939d2638840968eac9f8f0a241378fc694a7294c22652958b0615f42a04af985f20c1457c528787860ee41a752698296061a059c0b307ad31be2468fea92bf080463748f792be23da6f2cde505160a3c6c752659a464082931d1e10dfd42862b7856b11f5411602d8c0a9e63147c7984fcba162112c850860306a52d962b68b64939f273c4e685691779273e2b68563139d3ee649b894705da2562529c05114a53e6e1d781fc9f1f09a42ac40db81b6009a7c4c601267d3cc618c92ac94770d0c51d4e938242049471b4e63991610648f0822299730fcc65c4e4987721c4a70ecffd2022120473e4cfb8bfe112a656c5ff195933ce0208cfb0145047e090811d1c39046e679811f02363a4a722c1f103de3bd208dc11b1c6d047e08f81231c39390e0378e1180860282679cead1d1604a47104c558086350a578c701062e4992551caa318aa2bc413882891c853156551829104f6390a578ce4504fa3e22551caa315e209b41428e4295e33ee41378e6295473e6c7c782791c91294e1f9804b009e3152095c12b1d26049c71b412b825604b470e4a3d80e201cc708490b92160baa51dd0b1068a150a49dc3f503fe411467983d6925f01bc09e4301859a0b2479842eb860224bc1758a9086032bc45518301127524ae16682c91f95242e931892a9213242451e82f9061628ea484c90b121a0bcc4844a3d94a60bd451e479f81be1e7a61cc38d1871247613b89de85d70bac177891ca4cf15ec0a852618f6a16aa495d26112560bfc48c5263860a0be41858a8c92bf15b44af4ca9803232a2930c2ed05e6245a497c2f505d624ba927c5971201447600d800f03191ac6358911ca48f0b040269378a48705e40fe51e587d61c7c3fd8a3f0e1202e48f25241a24e41325d1d3bf0cc10df60d8825d06f906660cc8ba297f7165c5fd469980621a6291ec0890ed643ca835c5970429043603b908a80fb043403e4acb821a41aa1c3c38715962af41c28ad0a46b038c0b8820e8f6f00443db52278022003c08747f980860272086c0210036043234fc69f064107ce1308c9100ee07ca072c59902e2039210dc7f9209906560ca821a90ff165c1fb80e310fd48561388e7e86670f6c19940e581ca0842909d05323d12c8e32a8b22833306644ed520f8c021982906c02100360442903c6d522f547ee36b8712a3cb194415f433187c605641988bee8e9f0fac3a746a18d42147c19051e3893e027a8e4c53f0a821ad422743258d860c928e1c02101d946e6356815d20b546de1f28c64a363452c8289396a3570e4c8208beea2bf102c9bf502f97c619bc5ae4e51863a0dea1b3c42306cd0aa6154878c9af311fc30f902e8ecf104c6bc474b8c4e1772394c4111ca10d9e033872913bd086e202874b0ece0d9c10d825301ee0b7a0f4c1e90ebd35461f5915e85ab0f5c152c2d505491f7e9e681ad1aa21f7a8d3c2bb234b18048c1519f84ba0b7a8cdc29920860af48c8c049231317ec12751838086093a8bbc6dd036a474454a855ea2df17ec15f515f8e3e1fec104832d2435454e35a86b1190545363148cc2a2970f8c0b08208a27f05849cc513387f61072827c3eb0e3e1fec827474f8e9e4144632504f947e413c384512f80a24a3a198c75f0f060cc21c3c38716da0e445ca4387870e0e2c5bb512790061cbc5f751258026006c04e511d8d6a17726ffc3eb1bfe28fa88bc49f0ab53c7e78f8f3ca22b10ac212853ca2270124023834c990719c4641510f8c5e19d2880c00f030d43d61a8804d069d43be17282e100e644c2077c019001e03ba6e4c03f246531661d6871a849b0934021834c8eb331641d687589b0b36145ca89d1071e2b4266ec3ed22511d663ac8c599b9233723accc5907ea44a43ac4c599b923162876c06f014142f62fa8c8f1f4117de2fd85f706a531665958c591459337666e90bd162906660cc81951511434e28c843b20fd06f60de914ca19f17f433150bd86022b42123c17d048e0d4a118c231045e0b82126c34d20f6093285dc3170d6e1acc36d50b98e0a4452859c5190b2a10ec29e50a7837a06dc0135095a08e01dc16f508d8b2a4092823c2e505be38b631791949b27165485d4ce19c7638bc1388e2c98a3106469347b7801e0442152c0b305491d6617e8ce083d31d640f4466998d60fd40ff859924d61edc3348c5099c337248234c5199c23142467c4111b25233646688cf004d060635c8597030141ee1a6860506a131be18b8c6e83030604812470b8caa) (ReplayFast.packedGroup 6 0x1994006912f0086462407d84731a3903ee98a8daa801b199407d8687001a01b407d892b075601a40f9830a8757358c23b8d668617321423b8c8883e711b4332800d01f64c3c0f980a507920f4c034806d05be0b243ba894115520c2c1398b490756361a495c665001a03ec98781f307920f4c034806d05be36fc6408d5f05921dd6092894083e70f241e9806900da0b7c0358701011e04540f98dbf0ac31a2c6e741f387920f4c16f8701022a07cc0cb8ce70d1633d20cbc3c907a60b7c3808115032e358c3458d72832f1c0408a83c9043e065c642868b1925065e380811507920f3c2c282c9032e381431283810ac2307a0cbc2c90b0a295455489b104e6065c3458d8716b6377c37a856083e711e499340fb8cca11b41e983c101f6029409a8d1103e611cc686889b0c2a0b020f9c665001a01a4036806b01f611b405281351a220f4c00f83c103e633bc9a082c10c2a337c2388cea83e7341468883c907a60b7c3828703079e161411681f3191a17ec2ee86250c460e042b08c972652324a0f9c3c907a60b7c1e4821f0e0a1c0c1e78585045a34742fd85dd0c4a188c1c085611862349207dc3c9001a01a4035806d003e199438283d30e060f3c11681f31902357c67187751b8e17ec2ee82df0c4a0b241c080fb1bad1dd6006806b0cca338c0368d5f07920f3c495838304f60d7c1bb8ac683e700340e8832300d601b40f9847d1256359c675835f04f61dd2495c66508da15fc2c2931526624bcc0538b1883e700341e4806900d601b433283d30b0a0b7c0f98d1d0c4a188c126c561075e0f241e78381043e093466b8cdb18d20b241398aa8849b24ac63a8c79049a325a495c92b1aae35ec6b9855106c60b345a1492b9862365470b824d84e6154456441f387920f4c006806900da0b7c047801f0e0a1c0c11685dd048a4124485400d8cca11b400684250b92174498a86411be2371c2388daa801b11b402180a107a6162400692b302832ffc09980b6801b010c23680a303a20284332870507a6162438183c1079215fc1e78585045a009c0a092b317fe04cc124832319e605440f781a7049a41ec82382c10bba07cc30a9315001a370c6f887eb1b4e32246c58d670c4624ac01b80ab04e60d9e1148366801b31146af8c491902367c659822900be1084293800c988b11c46228c7d1ab632bc6bf8033015608a4164827306cd4ace2368043014619942bf85850d0e44bc3f192f293df370c6f88479260d1a1e34389ef1b8611bc6ed49ef890611c46df46879b3e368c23b8da68ccb11b44f78687008601bc0518e43084e0f4c2c4822d2566199409980b7004e092472f922a84930f4c1e08249049e180416052b3a56634349c2930f0c5a1a4c99349efa566461c4f78dab26e3461c9b8889a93df4acc24a89ef271a4c3a4f7d35f26251a1e9598c09261e18b4610846d230e30643438c111136181c1e983c113de4e563f982c0a5674e149598489045a1c0c38284270bba4e36316938b8d1237da959d3850912123423692b300de30522e0c2290d2e0d942e0877d04b54e168c38d1ca70708a419180a303a210841e98589026604d46468c53016e017c0138cf3028232fc00685271be1461e11685fb0e9543f61678b409c431c1438184271c41379e2a590fc8f531c148c386930d12379c05e8e0c8697016c3d44251869609429bfc7030e0218cc1ba86e8a5eb013497a537b8e0a1a4c3478c11017a30729bacc11091e3052978cd6b00b238148bf877b0e7647bc629878f0c0e4bc48918dc6a6e34c3c3168e0526e2314c15c86851c014dc6987862d1c0a0f4c1e080b9058227bc3458dde8e971c1438184270e954dae70b86811f054da60158129010d3b0e3808ec2a6bf1c14380819aa5ef123497b53599be2120460a532986ca15449945337a66e30546e184751b4d4cde99b8c0908fe367a99bc47109163032999c05f18854cbe9978da7090a376a998cd8b08fa360a997c489091e368a994c2cb16854c9e3448de6a64b1b642ac53219a2211f468c5319a63211e42428d9ea63336fc2398da2a62b4c54239847d1b4d4c566e184891b3d4c3e3828703045a109430385dca4ab109c3828703045a4c3c2ee860b0c5a4954989c6891b654c463448e0ca61f1804302930f0c261a3c6b7530f8d1e4924707530b8c22184c6af53079be618546ed52fd9a0a22d463652fb9ace22d464452ef8bca178c6db52e9a5e6141497c467d8c3e09ac14b867d00394b7e0088d42a5b70ab487951fd80c247f274dc2ad1d3538460368e10a5a7179423991548d930fc4107461b8a96186c3644f0f99c20a2413e8f0ea47b056c0f48fa4a06f102c1114241807217c412047e7855a0a0491e41cf84da073a2dcd2850a9a16e42ba86af0fce1ef23f7c3f3206e353433c478980d601043f7476b8ed64b5a3c3c35f07361e1c3c4867b0fa91e263c487870fce19ec9694779852e50143a187788eeb1dd48cc51ef805609d48f74b21805e2c8296cc1db0a9a15d296ac05904ea021a890c61f22414b4e35785b9256d4b1e01e92d69ba337447888f2304de38c2961c58f0a794b060a98542a5770fc483552ad8b0615f429e52a58b2a14f24adc4ff0a06256a951c06d21a14a7e234929d8dba474a2bcc5250af1440600d91009a2f102c68b526d8b1e409263fc3f3079631fa8f5d3e30cc2))) (q (q (ReplayFast.packedGroup 6 0x68e2748611001634641268455001a1c0c2bf87010b0a08b429e92ef0d4e36dc31d87d70fb619ec87c90bf23ee337c30d8529195e068c2588c090f1646a41a38323068636ec2a485671afe1fd41cd85c322e1186e6db85850afe14f400683c1079e2b5c2588043034632bc393861b1afd1c9e1e983c910ba4a0c09992fc8d4f13a40058d190e4216142bf853d0c22003435385250a4e309466381a321c633e43eb90f923ed1a9e274800b001a18448518c0a8c370d441968aba801734641268455001a1c0c00584b10c3636ac60c805b0d4e18149808e19197e1af436681e10a4e0d140fc87271b1e382c13c87551ad51a9e126861b1b56002c60c80311a320034703852513421e743d187a721f2427439e91a925b2382c67787551ad630b43798d8e8c37002c30d828f1811186e126800b0e06379430d860526020d1470c86bc8c37093468c800b08aa12c400687030afe161429e861b0c020a3c612852504ee22f460094130d12308230dc00b0d1e10c61478c1c801709340059301014e347430d8431051a32aa30dc24d0016029c4328d1c886300341268d190016029c68e86110f361e7487c84310dd6379c6cd4431849a0a3468e424983c6152c8318726801709340058d1c834701ac02183c10afe07ac3fc80f5026a0852005cd190b0a15fc29e8043001a0f4c1e4861125de002c6db81a323ee33e4124885d04ee35da124c00b0491068e00687ab20e62cfc66381a304930a346cb41a3a6de0d0c3ba860103e64d3a005c00b034609243798d19001a184413b8d571ab614944144249801609241b1cd0504f63422124c24904ee335a124c043001a0f4c1e48701250604cc09a82df022a09dc61f8c751b3235ca0d1c00b25de34642c2857f0a7a00340d182490a4a14a46dd8cdf195e1a9c0f792f48493002c0d184551a3216142ac857f0a7a010c126800d0dfe186c2a58bcf06c6337c124928286c7152c00683630f7a1eec83990f922fa00048c7436388aa16142ac83630861186e13b8d7a8863010c0068bcf10c215d21b1c05300d201ac6348c4319ad068e22a8d190b0a156497786110afe14f4126800d0a9a47dc3d587af20e642743a081a30a4a10c45e785710ea612fc2d480910a25068e6dd8d5b0d2e0d9430d400b9a3218442c2857f0a7a0934006806d0346002c8fb87af0e821d4c29285291b7632bc34b861b06b20d8c6d48d7f0b864dba3a9c54d08aa16142ac8043001a4a145e788610dfd002e22a8d190b0a15fc29e92ef034615640368043001a0f4c1e4875310ba33f466f854b0a4a2f3c005886183a2092404e400b8a96002c393424980861c0428581350e360eb4124485d80da4a0c1b58133208e32423a9c1a3049a1bfa0d1c6111a3200348dd8755034647dc42e41a38c6636a41ac8d19237600343d587af20e61d4c84e886100ca2194292917d000a068a432c28d1afd21863aa91bb10bb0a3466d41a38a9a15c42d081a290530774942480986b2152412c47f5a1f21c1438188650bba18cc8918d5a8f172b5c3568ab48eeb010c1a181f1224a062a39cc37904f22b0a353cd5b0d4e35fa355c7050e02443a353c0670fe919b60998c5489d33474126c7050e0615fc11685fb049a016c274878b0a0e0eac31e85dd0e72008c00b9189222a1a9c33686f71bf519b638087050cea37dc11687030cda1772353c22d0e061c142fd85dd00461ce42bf801723124454380867500b620a442e88610cdb185c211800d0eea19b422d88d710121eac35586a690c336cc70685250caa232242ec6f10dee386a414c4550b0a1afc2a5855911b51e2e274824d0f1617ec3828703045a18f42ee8017231211542c286bf0ab220a42a5855119d623b442e83ad10c2362a476c2750516359c8cb8d8a905321d4187882890c30f041e4841f10c11e2e274824d0bf600343828703045a18f42ee8739002e46243c586f11b751e2e01886f10f152186145885d90220c44430478b8646016c6fe885d232a0d641d18d9b051607941cd878b011121761e983c91af609d44088ec305fa0b8442e48d39c264c0466247758e02234c47686551b5e37cc293852519824c0470744e989d21dd42fd87e1001a0f4c1e48701243a0b84473892b061e24f2495c7010cde0c3c4b048e795b619bc55247758bf61f8469246658cde2f32274c00d049a0464686803103da4874682424d8bf60034274824b0cca12a43f0824d026634946368d99186d09363328043231212a412646658bf613a41d5824b0e0a1c046048be90cca141c40f8c15006e17ec006870507a61c0c1e4822d1842185c6cc8bed0c7a32f466c83590de21bdc6148c250a963a8a332c5fb001a0f4c1e487e1243a308460082e105962a94139866489d31dd42748c1c8eeb010c2549341231207cc126cc55014a028403584550bf61f841e983c90b0a1bc490e82e9049907ce1e983c103e513a660485eb09d21dd43788c288eeb309460485fb08aa003438287030afe161411686bf0a7a30542ac85250a962f3c47386878c7a1772332c6fd180913a6604800d26022fc460a86fb0dda3014614854b26850eae3828660801b00343328d1117f211fc68c430b8b1215fc275824b09d103ee07d8c0d1b7e12446e140fb81f6304423b8c1481f711ec23f8dda801b1994021800d231244bc07d93151b8d07ce09a82c081f7) (ReplayFast.packedGroup 6 0x18cc37f400d80164c3c17486330c56186c25184a5001a37941a592f118310d2e005861b094a128c6f2930f05d218cc31584970c16181c00686830f521f5c33d834b1abe22146e7434b80164c3c305800d06951a0e3418c0c85d3002c30d84a305d1186e00583c10c0e226c1e9887b272915861f5877f15310d1624d922a859f0e8c863419b9b9e385c2a58df6832f1a4c0cd800b032e129c68e419783364e14005930f225e014400692f3059e13d41a2817b0f12028c034806d032e335c66d827315a90d161e083cf0d720d42167c00b25e642c40cd86070b0a07ce05381f28337066c005930f0d264dc46e386230ac1066e22a84f500164c3c8978607084a1c14381857f0b0a0b3c314911b0c3612cc97986a71bca0d140cd46a78d261a447008e05049621a4629461b80160b3c98786290d263062167c00b261e181c167937b0d1630643118c20859f1a44006812d0d261a2c3538e0d1ae60b3c125861b005607b2353c00b261e182c00687010c4638046b5824b18a600ac8b6824c8d073004610827722d5186e8b58c5a86172f242d28a7685d3431c89742cf84ea35ca0f9d36f23bd066e9b785408017002c0f99187033613d418586910c36372a0f9c1f31a42066c27a830b0c3507ce68e868d0337002c68a819b0ca20ba435381f31b8e3064342868283e717ec8c38c0d09524d043f081f3059e373a353c2e91a2a002c3538dc70dfa002c360863d0016066c38287010d0a19d46e746c1801a4354312cd8307920f3c31286291bae1ce46af46a7a30e0ba468e468780d64a62341c49f09ca3492174cd150d1e066a167c0430cd600341e983c91c22350c6af8c8105d20b3c5a843ab859613ca0cdc00b0336367c6e5824b189200dc1d58dc70d061a246e746838d0630347c482a70496312401b83ab1b8e1794006861b097e19fc3d090730e861f64a028c811f46357c13b93168d07092c62480370756371c00687050e02049c3448dcf0c36443c25f8d5f0cfe1b2c96a43ab84963124300800d0e0a1c0c11683ab0d06303409386871abe18a490e85dd0a0e208a343c1270e0a1c0413a805925aa1ccc33d917f103e373a341c00d07a60f2438084a918821f846af8dcf05c2239c13986fd1b05066e00687050e0608b42139187033636ac700824b0c02314c71085dd006e35ac305862d1c0a0b2c1268c19008601bc24f8e432706093a126c275024e0164967419b8e0a1c040cd824c886349348be424d845a09342a28e210c02423c24f84308a8b09dc682424da6260034116824d262218047109254849b1f64839800d0d1238341258c5b006e37dc3cd917d11a5002e00586a683471c1431187010ce9002e38287010a8a207c2a2824d0d061304261800b0616186c70081a30c091a0e005830b08aa00342558bc48c0b1c141e983c90e0219d408a862f05bd068e0d1800b08aa3e8c30280490d0e0a3c3418c008d0f09dc0d1468380d204bc1b7460584ee30fa2a2c68b1a4913a60978de8849b002c1858705049a36ac2fd84e90cc236ba274c24d1b56002c6d187050e021a0c40f8db2849b002c3498da2849319945a841a39a1a002c185800d0e0a1c0c116824d09d217ec0d184c10d0e2b4a0d1c4e90bf609340d1815300160c2c006822d0a8a386438186bd0dda1bec1918ddb1bda361c29382488a8b054c38287030afe16142a28deb0e82195434344e9849a068c0a9800b061615fc2c284e90c0a1514360868d1bd614ac32a8ade8d83377c70384c10a562b7a274c24d0bd6068c01d800b0616108c00687050e061c0411684e91bbe1304435886715c610d432985dd0f3a1a0c305867b1c0a1f3c88d862b1ad6382c360919889d31a3c126c00b06161c14126920f1bc509360d1815300160c2c22a800d0e0a1c0c1168e1909d21814393852715ae21c412647278e0a19846f944e98346054c70c800b08aa0034274863709562b5c293852b1bf513a60d181531c32002c1858455001a13a43a9852b15ae12ac393861b8e0a483a274c153078215fc05c84c3042e2b7c4fa852b02c2056c7038ab713220ebc27441a38afe16140d193010a7a186a3a9ce0f0496317a343c86b0d0d1d0656b85251bb5186e30d86a78016345230dc1a32602002c18587050c36130435385fb0cc21c9e2fd800d0e0a1c0c1168e0f0e4e177431486231ade45ac706472790e214946f946a7898613043a086a70e4e314c5f4805b188e4b4a353c7890d4d1d06005845509551a9e3938c3300ca1a9a393c24b1a411a9e6058c528c37002c1858adc89d3365c43587050e060f241e7822d0bf61774314862506f235dc70d83611589068e005830b08aa003465b84e915a638640d18adf197612b429280a7198d13a626084c31982092c61743438d1e33020d1ccbb1956002c22a800d07820f3c1168e19034618142fd907b198e12ac3c541a388aa1c14381858503461564665854b10ea2b64126d0970bb9068e126854d0346326c30f8755194d093670c84550e0a1c0c2c2824d0ab61d546538343224232fc3c787dd17d50d0e38287030c4a177443886ed0a4a331a126c87515b2177431284aa83471c0c38085490a9a326c3aa8ca700ce116c912878f06b21f743748beb0c4a32fa005c00d1a32002c274861103464c0468690e320c21f5c87c91f71936093466587552246329a126c6111bcd)) (q (ReplayFast.packedGroup 6 0x172c38285ff0cc51816165802b0499172e00683d307820aec16988708b171bf468e8abb001a1a4c78b8283264e368c0068f170e0a172c608848d0b160a9c33390cf097e37ac50f90730fb2300c3798dec8b1712340068f17007a1c142c587c5097e1dc433087a50bfa37ac4d08dda8b9713ac38283c9228e18142e593db20ba198498f82a7097e4c642c544eb801a0f4c2c483c10afe13ac5534605958a1814005803f079e161409780af1c8a027a562c0690c092b0e0068d0095771bf455d8dab265e36ac0068d39050636bc15683d307820af45494abb8dfa2aec34786911bbd2aee0068de31a8e380414184850df2002c700800d0e0a1c0c3048e0f1576182c30985dd045e35ba55dc00d1a8e00f42188df2956f0abc61d4a7798421a1460e49cf801a0f4c1e082bd0b0a15646108df70336273c23f8b1a947b2f843378b5a939f00346a582ad1c19269609a8dd49323010403581eb013d262e005840f05320c5c1338d33040a472c8898027147a467a4adc3cb077a0d3244dc05111364ac494740db8016033c06d492b8016035c8d948ed9dee38c40e98ec48feb032c0c247db8fea1f6a46fc9cf11bd23a600586012825238e009916691bf2efc5e0856713a1236e598856d1351235e46b8e3b04ea3cb246bc28f04ee38ba1d0c3a12569234e08393cc919b0f6c1c9841c905710549b1400b9056002a200c3dd08011a661428698873f101c1cf48c98812415a462c0dd057522f61f38fa4873f0e7c96848bb875a3372451d16504fe3c7a438c3d310e122362978bee90eb03a42894871801a0af2433c40905be0ef4894486587e21bf4894485787e2107a424c1df1d8121160839256908713e44ad483982c2206a41bc00d252120ce35c8c60904b416c40283b518ed0b5619082d490371bb476648158b32037c10b481185023c122e8c3ed0ba1203620c93c88f2316649da475d862e104c403461b88ea38ea2edcf9504ea393a2ebc09b03f908263ae82088ba30c5c1cf83508b930f7c6c44581862e0e7c20383768a5f41bc2d5400b8016237a282c4131a7d131e3788c8a8857102488544298bda4b6a213c2ad0039109620a93c881d70aac74f40238dd6156200bc415204d002e00580170b26212200bc5af002e03ac45d40178a0a231400580eb002e14142eb85c90cc219546908428802f175c2e48017084a008c0ff8d0b1086109c285850501da21143308c35098e347a213c5810b5d03ae21384250a5e1744075842a8ba3109c68884730ba23472215c429084e174430d4429885210ac2d6858c8a5f176c21384250a5d002e0058427084a17443c88f471e9a11f47a54791801617443c8847108e63dba3c8c00b084e17447ad84891eb1174623685d10b921902297cf4708ee3d2a103c8bd10c502ee8508aaa803f1e4454c400b9056237c00f88bb0016009628585ae803f20e41038025002e22ec0058427084a142c256809b030e12ac419801f0176219c41b8ecb03c61bf479c400b917614bc41c8833003e002c05d8867104902ee2d68f628017005c1038023117614bc076883310ca219c42b88c5236220cc21280c1098e031440d8a99102a200c1f9872f10c621bc0a9880d075e204405d903f079e002c1a64865917614bc41c8825904a232242bc42908561faa412c74f104920e6415887511bd20ce415801f0bb6237a415c427085616742cf88db10ae238a3dccc650caa1e422edc5db084a16b46868d0b207d176e2128f488a5f1414419401f803e22ea262c75f0f7214ba200c4010839007e46b84f5084a109c25584ad003e005c415809d0bb61314419c59110e113162eb85c90cc2081c012801710ea061c1f58425098a1d944028c65119220cc0ad8ec710ce3b32262ca3f017220e443784c5106520e626288c88bb713d41f585d70b92009400f8017084a008c41c85db0cc223344698c650caa200c7f8872f0dfa218c0f18fd08bb7175c2e885c90bb6109443288e910de1d944028a99209a1944957888c905713d4212842711ae12b404d88a310e2164441591b110ca23a2451c2070bae172400b80230cc203b446284c591a61312415c82b0eb2228a262c42511da13147a748ed884a3a3a46bc42b084e235c2ac84f5084a1bc425548d78b3a236a469c4c3098221a245ed051153121d6212842b0b1e21d429f88858d4a054c6974875884a10ac9614871885210949e984eb0ca221ae05c88699aaa2a62433c5250a4e34ba432c429084a10ac2ca853d1cb213ac3528651017237fa430c03f19a11f9e2f687e6907b09b499a48238c8a1924172481f8c5226923fac15d02b227e23edcabb13e2056c4c547bb80da47323bfc0570efd1ea633d90f9248a47fa3d1c05b005e2dea3bfc02f03b20a1404447758a56259419690748ea707bc6da474187d240ea39cc4c31079186e30d8f6f1ec611e47ac47278e4e3be42a78f608e4f15342a58f028ddb1b0476385251da91b0629485271ea51a9e7b7828d1e751a0e85880e11135186e30d8f6508fa3d5a30dc48f08ee3d6a29bc28304fe3cf21a5c4db0bfa112c29b853323d5065e01e8436801b065c68a834b001644bc00684db0d724be21a5c00b225e003444d83d307821ae497c84dd05810036005912f001a181c9b7857f0b0a150497483ad0e021c6a006c00b11360f4c1e0800d25f2137426d82c085d3) (q (ReplayFast.packedGroup 6 0x68e60084951acd066e00683cf07821a941a783630792066c5fe8c15065611f40d18c0d23c20ddc5fa835f1561066e00683cf07821a941a78363092a12046a08dc3005e0c9496b819b0ed2478433d836919d50e765a180fa87331cc411dc3852265073e9ae855a827303ec03e8701039e2b0c2f3839902721e2468c86eb078e35ec6ab8ca70c1e43940f190610ede42b41ce8d5b213a1f6420d80450c0618ec38d845108fa16a42918d5f047615ca1e3cd0902721e245618d190732327c30985e721ca078c19490610ede42b485f87d907364c5c1b0848f08fa1bac6eb8ded1b7618549af936a827334646828ac30732342466785e70b0a0d7c0318369078e04e43bb847d215a4394375855d1a1a48b49158cb2847715249a441cf81f601f400685890afe161457181cf1a6a3504698827b04760cb43c48cd306be018c1e381391a72123c23e8f1724324d7c30a8d4b0d02351a11dc00d1a6a34c413d8d410476334c0ee835f22c508ee0068d4f1a820f3c1e0834f0c6e16242bf85850f121504651852916fe11f437f91e12431073e03e80fb0c6e073c2788789065a159437f91e1047635dc2948ca68acb15fc2c283cf0f121504196800d07820d3c31b8b7f24c6159211dc0fb0c2601f40e784f107322b8c2b293170fb21f5c856867b047e08ec00082f104ad159600683cf07820d3c1e9857f0b0a4c54247847d008a36fc6e9837f0c2a07ac6e58541157632cc26e852918920b0c8a844f1873218dc2bf87010b0a362c6b383250c261bfc8f08dc300ce308c6d3804506fe07ac2a08cbb271e43946f987690cf6095c34082c7022a37da0e7c07d01f6073c037863724221bfa0e7c07d039e03ea1ccc28704e2355a0e7d3211a22342468c8d05039e333a192cd8b065637ea124cdd30656360a0cdc3cf07920de46c58d67033637f20d1cc29001a2ff460283c9079e30041bc819b84da2c7a0b1c1e51af103ee68e816300fa068c37b800d07a60f0407d85f90bea0af42c2857f0a7a00340cd8249064a0e646a08d4f1a72122c3c543258b0a15fc29e8d97064a1e2a1ccc399055a37cc6d78e0f09164d121ccca93151e0cac6db848b1bf509260cd800d180a2ff455382e71849066e00684f1180a09fc5fe40fb81f6174c32040fb80161c0c38287e10de21d2c2ee86290492172c5c585cb07a60f2431482e10b0a15643808a77073203ec9768ab709e22a7c5468a9b0cde066a278c00d05020a2c69a43998c520f4c1e482e114ee1c041cc86250cca273a124c3d307921f8417086f7001a1c0499b82491b2a352c6fb8e13268a36ca192cd8b1afe122c60241a3801a0f041e781a282c7347403e800d07820f3c0b181a38dee0d3a0b1c07d1a3a068c03586f7078215fc2c281630bf2011444c84510a8207ac04f879f22b1058e03586f702c616142bf853d1a1a34a468c852516fe11c48548d1083471bdc03e816307920f0420f857f0e020f3c2c282230de20dec2ae871b0b5e1f2429e81a316f22dac5b78b7516e61b0c2b28dfc83470c9400683d30782068c18384f1057a2c1a192c5850dee15fc29e800d07a60f0438081a309e20af41838afb15fe2c2c5828325160113c638288a68347003438283d3078214240d184f10bea138415d866289e300341e9858907820f242bf82bd09e20bec8778939060a2bba3e4d2ed0b96226430a8ab70a122bf4188892c82c70c8c37b832d00820f042bf85850de2058c03581eb028e456404f818b0f3e226429e41638dee0f241e0841f0afe1c041e7837b0e3616bc36583c90782107c00681630f9234020b1c5850aba0f3c1e4837b1b16336c6ab8d9b02c60d942a7813317260c444a847c9865634a2196c00d0f9234d46a7832d19451f26883832b065e32aa365c6291b5115160068d530652332a0b1c3d307920b7c6cd8c791b16355c2a782c902c505065aa86cb26d101f658c807d028212545f6935f2715050637c8ae30de6050403e854515be1f7439d87c926be2fca3e4c00d07a60f2438082e1154a239c6828d4b05fa162e02c8b2080fb1bf403e935f158901f62c5807d16f64c5427a86150f9224763478dca8f9311f43479307262901f60a0858b2616151400683c90b0a1be43798ae30ab22b7c3ec87d7215a19ec87c87c9185235ec6a98dfd1bae22d448e919906da47dc64b82c706b2318c67e81331a4e01f23e4c5850ab215145a885850ab2003456f87d90fae42b433d87c91a7a357c1b688b522ea31246408ce3026a00fc03481ef013d1f2687c867b0f92480c6b392fb19d604cc0f7914296a32d44606920318292fce0068d011a5a344468c85e723524604a0641418b1605045a886f3211e2fe45f685850ab22b6468c8d1100b60034390854b0a9a354c6dd8cfd184e433463185c30fe52dee5bd8c0c97db12542408dc296f711f460a4b51801a0a0c1478bfc82831bcc00687bb028234046968d19193e3434141885d8c1e41820a0c00b0f7601b411783d30b120f241e78585008a4a2442e81411de92d0e0068d0517e6340258cc6fd1a392b8e00685e70bc6353a56fd3170c76183c6bd4ad7a6ea124c24a8dda95a7152c5e44ac59a4a1a2468e4abb8afe16147d54aa7801a2ff41568c1c8b171bf42c58aa71576377c3488e0095772a9c3498aba956f00345628ab71a8d2b1615682ab18ad2aee3478de2954f) (ReplayFast.packedGroup 6 0x19921e7c3a3079d2c6601a8c4e91830a14460445787a6115a49dc2231276495a585c41707ad23161fb88c4960f00d487590f286030c0475a82cb1d4928c6116822f14621bf487b4a31845e08b4518827f23e92c061c2831506652bfe1d4917695fb2ad437e8dd087170fac1c5841c95af1a9456b4a7794ee3a5c57dc2af055a3a32577c31523712b8e81a841c95bf0f748208ff495af054c9364ad38e820a548814ac3875a107a55dc50b22ad176e2ed828104d6397255bc10f02352ad67878ce11e5a09bc78d46ef8b1e14643779024954f0c5489f45518e4e3d647bb85511df92a960da91d0953f0ca487281e321852a6e2d085a717c52a4e0ee8e3894ef0abc1558f1c946308bc1168f1104d63c8a172c40f05320b940ff83f707ae0c7418f88e901a2038c01349338cae1954499487185ca0e7416f4377862e262c381800d10e20ddc1a749ef8032003c0764833906642c46b649cf8a0216aa4a8c415020e087a49dc0ff001524b61f88593269624b48104939a04e37e41e346e38a3e06e42ae46df8dc61b7c134492da06e1e2c45548e9853223a248ec299031e23a616f904311d20aea200c3af03ed08261ee82090801239e2a08d750a7922de1ed91aa8e0f1c7c3fd8863207a1c1a453d19720e212aa441c36b19210ad615a82b707ad216e04c8093004d1fd613a917e8fd700dc21b47d38062121c02c93fe8f930abc064478b815e011c005474ba04e0ee410a434d8b9a0e8c18b85cf0b860d3239bc05514611c8645a911926711b6e322862d04d11af687390cb0d791b0e7b68eb70246390235fc1a70362036a358c647016212f2005c00b20511a06005924a8cd3002c68b4665801649921aac00b06a919660058cb88467002c11946418016490a312c00b1275177e0058d228bbb002c35845d98016429a2e9c00b1a89162600590ba8aeb002c64145658016454a2a2c00b0cd114a600588b689e3002c67f4457801633321e7c00b1a910f1e00588828463002c118439d8016504a1bbc00b0e6d0d8e005885a869b002c36d434b80164f5a0bcc00b02f10d1e00590808687002c9c8432d80163132192c00b17550ba6005912c8587002c88d426980161772013c00b004d092630980590bce0a14017824923fe09a4044838924f64c5a134c5e72315092630985e7050a482211fd0990b9a12f20d1c1331a85066e0379064832f048c8884139809a4a4a07dcc13261901f6022844c8003002c00081a3032e066c09c822f01f618dc03e87050e06161412486ff0c661d5494f85dd0ab609a42ff82c3047e36543408d9085871c048294249845e161430186eb1c4215641248269801a360c1438d3c849308fc5698d9a847f0a1c11f8bc8800304e4847800080a700bc02b80888003002c0d18197033604e411780fb0c6e01f400687050b121c0c2bf858500024864308823f04920c8c16186330bba1f4c2ef832d22aa013c3eb90f923ee0d1c22e8cd317fa014c030826906ea051c0f58c7119fe421a161c5850b1200342bf9219047e34d438186ff0c0648b435e8ca30a46078c91c8574849304e40d180010b0a1624006857f243208fc03e80fb032e066c31b83c1079e092435f855917023ec437f4249801604e40d180010b0a1624006857f243208fc07d819b045e1c143818d530c6617742ef8456847f00342a4854b0a9a354c9bf8cd2800301f40cb819b001a0f041e78001245a0d3455a800b01f6179c03e813903361c0c382822f032e000430185dd245a18cc0d1823f0492152c22b42499b060ca4659423f8a8a366a000c00b01f601f409c8197045e18dc3828703000217fc17485dc800301f407d85e70272068c0cd8637049236446e58e0f0c22455419587d90fae42b487c86ff047e47dc0008cf108ba15249bf4249801a0f3c1e0807d069e03ec2f381390346065c0cd82c304920cb43089155009e1f643eb87dd215a43e439d823d23ee3424005822f065630ac62f8cf9184a01dc0a381eb004e1fd404f42c3801a0f3c1e0807d069e066c55a41a3832e066c07d807d001a0f041e78d411b16179c14381a31b8645543ec90ad21ca32ec916834f064a2ad20cbc19b027203ec03e82c31b4e423c0068d411b160a1c2f387031b86308c8aa8323064a1f6483990ad032e287c00e85230d7a17f432c8df28587066c07d807d03462b0c2f382c31afe367c143861122aa1f643eb87dd215a43e439d90e523ee30ac6578cdf0f123022161cd090bce0a1c99a82c306961c846e98343007a179c3819073215a065c50f801d047e148c19186bd0bfa19646e5434b8bce1c0c6068c251846455419187d920e642b40cb8a1f003a148c35e85fd0cb63072161c2c31a210d0e3ec940d0dd6375a161c28725424cd42f387030c22308c8aa83230fb21f5c83990f9032e47dc29182c3198e1af42fe83428587333c158c14703d601042ec41a3a11e04e20cdc13901f6066c07d81390346423c31b8dc326b21a3c4f741a3892a11f4247908f181a36fc30a891c8337423c98a413981f601f400683d307aa0f041e7836302720e7456b81a306ee066c1e38bfd182a30942448c090c0648b41a587f3069a2fc460e8be905860ac21e3c00d07a616241ea83c10afe0f3c2c28495091a35046fd8da70c0648b41a587f3069a32ec6f982c30fd60ac619482b1151d0dde6c584951809)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2504790813d0276129c341419788f6065a11aced7047201c4034807500e63c0c7208f611e6600b413a823484733ddc85b8f6104723c841298e411a562dbc7998ed703c200b423f82752345094e6958b6f1e6601441e684a701462c7c0d18f611eda11dc1d783cd1ec2129c2fc8f4504e645ac3f08f8484733b5c1298f6d25da4b342518e991ec23ddc0418e41008a068a041c2ab00720a0409381e100b6312c0418f870e6a42b411c86fb1e89094e7bb8ed7003a3ccc129836d085249fc7204429850204b4248891e86db3b5c01c846d094e12647208f61050204b4a138fa31f09094e27a80390bf204647bb881f08da129c24c8e41027e3d8414081e100b6509c3f38f851f0619142738660847b07847bb42358b6e3dda00ec23d1ec208d4720801d1eaa0f347bf8253095d0b16022849a84a708d4720823d1ec200747aa83cd04a5007600e82c51ed9007600e8eb7046a390411e8f610d163e1498f84a10f950b1600e8eb7046a390411e8f61259a094e2728f7f00bf1a247c2401d847a3d8411a8e4100de0b1474c803f003a046409292731ed9007611a8e41007a08f47b0806f003a3db434991d51efd007611a8e41058a3a6402f82c901ee10b411e8f6100de09ac129849f09ca269409a8f8505c645fc49e8777215a10a400e8f83054e138449f80f1085e250c5fd922a858b017c2f982351c8208f47b0826b05564d1c08e80ab0ed22c1c33d84c322fe3db42728f84846b08d47aa824d06da3dfc11a8f550be600bc02c823d1ec209ac58c8e99058a3adc9668f6d025a27943e98be71f0a12fc26082a723b63e0a162c12105890db611a8f55047a3d8434784f30d123e0c16387471f0908d602c823d1ec209ac11a8f7f06da45fc45a8f851d6e4c7c2c5c497095f1a4c7b6436d805e1ddc33d90ad13ea0db4214846d1d320b4c7c14235805e016411e8f6104d6126411a84af1d6e0b2439b87350e6642b433d842904ae3e0c2d882d3257a3a62257c23d1ec24b3498f8f6d13ca3e1211ac23d1ec208d475b92cd1eda12447bb4235847a3d8424c862700fe09ac11a80f702423ddc2488f6d25da3a6409b82ab1f420afc48b42c5859209ac2f982c5085200747c182a7095e13cc7bf91db0b163e147b6848712e113ce02c826b091a13cc33d89f48b1708f43268f60895f12fc27087d31ed90b163b8873b0e6e09362458f76847b093411e8e4108fe3dda11ec24d047a3d5414bc4711eed08f6126823d0ef20a5a11ec24d047a0a5e7b684771eed08f63d4824d08da187c033826b0c2a4bb47c18e99047a1da433d917f04ae3e1416381150e2a1452126c7a90c3e019c1358235049a39042578f6d0ef212a414b8f550c2a4bb47c182bf1d322bec11e89310ed219ec17e8256852f1ea41268e41095e3db4254877908aa09ac4f88809058a3d12126c7a90c3e019c017858b1eda0a5c74c8b19024e09342f68971058e3e0c4208f848b1700bc3d4861f00ce09ac8b5812d1f0a162c31187350e6642b433d842904ae3e0c16391a0852f00bc3d4826b25da3d542f982970ed21e7421490f3143e3e0c1538c1a852f187c033867b22fe095c14b8f85058e3adc08a8131015e044c8da807123191ea60338f7f0bce27fc4f98e410d262c643d48f6c93e73dfc4ff84af1eda27cc1b692590ed127fe7bf861f04d611b4240847908e639047b68f550ef227cc02280a106da01a43b48eb70cf60a5a4f9cf7f0f5211f47bb47a99d32187c033826b13e6390401789f50cf606742798eb7058e04c4057811100e23c0c3d49185011127d601785e70e661da4043830921e527ce2f3826b24a219ec95f88b51d6d12be25787cb8d263dfa257c26b23263adc03484af1d3200fc95f812f0ed21e743e592751ea912be135916b1f0a1a4c7bf862304d61a447c186450dee12bc7c3876925cd1de630f826b026a04cc74c8eb7055600d414b87790cfa1ddc25f8f55215a22643e28f7e9013202476b92a11eed202630f806705621ddc3d591ff101244824f8c26b1eee157c3938ad8893701bc24d80a093cb04b44b8c58b22321fd20a0c1410d323a643c58ed6900f07840ed8ed70f163c0a368c6d1063e0dea26ac1ff0a3213545fd46ab8062122c8f345d989164c6a1ecc013001e072a1bbc04324150b9610183432395097e9b2840f27b60a6416f825d123a1aac1ec91cb07ae0fbc5678a4304be168438a8ae684bf103c9ed829905be097435582e504be169c4ff425f8b4e0ffc20793db05320b7c12e83d92396063c1bb825f157e22dc4cd813720aa414c04a8871106e0afa1ecc40f27b60a6416f825d123a1aac1a1820307ae0fbc1ec80d9019a038405c82e5031e0ddc40389710bb2087a4b8c9e517162902403c8070caa2b72403c9f307fe103c43489f513e2319440285a70e6227fc4668971034e201a4f9cacd13e62e2e32a88688d57103c14c82df0d56063a48ec40f07760c7418f834312390dde1f983768b130e8c2c44b7b9032436a15ac00d056904e6006813896f301648f74b6f801a4baa5a8c00d25952d0e00692928feb01643fa4aa587522a92343c0410d0d1d761d1875c865f11e48fe4241865e090222bc3c508ad2c8603a8c728d63003495444d789ae1ac258fc5fb2305193e32e864e89cb127c2724529a4d614a22c4c40f0b112b261298ac894a733ec529466587ea) (ReplayFast.packedGroup 6 0x287c07e84fb0aed002e020822f00da18a46d4831d004e432469586b11e423ddc0018f552466040448e823d08aa11c42af8ad9170208dc58d40039a56000c027800b1c8200ac7b080391efe17e42538f77245a3e1c0438f330c521ac462087bb00da43446d48f211eda3d14051878907423cc419584770e4e2e02043c02b000600e47bf8f770016390425387890e4e157c781801d1e424b8c7a28273159100e60058e4100720232029d1551ec100ae0058e41079a066a005c0871efe0224781800b1ec201e485b400b8006021c7bf80531e424b8c7a28d2b009e02247818b511e6609e402c82291eee079411681531a5a108c23f81431d6e1e2c0058e99015202d401593230e46058c39a87330e4a19ec8cc835d06b6051429c92f325f2128c25f8f6d0252031c06483e7052a0eda0a1c0531e42021c7bf8d2b0006013c0448f0316a23ccc7bb847f25c63d1413c81e5033a0484996877a8113000c0438f7f1eee014c79092e31e8a079403f819103f602242af87270516265a044c003010e3dfc0298f2125c601fc0c881fb1eee3d140f285f9009e126485b92e1259248b4228801b1e663e1c29182790f0e0c8c44b80e90309014e0438f7f00a63d8497080bc80a70a047bb847f00b6115401780531e061c9c0ed91d90111014e00e8f33045e000c0438f7f1eee016c02984bf005e01fc0278147232e01dc7a280271856050c05487350e663e1c39290ad0e8a48b42518f6d03da3adc361819701fa16c417890f283db08bc3c58e991c3e4b92029c0bd0006021c7bf8f77009e4b247b085bd1f0e050c7a285f9089e11b48cb8f030e4e0a040ed805b23b2014a0a1c5f1005e30ac19582852611021e001808d08da08e479981431ec218440f685bd1f0e3ddc0438f2105121c743f681e503b61f5c7a28f0321f201dc1b588b1218107b6257808d08da000c26e84db1eee3a647c180871e420a240aa81d103b607b47814239810e087600e8f2083db051c027843b09ba13643fb80f4810f021c0598002811730b47bb4087811a11b47a282910006022c74c80871e66184c1248b791e421cec98081ec810f023423681431ec2016c61380871e41022e046846d043a050c045421d9e8a3ccc12481f384723c82045cf450d123e141488fa30115021e14781431ec2016c308822f011a11b40018d2b1a5a181c9b78f450d123e140f98e990056049c34780871f061cec1ce87dd24923e1c2de869b09a507ce7b0861100fe0234236863703e63c0c7bb84b309ba20a429192f883e70a3c001878b01173adc0908f771ec2184403f808d08da18dc00181e50966022c26e873b0b7a07b63ee92491f0d05ee3c58e988287162c046c08d070618dc001922d0dfd02360018f45011a02cc790408d9e8a007479981431c8207b40468003009e3ddc0bd8f0320e2433403b836b0b8643042288535264907b60e8871d0752474c7b0417b892a076c4c7414380061eec05ec01d1e650236001808d1e8a02cc790828904e239043dd8f328167181c9b7408d8006013c148828704f639047908f3306ee181c979817b049d020e8478f328067044410e80b28007000c7bf808d007200ca028d1231e6500ce001808d01063c84303805125e642c401981f3218e093a019c0831e424bcc29180bd1ec2000c7bf8f7708fa00cc75b808d00d2181c02885331f0e178c37f92ab049e028c781832303a216e205ec1ed011b00cc75b8003017a3d847bf825302860232129c4af1efd02f672080031efe12bc0018f7f051e02f476b802d00063dfc6078f76817b000c7bf80831e421a247c286070bc202f47c1408d892e0d5a041c0331d6e000c00e8f331efe3e8c02f403380063dfc04180331c8200e625284ae8067020c23680331e42000c7bf82831dae00e402a8737184e094c39a8e991f0642b42ff84e70f8a0a9c046805e84a7000c08ec68f1efd020e0198f2100063dfc0418e4100aa1a3c7c182d31d32309c08e86890902003c7c282d91ec1020e022811d01063a6211ed08f1ec1047614185e7023a02ac1558b070d1e12fc8f68f8281070b4c11a403380063dfc76b808300663a6411cc24b046b1a3c7c140838c0e01440018f7f1a56020c720823500da20dc317805e846b020c720860700063dfc79988b50eee1dec392878f03da3d841978f6d094a185485887f31f0612fc74c811d01561f220f6c00303373dfc0cd81438c5a017a041c0031efe3b5c11e80830286162c7b04143810611b414793390e6643e409086070d1e4b141978f831f0a3db405ec6450179020e14793390e6643e43908f332162423c7b0868f065e3e0c26d8f6c80073b5c11a8eb700063d8424c83cd1c8200b409092e11e66007413a8f2100a242dc97980790a463c0c0e98143107e1cd43a692052311000e76b80031eda4bb42518e9903da22648588e411e42020c7bb41ed894617e426d8f830fc204963428f84800708d475b80610bf23b5c09280030fc21154695846d094e39047bb802d03da078479980850e6a1ccc85690f908b611642d8872700ee465c5b78f451e4209fc95c4003846a3adc0928ed71f0a08e423684a722f239047bb800303c24b1211cc23509ea3adc092823904a6011444c9233027648cc0368629045e36a405183a90d7e07da129ceb7024a13d4720813d08f6257211cceb71f0a0b3479982e3003a)) (q (ReplayFast.packedGroup 6 0x3d540058f7f006e3a6401e81f28057002c7bf802b1f06017c0058f7f1a5634b4147827705060a347208f331e423d14021860d04c900e601c8e4100a2002c1478f7e80a301443ee873b0fae19ec02a8f6100063d5401c8e410062002c7bf87371d6e4c7c1ab8f850c6a0eac799405580063d5401c8e41001641147bf405180063d540058f7f0bca455431d8f6100163dfc309808280732b540058f7f00720a0c790403980a200e4799800b1efe000c021828d1e8a3ddc05392ab0f761c9c2a186ed0abe2f3a028c039010500ee0208789004e052c2ae403980163dfc13b80031eaa002c7bf80391d6e179445a867b0fae4c5a01cc01d1e4200e43368f6c8073002c3e5402b823a002e0058f33043a3ddc0158e4124ee3d849a0822d0072002c79980031eaa014476b92e3260200ec7c385490abe17bc292912100d6051c34387ab068641cc02b40518dee00e40018f5500a23d147c385ef2686152402a40518056390493b8f610072002c79980031eaa029c02840578fd63a6202ac02b1c82002c79992771ec200e40018f5500763b5c37b80519f0e496c4b2403b9e8a002c799802b1c8249dc7b0861f26822c7c1f9803900063d5469693011f0e14944148f0304b2249c90b895e807300ac72080031eaa11b47bb847123ba3d82015c0a900163ccc0018f55006200ac01c877b0e76022a015c02b1e42000c7aa846d08ea3d8431390d48073002c79980031eaa00c401c80510f4d00e60158f2100163ccc13c805900063d54018803b1ec2015478180791eee42ac4d08f6d1f0e015c2d885eb04ae00e47c1405780063d5421a8b3f0982130c76b8f8304a23a6202ac03b1ec2002c799827900b2000c7aa803106be4adc3ea82550c3210d41638f8510823e0c2608f6d259a301c75b403b80163ccc0018f55006200ec3d980518e7a022a019c07100662b2a01dc00b00a100e6163800b1e6621046f7402b817a002e01d8f210072015c0158e4100063d540058ed702420a0475b92cd1ec211d402d86990a7601847a2403b807200ac7208d2b024e048474c8eb7009201cc5a1403980ba00ac72080031eaa002c76b803b00723adc02a80870f4e1cf41268084810f00e402e802b1c82002c76b862900063d540438f831f4202242368f4503fa230414588f11e42092c09b4087805639040058ed700063d542f5930d1eed00e602b805d005639040018f5500163b5c01d92cd1ec211d402d80850e6a41cc4b2803880af01740158e4100063d540058ed71a563db4243808700ae3d144608f210516031c0398b43009204fc04640c79eda00ac04380571e8a3904145800b00ba04f4046c1fd11e1021e7b6812d1c81015e0158e41232e3c0c02b80031eaa121c02e800b1dae00ec042873520e62594030405d805639040058ed703be074c7a291971e0500ae0018f5500163b5c01d86291a561ac4790802b1d32017475b80871d6e3a647b680031eaa130c15594050e861e845aa84831eed021e2548fa11f06021c7b084e50249021e0018f55052e2fda02ec6291f463e143458f6d09523e843428f828057000c7aa8d2b0d623c842f9806d219218a46d4840f06b2002c76b803f00ba00ac7d182d1025e08c493c9233013a3d8423681a71eee3c0c032808680bb12a45ff402b9d6e01b47b6802b00ba47547b0405d9e0601740018f551a561ac479085f30c5236a41ac800b1dae11542378f77010f1c9c3a8402b807e000c7aa8d2b0d623c843148da900da002c76b91971e8a4cf47b0846f1eee09fc950400b8c5208bc0058549005639040368da90082473c7bb90c9081e1c9c0f58687124e0c94813402b810e3db40018f551a5601fc018848700563c0c02b808d1e424b8c09c93011e8a01cc7c381d90d8617bc042873520e610d426084c31f06092c74c408d80563c0c0438f6d011a02a637e8f44811b000c7aa8487006202a401c402b801615243148077005641f47b0402b9a5601dc09c8f21232e3d1414580031eaa021c7b6848700fe08bc22a805b02823adc256802a810f002c0018f55011a3904043849d1eee3d84393805b232e3d1414585d9007102a63bf82850ed5021e7bb808d1c82000c7aa800b0a9211a47b084750c523e847c1822f1a561c9c8cb80771e8a04e4043828b03ca3c8475b815502f5023600585490952473c7bb87890e4d02260018f550df63ddc4d08f8680c31bec7c3400b8dfa002a015cf6d024603dc0018f55090e01fc09e891e8017018475b802b00163904043cf45051608f43148fa11f06000c7aa847500621cdc39a8733215a43e421391af1e424c747c240618056002c7208f450c52000c7aa8d2b00e63e8c09c8f8505163c840308f6d259a3e847b08f8308ea016c30b842721f61172030cfa31f0a000c7aa8031090e04b4a13823c8057002c7208f451a5611b40158f6100f63ddc09c828b1e42000c7aa933500731bdc7c3402b8016390402d846d1e8a000c7aa8f7708b21eac3d990730e7a26846158f8726023c82005c22f00da010486482c700161e240a3868708da1284013811902023d840548eb700c2471c22c400b80da432416386291b52103c69586b11e423ddc0208f45045e000c7aa8f03256a0dec0ee831d004e02a4005846d095212847b68f6100ca00ac75b80af1d3209fc39c402b80063d5422c87ab0f5a1ebc8398749213a) (ReplayFast.packedGroup 6 0x10d4457436382fe1b5428c835b86c6156214bc8bf02fe23ba148c3df104a35f2069c291065e167c069835b0d4a0a5c2109083113a4ef405c85a1078220043c284cf0996196c27d83cc878335f4490887c86b7034c14b889d1a6e0a041ad429791d61c5c14088ac85230cbc2cf8523052e0a441e0442f809644ea148c291116622542d08854852f0cbc2cf828101a70a5c069842f11a203a444882ff10ed10be14b80d3085e10ee46380e9060e221a217c29701a6158c21788cb01d210d644482ff10e510be40680e58b422142069c3c101a620342d087171099034e1e088d1116623ac2cc80e520da15ac91d80d3117e05940cb83b1276e009a1e0c3c10e2e23bc2b188ea86b7167445742978b424ef405c82130772420c21493c910aa0d6c14b44298b3a23621e6d08304264ef440983cd1095109e10993bd079b0eec1dc80d701960f321e0c8af0ac622b202cc059279605c40b283aa82ff31ac28c859703fe05fc81290210a7e084435a83b90782110c35e8223016202220bfc51902da05fc1e48c3d0112009c2309376879314642cb81ff0442409c3a58089079247ca197c32f0847167c14243e787ee4dca02cc1af27924f2c02c83c30772040c810926702710dde044917a86b3066c111432f908e0ddc4708291004a0c4446e832f050313e4140432f8b420d6442888c3065e03a440693d11026202c40e865718710cbe8c68373037e02f444f832f11a90d664658853104e0dcc1ac88e482d7147c0dc816b246d0f3e1fb820e879b05a41d580fd043d0f1e1d58220852f10844258297109d0eae08183aa876f4f341d083ab81fe009a1d0c103278d0dde2ce828486e70d5492b4371810a47121aac10306a90db61f8840b02890a1646e8025804a0a121adc70106b50d8e92b931f1cc50d76284915686b713549de435581fe02143c8434b8ff61c7c4318ad7243500961a5802506aa1644461435586aa16ba1acc79f065e0fd44504355804a1424461434d800216321a5c31110410d0e23184650b86003c227432f88424e5c356852c855745842ad86d906ad0a06210832e804b0094210865507be31944008785099213dc45c402585021c5401285a311c10096155850b22ae4d9438a8285004a15ec2c988d927a22d1c1a38835108e22941a188d4868f026c0d791610de607ea1a1c38d15bd009601282aa865f0f7c3dc432588864f52172c42102b613147fa42b1862e233a155c2ab10410a06140885085570c4414242578876095c3528c67255a194443590de852f437432d88010f0a133a140c71505010a4638b88a8851f16448424289813607d2142c71911510a062d388e084eb0d7c7e0426f8caa2a62134c3ed223d09965f28a3723622e3a12bc5951a5e486c0a988031b7a48c2129c56d0a6109461ef8c7b1af9093602391c3030d09262cf85a1150d08f6437856d0a5d08e61ec92aa846b0a7c05b4231846239841378f98846309b413c8e46845f3e341428fb6845b009c0c2818b01a241aa114c04d231108761fb821483e70c549cc405b80b607cc4bb816113a907ce0ac815d1445016e50789bb02b62dfa024c05b009100ae02d802a8077016c01d41ed80b60b920cec05b1275066e02d878a832f016c42d417b80b61afa0bcc05b0db5058e02d86de82ab016c1a6414580b624e20a1c05b1259050602d898a8273016c49540db80b6036a096c05b0d0104a602d8668824f016c332412580b60d52091c05b0c81048602d85de823b016c2ee40fd80b6174a07dc05b0b1103de02d8574818f016c2b240bd80b61512054c05b0a51029e02d84f0811b016c1e7408b80b60f1a044c05b0695021e02d8178810b016c1a3408380b60d0a03dc05b06c5018602d832480bf016c134402780b6009a02ec6190c09016e518886c80b3083c1dc822280af1b5464540559c9601547e6826f1d0d015614482711cb5014e1fa879e80a33e7c732826f1f7901262ee802a807314648bd929d0ab500b637e88d68057165c1a39024803b474c94b400b86e60dc41eb4009a4ee38dc7b1800925c63b2c0f0800b00f601d403c8f291d2604f40fa827511e1002e93b8e3700124b8c765802d1ec6078468990b71e92002c2a186ed09163dac8be87a70e7a007413a8f29168641c402481f5027e04ac47d401d9ec638dc76581e1132a47e40fa805920e23ca2004d2771c6e3d8c6898f390516079400e90b71e92002c24580311ed61aac00480590eea3ca409c8eca803b01d403c8e93027a07ec478400b9a2649dc980800b1e5201ec5a18049027e04ac37d8f631c6e3b2c0f08f3903fa43c2005cf631e9249dc71b848b26023b2c02c827523f203ec39985b10bd619ec12b8f670fea0b1c4208f688007002c7bf80031eaa00742448f76803b3ddc0058f7f0d123e1411a800b0006014401c84b1003a3ccc7aa8e41006200ac7bf86450e8e0b6c75b87370e6a41cc4d0867f1f0e12fc900401d80063d54015800b1efe179498b80511c82000c7aa800b1efe3ddc00e8f21045a016401587d70fba19ec39d88b525ee2de475b88071d31014601c800b1efe01443088f61093e12ba028c02b00063d540058f7f0bca014434486931f0a3db4272805300063d540058f7f0bca1f6483984370a461f5c87c802b0072127c7bb8f6108622cfc8fb8f871dae3c0c0f582b1028e1dcc79040518006))) (q (q (ReplayFast.packedGroup 6 0x12b2093c339013e055c36a8127085d0ce619c809f079f1684488433f8e021c446a690e88643170c190433982ae1b5464581bf0b7606e420c870107ee07fc2d483cf08c21abc43a850f0c5a431424c87ef067e0ce437f450f81d21aaa230c09f085f23dc20043cf8b760f3a190c5c70b8a0c8487444018b5203a41d9c51710863d8a04fc15707ee027c2cb887f240e05b40ba84f501a2085a0b6d2070daa14642ac80790b2e060443f83f7076605b411643b387ee408210ec843080229ba092c6d50d5d027e1fb85a9013e08740d98124843b055c36a809f0abe038c03a806f043a16a474980e90a1d08760ab86d507ee16a46ae80e3024b06a4269820f0352134c0f580e90a2604aa071c6d50c9a157428f8658813f055c36a83f70b5216f407481250b7e143c7b183b3043a083c8108ecb01c64bfc2bd8f490ab21b3403c809f1c6d08764c8821d00f20b643b39086843b15642bd821d03363a4a1d9cf630daa000c074864d0aba157c77d821d0a3e15d484792ff09a61d747948f4900de0d9471b81db0916270a092c0e902ae1b541fb81270c7a1184107902101a2038c2bd855900f2134c0dd800925f210bc964812507661bfa004c1bb0daa156423685031ec63d2434d86fd0dee002400e8f391ed63c5c41e8f288d37449425a46839ec63d24765885d1ec9118636a812701d2051c34d90c5009e1a0c22990870c7e118403584b28d371b5409381470e020fdc0ff868700f2071426984130d061ad40c584a100222ada341c3a30d051a1e34384ac8c7b03a42d48512824f157409385748b7b055c36a8c8b0b7a1a6c2dd81bf05b218f234dc69b0abd16f60ab83f7231a16ec2de820e8bb3475c2ec86788b7b055c36a8c8b083216a48c686af0c5a21d40df85bb0dc61c041fb81ff01d21aac2de90c5009e4b2437f83390fdd1aae36a86e31916106438086b50c7e128435585d50d46198411482be8d6b12d402082e903160d041eb833f0dfd1abe2dd863d8c7a1562355c4b50c7e17740bc829d05811a6e645931f09c5192e3258699816a12f2341c4130dca0fdc0ff8df515e24b4414d81c30376009a340c5a114f118c67d186308b9f0c842e791948cff19bc4a0466d9e6219a68478aa48ad7243c2b5891285630e8c158466591fa15b44b741278abe19342308127043919762af864d00ea1966269821c8c8319045fd464d8af61572320d3891a6d18f62bd821c8c7723e44a5825312cd18d61e587d08c630c5c1c0461f8cbe197402f45c18b82009a306d189225e12c2304c3170dce1962302c45325f217e42ff8cb08bdb1bac37983508677003419d45bb81a216ea2f5c501179917869cb89e08bbf182419745dd8c7a18fc02f452f8a5e2e22129c15d04a517661908d4c8ba74f74327411d8a32047419784452549170617492288b7f140427d8bc48b77038c04445b98afa02da2dbd08f263e415a2dac0210a3e4d6a2d8c0d109e908ee1ed823a89eb06cc27a44d381a2134a2c5c1b30ab6162603781f48aeb0fdc2bd851f043a4084071818a8acb01bc8f1454589f62f5a29dc5131d2514be5cf84db17b914b61e28df905d114a620a9027044606e40534251870a1ab412845238a3216543f1440194d616a45348517080113c60138d5d0de613c227bc1fb00de157a27ac1a9004d05ce6fa817289e70ba41eb44f1804e065c9db44018ad6380a0b9c1731cbe4ea4068802703661002273c2bb057e17d49aa4111912a102c11181b91156102c6fc83f70222349c008822d0d91138606880b70afa087226dc38915dd049e068812689b3126c9e581af0abe1b8c8b080750af6009c057821c89ab006c007818a89a7038c01344cf87464ad21ccc3db0731132e82a8320802f105424d80168993029c81344c5834a088a261c5c7244512fe02281fc86b30a641f79069057618049b78358895f27bc89844a38ca2356224ec43f09d9126e1fb9234892f0ec490f446b8b4229fa234c151004d108e211842088b731fc3f74025804a170221dc0250f9d10d61c68b9a88432edc38c8420885312ac3188c9488470c444b44421884225a41888bb684cf34cc13381ca88432f7c38b83c0879b15b42d543c18b3e2f8218fc31710f10ad682182bb11d20c7c15a4017802e088c0d280a686ef49844014359a25e150a172c59501b6111c91842858c620d620b1c16306ed009621188e1004a235417283c1115100962108025079a0a1490381c1078222a42e488a488431084142c429050910861e68281106900962108835050a167446c85bb0b7e0a14012859d084616d421a85230f2a1c7c5f787fb24361abc3f287e90d8a1b54001443588421e5438f83c1004a0fac21a88ad1f4a20ba21ac8d505cb1084172883488430f3420c82850b3a4f2446c43cd879a21421e0c71707810f362d082848783108c47043638d7242ca1acd07d08d601d4271432f8db21b3c02f42e5850a00942b682e4864b0eac813429788261b843894281835e481a109c40b06b222aa069c089043d009601288dd01a6211a0a2c21307724f22072c597037e0224042832481a70cbc2cf80d301ca0a040a2856d0e2e23aa140c0e5052e20bc140883101d20d8a14bc56d115a0a0421d40e581ca1c5c47041458e2e20ea072c0e5052e20ec4178419028a0fdc1b1c30710590a5e2b78569052e10640a283f706c6) (ReplayFast.packedGroup 6 0x93457f8d7100120ec438b85a9066e1bc417e80030a2a0cf21a0c81b1eea14ac7a5433d8a063ab479c8f291ed20d8487e43378b5214540048717049a22541d88aff1ae2140c79c8f291eca09ec523424d8b52029412642fda2921f82161c59f15b50a9e14090130d12405a140c6850d1e405213ec895022509e610190a4849b14547494245a6ae0afa121c2311cad090620483ef228210ac120905520a642e4161424188120a6482391410036132a019c033001222ec1d683ef083e102c17e821d8b42295210bc4b10c1a32b415e42058582180415d403380121c5c01981838b420442093c25d03864742088c59f1505043e2c286a107ad043601384d3016d03b614d84e0814f167c4cd405ba0f21bc4314810d0abd00ce00483ef081622541118df90b7606e4364822d009a00cc14c82ba80670444004400b892a12247344009848600cc005800900b616a438d80a70b422432019c00b0012016c2d4871b014e0812005c24312a6055c00484170e021c3414c805b054e15243518cf70daa03dc12286b701da18fc672800318ba16a428185131e2e344c7b58f6506821a5c3078ecb0d8a090439587f0801300241218952801316a402d80090e360d940058033024e140c0874127901a397c6ae8113024d043e2d48009001600cc38d880d0e1a0d9410b400b80b6060c0054033848600cc089810f1d5e1684537856d1305043e0878a6c806716a402d871b0e020d9401940ed81da090c0b9c5a114d903b612185a90a0614542b540098486254c2d480090e35027e255804509650026121809f001220342d089e70e9e29aa004c21d0daa140c02d83f3013e16a400485190502481c22085590a26044c22f8d1301da0c5c19f876681db45a40e2802101da4382004c6d50e02140c02d86a307e6027c2d4859b0a2609f4689800907461d9c5788ce504f100262d485131a26044c36a80030e1a152400481731df50026380835b22d2071428f85b500121714229421d8486016c126880d1066148c2d0821c849b090c28185a9076614044e4424382ae0c441e7805b0d46090c67b80f7048a1b54001829906220fcc04f85a9101a495c29480a705b63ae415e82bb0cbe17fc2fa8ca1049a05b455a868284f30f141e8829d0c120b0c90b424382ae09e402d86d5066e397c1d7880d0226049c0d984f6824f0ebc1f981270486039c0bb895b05750cde26f805b0daa1c04019c3f304024f4492b8419231a322c0198d2707960fcc15d82c1066e0cf442086fe84f316a41b2827915fe000c02d8279075e0c442d4851302da3ce46b88f2904e60d8448d427984f20ce618883ce84f309e436a831100b616a4140851302da167c3328f6284f3016c2d4828104f2027c188805b07e616a4289816d1a2a3d8c13e81150cca19fc7b4427d8402495c8c68c8b00e21edc325859b0b1a155404e833884f3016c18893d104f214648bd855920f2029449192dd218e28ec55a4279a7a223dc0528d711c723cac491827904fa3cec37e8f6e8a47112c3018a52888314642ac807922f50d6e4f7806b023508162d4805b00161a8c35c8519240e1b5467b85590a06144c07b80790a02344c1228441011a35b484385428017016c35c851907e616a429190b323be1f04000816f06ca1c6c903855900f20ba40139087040a002c282418384021ae428c90b323be165495287c1000214e42e985be814f105428c870124ae34cc053835b0886060a140c71b0562080428c83f30e020a0490386d524ae106464585590c5a00cc69391a1079640c230dc3fb07fa2d022c4c0892319016e02d895300b60f3c04f805b120a16244a5405b8c360c4402d809f142a18143a78bae8c37027c188861b176a46c450a461b86222dc2302d0b3110a434a02dc05b12a6168404f805b129624144888589a362259c28c93df129e0fec45b88f9050214762cf896c80b7140c02d85a90a03146428a871b0daa481c2ac92dd00f23d9416c84618d123da202dc09f00b614045108b7d23622f1a087c0f91691016e08785a9013e118428a871b0daa1c3402d821721b219cc2e085890af6160c28e851f0366187c277913101ce049a10bc5a90a2a044c10b81a90366049c07390e0821f16a404f84610a2a1c6c36a84df082e436402d810f0b13157c16c911d0b11043e0d98605095e043c96f812a8c0b0a6474990e11b920b7a2e0c55d0ab206cc16c405b8b521454188805a842f16a428a82170cd2157a2dfc4b9011216f68bd811d8db204722bad2f3057d016e4e4805a855706bc15544618b5211842d485150a060c442d4871b0ad720344e48f6280b706247668f630a02016a287c04523d9137e2d0890888c3146438d835b8daa0d6a1d9c5a907651006200846108e6186a230cf5b091a38d2200cf471e9a120471943658daa1c6a17ac045009e07d212dc4df0b19085e77d8549000605ce2af90791e52018c30e83650d8e1fc43be825b05ea47fa093c5c101aa009a04fc3f702ae049c04f859710fe05d410b80d109ea481a0b6c4f912c5038e38082991615027e0938157013e3cc40da8aa501c6097454a409f824e05cc09381570daa203438083f703fe027c6ae80e30352134c074849b05d213d42708113082e436433883210cc2410a04fc12702ae203404f84010b4215aa093c15702da049a217d0b10bf22a8a19cc7b70c0a)) (q (ReplayFast.packedGroup 6 0x2b8a012c61d00490cfe1fd838a867b0a1c54f433783a21f6a190c287267505061f98140833b122421840a983fe02a2004c009033a0bec5a942f38a8a25b2004c4f900110bae1c68336833b002427c8bae801316840048a5505f60672158c3cd14f9090614d829d097906760048172824b167c4a340bba1ba196c2664023962e287405d8bb280130bac0118009024a167c5ab412585e62b72004c02316a6008c175800901170c1c58e40098832008c17582010012275c04583f702d6463402b93d1037217643168124811712bc1fe84190e02080451288b7047a2e0c5ea83f30a321b5402b86b90ab218b419f91a108b618d437f8aa10a85008e17582b1033a0c8424b80230b3e09044b640238046022a190c19d05d60ac419089b115ea0c1486e8941100a05ac39893d10c361352190c19d05d60ac4190833d07fa10640b5918d24ae37e40dc80ff02720dc426f85ab0ada13ce1768b2689bf1f1c3e687fb0e6243744668b0286430bb44d1419d85d60ac4004924f02d64f440ce8b4701160c8426a87970f6a16ac2cf8b6489ab23342e48b38864326cc4d582511359022e9e8816b0116167c297419d801224042bf83f701ba083c9e8816b040210648c6819d00ae06e4026832104890ac626f82b1092f167c5af42b1892e0ac417989f685630ff445b859f17120ac426a8b9e89c3267405d897289bf0bec50589b1047a2d6406a861b168213561c686550ac1125e1798992866f0f7489942eb892e13544e5833700660baa26ac9cb175e28541f58c650caa08f44018bb50e5e007c4318bef085a054c94d8b70895f03640668588892f167c5dd417f82b62dca045c17f0792040c07f808b06e20ee406b8089044505fe0b593d102fe10ae4e28385137905fe17689c5137a27644d186ad062a0fdc06e93a120b500ae28c83c9187a040c0988370804707fc28c859702fe00042c683c901fe040c11f802300550f262cb83c901ae1d2a19bc16b27a2106492b918d1bf203fc0dc813906e22ed45c884db16e105ae0b5833701ae032c1d5808904410cde0b5817d078e02241d5833682fb0fd40be820e86b30c24589433d8066242a19bd027078a16e43a5425b8d461adc02f4241860a2cb208ec1bf05b1043e379855c8067002419b84970065039e08782428067002419b88bb006503560e086e522f500ce00483ef26da0cf40048519066e102414c83ef0066487c07486f906b2477c85980e7030a000413c403381aa0cf40048717066e102414c803307de16a4289816d243e345468986f30df20f5c120835904b6443432e84ae81ab0cf4004833708120fbc2d4921f0a5222ac37986f90dfa004406a8359023a144c430433d80120cdc45d80330c7508be9d5822e849b093446b4337806600242158895067a044c19b8aff1ae1132e0228452887b3d9413b8f28845f1ca4729822e8857002438b803307de10ac9b68d71087a3704089802d1b5910f601983368857167c49443cf9b9a43546e843b38d3e13ca1add0791f1d0cf638b8008866f04541808940865f42c444982bc85870ba415d427d8c8a188c33b425b80e24222126c7f921ed090e380858c846317d48b7422f8e52363406941f9808a010429f41cd80d601bc9bb41b38582081433041798af64c92053c243046208ba01cc1d91c4900ce004871707de00cc14c88bb081200e40539227025243bc898905300ea01c4127855f0eda0af2094c29907de4df48344039801200cc12681090072487c08ec201081222ec14c871707de0e9c379810f0ab2088c094801d01ce2324834820520aa05e201cc24d0066002401c8299021604242d48513243e22541f786fd0252218409587f9057500ce08e8113023a002444a87b724e20474004840b07de00cc20f87b7241a1c5c08a840b04020fbc1d383ad0dfa04a4693852d016a04ac562810f04b60b02019c11d0f6e00cc2d48513226a04aa08fc1cd1c4a38c40f18e38823b002438b811d112a0c3c523411d80121c5c08a81b30c9e047c01c83ef26da44946b8824d148e37840fc87f900de157c37586f10de60cbc08e86a719da10f426a86ed049106ce08f8039001200cc38b85a90a26140c13e889503661bdc37884a70942157c3438ecb0a863d8c36082488367144c38b8115036509f66d290e0823f002438b81150586193c01c83ef26da35c44558a47023e235c016827d1ba10b0e2d4853a84fb464435185dc849b22ac00441f980121c5c4558a47022a00e42d481f90abe1bac37886d90d9e140c66a8513094a193c30f85de83f3128424f850319a906ce7b486891ec902062e1926e80730934336803880e7161c0874039801200cc0008081049a0fbc20481b300720ec444a88bb05321c5c0fc910d04fa01cc2e7905f07ad09f646493611b9907e6004824d112a1c5c52341b38532382405080431b6100e6336842b0762102445d8299208e06cc0fc8039223909360048081081222ec14c871707de16a405280a7083e4db437980d50a2a04ac523802d05b643ba06ac2990402043c2db8558814f4504215862f243e0e9c37990cd1ac10206004824d04fa16a428a8081014a0934004812b01ce035409481128103002438b80810012210c2d48517014a1c5c1d386fd1ae23d9446b83b31c6e12541614081814a16a428b8843076638dc79c81e5014e020417b89ae849b) (q (ReplayFast.packedGroup 6 0x704318460f8d72183628d816f23bd15ae2b581770ad606bc04a81f48c13167c59645df86220bec18689188bb31ae484645d38ade273a2e7d159008f011c02081368a5733dc36a86730882012222bccf70daa031c29542a988ae0b8210dc21b0ac20aa410545bf8816234c8af83bd026111a604a81f108d116ee8d085c320b9069e0d38e508b731a3479e43c98b3224021aac3550791166e2cd800b8b72002c26a45b98906123c2488e6c80e33dc471e81e11da100a603887bf005116de7668ebd03b638922dace7f1c3a11f4739459ba1fe39f22cbc04f089d16360088af28b13025c04880268b0f140c5a682f715a116160078184848309042c641b18362069c041458180ee07ea2b5d3cb1cbe0eaa2aac4cf213115161c7923c8a7f457494081368a770ea48d6452f8a32239a14bd1d7052d14ae85985c0879716945ef4381a37e0e02155c2ab27950c6e1e5831b10e114a614c8b7a87ab0a641ea43c787560f1c0d5810c8a47033404184f5011e07ea28fc22903f90f5646983d48827104c8fd4517811e009a0b3c16702ee009a0bcc6d7082e0a64368837b01ee0eec18e81788a2b0c1c595450d87d61ab48a590510e15140e18682fb155d1406057811689f70bec178899e89ef163c2a044e987d61c1a270c307062223ca26fc68b1ef513567f69011091639fa1abd09906ae24ba0b0c975139a05844dc44cf8c5a423c17144cd85f60bdc4c6423393b61c6411944af8bea19842e68fa08467276c38a823287eb07fc1fb80e2846708cc1fa89e313a60c4418388fd270226a21fac9cb07ea272c119830705f612bc9b283070b4e261c9c0897e895f26d49c0899c8743169c4c0423393ae08cc1d083f586220c3447842338466272c17d936513610e8647a874f12e908ce0f48983061a25f20f4c5a713b904860f48bee80c30fd4380841900c246346fc925719520f64119862502420a942f68c8a82fb46341d09257036e04e40be83aa88d71b5c64585050c5e0c5c10084130e021fba18fc3f307460c7a0f4c15903d10556004815508d616742119365083d11ae00484318b3a11aa1a4c307069101861fb80dd00c1107e17d8b5a80c3463492b83d900c2083a117c59d045d0fa62ce8bb682ab0554004859d0e2e2eda1eac41502610f3620d815686770f2c1de835083174514728818a85d3167421142d18b3a0e2a123c3a7243d08be2d08a7082ab167400483c08263041c84a8950824f16745f0408d811a0f54117408b8dba103c0ff83f50746055418b86a3099e049c85c805f037603ec83d8247004e0d3c14f833a801304c4004803301160ba2004c009079a0ba4098808b082a041c10f81bf0e520b421e6c1310d010ba60618131175d0b4614c90468187030c098c13102da0ba2134c26905a21602174c2e9026304c49b2800882631684098898486ef268c18389ca85d300cc2d48376826304c401985a905d213ec1bbc5130cce19547b342e9826205b41744349861a28e2174c5a90262144c0198667056324cc7b3427987ee0374821866107ee0a6406e820482631684098800906ee0ba427c82b103020c1c1a48a4a845b103c0ff83f70532037404688c5056a083c006804d020a09e411643778f8e1fec64382e98b420ba21b6c101020a009a1adc307061a2a3a15ac40f03fe0fdc14c80dd056a063a1a4c3f70532037443f88c526f2410a137c253176904c609880090b420d240b9811119ee1b54335800313d209bc27c880110061cbc32a85ab061a1cb480f869510ba007a1a4c5a10f8e1fec13742e9826229b2117c3a3028104c60048409045e0fc442b871726da0eb437985a105d2167c09842e988820fc495d9139027108be0048717045e0ace2d0859f13d908be2d087171176167c218912714c105e6041820482632a1c53084db14cd03161f4865b155603143ad87611bfe1e343c082b2824b0fc406e88c5248e1b2206bc50306ee1d02061c59f0185016e1f7936c8013167c02d800901871c5c5eb405b89f2016a02ec45f02f1016e06b805b018602ea02dc05d00b6002438b812481af017402d803315e9017602d80090b3e01742d082ef0e2e00cc3338655149e1d3c504836d11b63dc202ec59f00661c5c1a4405b879a002402d83f1045e168452a840b11564f4407f82230112025c06b82150af60d6c098885680b700242d0822f14aa1c5c08a83cd0816088c45580ff0112025c9e8846d05d2016c5ac856d0b3e26da02dcf7300ba1a2402d8f6e85d30f3400485a1045e29542058223115603fc044809727a214641ad8131083e0fbc33382e9023e1382174c40b083e0fbc1119303042629dc6e88a8c826300b4554405d9ec638e47958f730262017474a42cb8e2e060a117c0090e2e16841e68111081622ac9e880ff044604540448097045e0ba42cf82f111b60fbc20f93ab05950ba61e680090b421c5c088840b044622ac07f8089012e04549e8851906b60b2c20f83ef0cce0ba432a8f808597167c0168ae8845f102c9e8822f059509be13789e8879b002438b83cd0b3e116e4ee856f17990f362d483cc886346dc53042cb9e560b2c7b943cd8a1a3d8a1a4c2f1126d0ba633782f116590436174810c847307bc11c402580c60092140c691050105b6281816c86770d2419d4269880e09a21c5c033084501a603484e882ab103c0aa437187ba) (ReplayFast.packedGroup 6 0x108c2ca8201035e14642ad917b0b7a1c1425b855281ff25b4062c0c5231a495c07f80fd012a211405e842701f646340d284191bf240ac92b870104021c5c09183f903aa3852062c59d018a02f40de81ad0b3e2e92062c0bd037a040c11e824d00a6109c515859f166a2f640628b66849b16a42df871a847b168c11e8b2d05e22d7a11ec5a3047906b646981ac837b14641a381bc835b0ea40d6423d965a16fc1838bba820702f411e8103078109269b28b5a820706f42838102847b168c8158b9f044a4d940298b2d08060c541f28ad284370e1410d4225a6ca2d7a081d3c927960f0c08141bd8a320aaa05ec0bd0e2e06f4406859d16b62edc1768b28837b02f4406884505d102f62cf80bd037a089444a842512b22c5c1778b4e844b02f417441bd817a1674211842515f2106c7dc40bd837a016405e420986220c1c49a41bd837a082492b80fb112a106436a805707f24584152902b00e506f60de82e8841306f4104859f05d222545dd42098b3e082210fc3051605082659682ff15d106f610481bd043e106c112421f837a08245da884505f62d620dec209108a014c8d88209108a06f2104c23d0412087c1d281ad882206b210fc23d04922ed42798b588413092411e825b043e099c5da805317ba08241c28b9884134f241e181af279608240a993af049a07d2133cbb504ce2cbc1768b6084cf168c5ee425b9452092611e805323620922126c095075509260de823d884a02f2112c7171769031614a8403018906b60d681fb0fbe025418e83b6843f225405e41e98ac614c20ead1d705a906f650582f1140903ee19180fb08d506062d2842282cf195459240fb82ce168407d8a4a82cf03ec2d0800d274e059a07bc3af0d461b5467b86730ce203dc12d85f70dfd059e1838a6c824f474c8ca8629096503ee20a800d01f60ebc815860f24ae0424085816706a60cec09393410dfe1b4c3878da905c1049e07d9257001a0ebc084810b076503ee0ab841520920036191846b001a055418480fb01171c0420b8d3307e6038404591cb01c503ee168800c81170fcc14c80e1019e1764160820501f6009a006c1550b4200344c2800d024e0604218800d064611ac0458a4b0e8220143988a6d0b92298a0c0c00d130a049c0c0859d09fd06069cf800d0e2e06045258915092e0922093c127037a0dda093c00d086216840068127059e27a45258741100629f439788bc837b1c5c0de41bf83d226120dec5a1024f003408840cf853e040425c80cf016d03ee082831a81b7474c6d486330abd034e80e8674817b167c093400d82aa003435c832308d6105430687c1099100360068154815311ec800409d820e105410f81bf0372034c06d8544801b0c8c23585a9013a0c5c1d181bd017a003438d92570a0a0b6c209400d87460c5c20a820107da42e407d85d121ea0d3c07a800d04d2087a04ec32308d60c24380884524ae4634054822504ce027437e861d049a08f204ec32308d60c2430780a9064611ac3808845231a08941339257082a187411e85df098e377433883cf03aa02721e7cdd1079e4a9c2ee86a307b1099e20a82010066099a307c6b70d661bac30f423d847a183a184c5a918b20c8c23585a919ba1c6a0eac7f91b3900e60ea8038847b442411e8309152d18961418f648487168c49441638a3208042ca8243096e058a30fc0f71915187616d8d65198508f6492823d11fd183e47883091311176614c83f328150a1603c82848a8b0a7c9144517909238aa27fd39f08450d8e38b836288d7168423544ef812a145a262c19b03f511ae1b180530e2e04421b1c05d05f611aa167c6d5240e0d8c28c85d90882156484390a9059d11ae029817287cf038415f43c785ee2b3a1d9c16703f9017610e805380a6017459d83c71691017602e82f715710d66100849b07ee13148158df918a214b41d9820f07ae322c8eb932a83831c5c5b8417d91464a046e6405d87ce01740be81c0850b0a1492f8c8a838301741f3880d05d101861ac895280bb0f9c02984ef0e2e272c02e8717231a064420c8df9038201840aa846b0396183c27f41c18e2e46340c8816b0012070430e84ff942a2e445da8acf07d615b42a2405d8e2e272c38b83e90e2e05ac00480570c3a16ec02e89c90c3e1f1c2d584ff1751187e50a871f0c3d1876380820100ae1b5430e461f90de2ed2251ca3f153202e425144ef89de1c5c1f345df9b9a228c64e87f889df0f9c20c870100a6495c65a80b505d2080401980091b26272c4a98b13176a125e2b680d6888f168c21140c38186084e2cc923b042608521f3c0530b3e2eec1e3c40b05cb0fb4561405380a60bec59d4163888e11140b1416987ce240424d81650afa0f1a081c10301fe05a404382e507550f3638082010a32364c25b86d500ae19e4316855880a70bec2ef805309da15ac00440538bbe014c1e6817d883205f2029c5df05f6125c0298a0a892f0bec24b84ed8b3a2d6a24bc2fb092e070438082010daa015c30e84ed0e3e407c50189b089db1e544d882eb168105f692b918d1bf203fc0b380fd012a3e6a030c17d00c110fe1838b2884af141c12b42a3860e2c9a02ec0570daa141c371849d09c606fc06d84ed087e022425c9229054613bc02e8678893b141c08183ab01b6127230ecd9306c6110416c91c08383106439487670dca))))) (q (q (q (ReplayFast.packedGroup 6 0x7c5f7824d11f901861298bdc80a7014c20d805680a7167c05c8267003e16742108053030500ce2cf8032809b02ec02e838a806701342cf803280a72254061403380c2014c00f80e3028a094c019811901ca167421180eb00922fbc302871f0f8e03ea072c06101c605140ea80e481f7174c5e640e581ca00ca06fc01f0a3900ce07d803300c2014c0718253003e05140e8832317ba16542ce804902b234bc35280df0a5e40da07dc03300c2014c07180b907fa22dc11e403381f6007c071814500c21674019835517c103ee030805301c6094c075c01f17b9039618880b881c70354042c05d0109037e00f8be081ab007c4ee40b9803e2eea046c161142901862cf85a1003e2a0a02bc01f02ad013600f8b5e8093007c5174033803e25b2017c3f709a6410a00fc02f01f61c5c00f800c805f0124017835b009a00cc0248057082e041c271829905be01dc823810706d60c3412f4057805e048a026c049005e0b4410f894a809300bc0e0403386c600be02b804d006601840248393116e0ed41988bef0eca201454c82ad02b21d7c3c183330d5217c4113871f0f2a08ec2d0859d02321c3418686850d1e194c348888d0ade290c08384e30322079c01787a321e61da43b887e908761cec36392d50c410186026804904a600cc45b83fd0b3a018430d80d516b50186019804d009222dc1fe821c806701240a28717064601345f7806104a62ed42ca8765100a2a6432882a102b234bc352859d03a200cc5db852f0b790186024859d028a1c5c0b9826f079a2eda026c049028a015c04680cf00c2013401980b90b3a28ac0248393028a14640b140b98092094c0198a28811b00cc024814500c2094c51483cd0b3a28aa030c5a1006627a202bc049028a074401983230e2e01841c9808d0832463492b8191017216740ac8bef116e0484211838b0ebe0ed42b6805727a20fe415287830666082403986a501bd02e60198717009207440469257231a10641008061028a0c8c380859d08460e2c02b93d103720fe4152807307ae1a7405c80df8b2a239a05cc253060e281a046c33900c31c5c2ce838b00c10126071808d108a0122046c0df011a02e2071c0df0622023447c40df811a038a00fc01f05a1023638b801f010b0b4405d404d8e2e00cc50a4049809201742d08984809301242ce838b01761382024c7170b3a02341c580bb0b42260a019c04d011600cc042825300920dcc07482a28093013404580df009210c206fc08504a6168453e4085809a022c02e8717010a4d9407484fb04d10216026808b0b3224042d0825a809b00cc18882d1010a0a2401981ff0e0223e40a28393009a167421185191b2612e40b14085867200ca026c307017623cc1298934806700cc045804d01be012636a81ff0e0214646c98559096e12e42208049010a18b4724881481bf1c5c019826f01190136019808b0b32037c02e81ff06461c5c2d4822f08320dcc9b2918d24ae37e407488df0f220a140a3914503964314020804d08260a5c2dd8521093a4f7433c80eb1bba1004587403383fe1c040b982e90daa015c01982911b26481c25c91c101ca0472148c1730e2e0a245da825313950a2620c83230e0202ec00b8358845f1c5c11741738e2e05ca019c009006602ea06ac0d516b1058e10087011b26058c956907f02a61a941484269817626c2133d39f0115096e05d8984849b4f0c8a58b3083d301ac0e3417f87c208dc1ca833482c305840b4817e81fb03f4110416982b2057450b40ffa456119407bc075026d038e38b89ca81730bec4d8408d80ba272a045c15500bb02ec00f83ef22be0b2a00fc5a1017605a41ea8a6d017605a41ea805d003e022c53e91b114ba0fcc046904f14c607a4521408b817601741ea825701721e542ce8183011603fa05cc59501c21c7c3fd904f23ca13a415b889b0945007e02e80bb02d20f5400f8a7914fa143432a8a5d002a21a40c1843107e603dc05c8d0f01c5007e53c84f90caa321c401818308621cbc00f8cf7203e10b406392c083d31e5419f416982ae05a453682fb14a905a640683e905f613b2092c137057e0254127405d80ba02ec0b488190762215c1e2812482d302ec02e83ef22be1c5c159405d817609340b481730b42093405d80dd07ee083c0a9852902d20cb402e82fb0176420c0f4424d942a168411e80bb07aa27a202ec2fb00b907a652b93970d5a07a43ff8a590f0614ec5808a50847b0bec505422d881e4ee210dc5290459040e40b810281870fc4061421387e244a20eac3f1042506961f7922e82eb16841e5416d80ba2cf20a2c1d102a902ee2d080ba81d703ac1578e9a81d703ac7d6412da69e4a040fe4111898a07f205fc09b098a175a05dc0bf0e2e02ec08841238b422972085c53b154a3cc404d908e82130fc41d89128820705d45fd91c50096032c32084f5051103161fd80c481ff297453f823b0cda298a05fc5a1017629b42d080be81e3146422b40c587ba0c5410d40bf81760d2205ec3a906fa103c0d38026817702ec38b80c5121602ec05e80bf02ea04b49de804b01fd02fe08180c502da16a428980bf021602f40848087017603c4096804501ff150c37580c7191503c608180c50cce03c409582b0817f495c05dc59f0c120314081859d084602f4179814501fe28bc05f80bb17ad040e05e859d018a) (ReplayFast.packedGroup 6 0x3d7a19dcf011ee607747a043398caa2eba19ac57b0b5d0cce28c91ea866310ac4e089b8865b079477e41d38b6e0cb40e981e11df90cb671c81d71c4d09061e8824085d715f42d7429b8c9a16ba0d9c29b019a02dc25d81b2844b1be42a14123824606e417d82b0835b4d94024c04905ee039a07ec0fd0019048e1788307024504c6807868f2015038e07181310e2e2114176413181c608940d6915f077a0fbc205813104920ac4181818284930bdc1788174844b038c38d41bd8dee4a1a071c0e300560bdc0de416b82d601ca0dec719159d05ae38c8ba901c70bec015405999f615d2015c7190e2a00ac9b282250b462d6a015d36516920164071802b26ca08cc1ae89b280574d949e88b4126ca05ac0de8b5926ca00ac50541bda6ca0bac3ca834b16b105ae8ab8b5881c7016407193930465038e0b580e30e2a06f4124936527a22d1c5a0838d15be282a0b5c1bd04924f449b2816b1682136c59d41bd8e2a4d942d18b5e81c74d945a440598e2a4d945af902b26ca2d049b280e30e322d242d18b5b00b215ac5058b3b070a2a9a071d365065a06f438c80e316910cb69b28b58822304bc08843279b5216048ca43238caa2c7218dc6f1182d0c5e04e80328613170c6474297852e145c0f281e31c450a5e7148f0903c23afa069d09101a5059e32b8166849b195432b8a4882db0a5c26d816c821b09342d1810c854f05c4183817485030a04153868b0d26406a182c1ef08d10bfe04790d085f3129c02284508517342c146827304fe0a2c7a68f251e261ac471942f38912419c3cd40098012346a177c009205d0bb6004858684670024119426580120992174c0090af10666004819885ab00241c342d180122c8a167c0091b090b2e0048ca48583002466442b78012261a159c009134d0ac60048af6855f002452d42ab801226d2152c0090ae50a8e0048576854300242b8429780122d1214ac00914250a460048b6c851300245cb428580122e52137c009174d09a60048a8484cf00245d0425b80122efa12bc00916c5094e0048b32849b00245e8424380122f0211ec00913d508ee0048a7a845f0024532422b8012297a113c00914e5087e00489d0843b00245d8421780122c2210ac0091709083e00489be841700245c6420980122dda102c009171d080600489c683cf00244f141d5801225e20e5c009161907060048a4c8373002458a41ab801226620cbc00915d5063e0048abc83070024557417580122a720b9c009148905c60048ad082cb002450d41638012289a0afc0091421055e0048a3282ab00245764145801227f20a1c00915c1048e0048b4c824300244ed411d80122da2089c009166d04360048bd280bf1c0c382805e82130ee4945410781da0032064c009199203241c28307161903260048307149a02b61ef8e8b04160dc42b087930f2a194c32a871f10c6057c193878d015a032439f82fb045503b607180ed02ea017207ec0090a2903b607680e3108a03ee004850281db038c38d404d8012013454440eb801228b2073c00915cd038e38a80e317c2169c20f936514fd03969a48465245644740fa40e38b460c3457440df85f62aa206bc07524bd0356207818e81a30db409e40c38a76127c79840bd8012326203dc4dd25fd002e2cd800b00f613542438fee80f7124c637407380122f2a00cd37d2519005e029842301d2126c00c805308460d9400b402f89360fdc810820f0b62193200bc71b00a6108c03d80bd002e0a6424d83f7082e33dc03985c10aba357427a802f01d902f624d83f70dba06d405e864d01a2085203dc0530846030c36a849b01d21c6c00cc5930b5e01ec00c801b09e21442061c0530846136408980530846126c1fb80ed09ea157c9e2864d2042030c6ae806f01d214442d78e9301a900be14c83f700a6108c0ff841719ee4434898909b0ce20b6c0178205154a19842cc80e681ab00244a282fb12ad030e0b881650219014e029871900a61c540618311061a090a061c0530e2a168c5dd405380a6042400680bb862200ca029c053017640cc59d80bb0e32030c05d805305f240cc5b840c3817640cc029894a8177002402980610eb200ca04ec0090eb101860048b8680a7027402980610286242a030c053013a0c8c030409d801202745ae40b980122f6a04ec2fb0116168c00f408b80121c5c5dc408580122e72030d22107ee01ec3b1908309360344030801b035603f40cb852d00ea07ec37e821680c303a4288405d80122a02029c0530622250417d805380a61c6402e80530e2a168c53a405d80a61c6402987150b4e2eea02bc6570caa2c42029c0090b4a29cc38b804d8b462a2a024c00916b900ce004896a803f00245f1400d97720026004800d00664e9c02b40098b3e007c5c48049009a022c0048033003e014c2b4856f02b234bc352805d0b2a095c5e485190a8214f4027809d0305017602491b10b3e03aa029c04d00ba167c06a4049809a0124029803326ca169c4f4404d8b3e0214004801f02aa01248d8859d084603ac302845a80130024019801f26ca060a004c59f009a021400f80610b3a108c00485190c0a165427487c70b5617ac06f406180a6007c483859d0716035c504404980a60122026c59f010a013400f859d01721d944028061003e1782026c053003e28d4129859d009a25ea05cc38b009a)) (q (ReplayFast.packedGroup 6 0x1ca0b2c47f00e5058e23e807282bf11ec039415d88f201ca0acc47700e5055e23a8072827311cc039410d88e201ca082c46f00e5040e24a80728203123c03940f187a6090202cd2ff00b1032620d80ec818f17e417c402b805606b2062c0d90a4502de1cb8393071a2ac2056c42b06622632045c593225601043fb401b80361612017c715005d01862418072805f022c01780ba807702b4115402f830e1c5c36a82e919ee00ec030820902ca00bc10f836302b2031c8bd8519040e239c32a821c805f042c0174061835a01741ff818702320ba401d802f00c21b5405b871702be33dc062841d061a23341c181ab054e06d40bc40c587fe1e540758307021900be38b81870076057c1748417035a00bc0068105010b0184160841d015a021410088b70529021618a8084815b0adc45b823c810b1e4c0ca8120805f1c5c00680ad00760ba404280f1005e055c1288294805f02b4174808501e200bc8d8838504cd02b60c38060810b1c5c0c3803b035a046400680610582021414481630476085406280ac810b321c4028399010900be0d682c102320c1c05680c9005e08ba01dc2e919ee19c40d681870e2e00ec08081030a5203f2081c10302720f2413c4139827201840ae83070395057626d80b882730c1c1594105852205aa081c257043d040667b86710daa040c8bd8441212614aa01dc2e9030e1c5c0858105043e08240b880890272096c67b86710a560a7c08086d5016e45ec0dd803a82731ab49cb815d23721ffc189878307ea05fc0dc410585d21c5c10d830d054d02de0e1810504ba05a201dc139026e04ec27291c10ab202dc2bd858900760842017c1ad030e08ac1c283150daa09a40f9913f02a600bc11e4173861a05ca0c3c7150e2e069208bc58d022e061a182cf390b723cfa174c71705d90b0e32a8acc81f3290c07c8aa8852f42c47e58d690a661aec22781f920590a0689e85ae84c701ac8b98db4823f07f408f8232807323b401c82968297052c0a78260817f440405f426183ea02fa05ac4d7097a02d409b40138026006c051420f81060db409d41c5841e071211cc0830585045e010801b022d037e18680de8017002c25a807282c305841868336841f1a4c23041d383a63d9c3498f7883a71a3c3488f64838b137c7b241b3808601bc91581c507e6028405193931cbe06cc01341c588ce170c8c141a58e360a4c176416183a205820adc15902b62c120c7c08906ba087a0b5c201070a083a054c4b3015201ca067c40100e701cc38c80cf175104366a880ac819f0c3456a40bf83a608ca04fc38f16d502260448397072a0822044c1710726063a00bd3812066005a028c0510112465c1b5807720e2049c0548073066a0072044c05106d600741b58077110607bc0a781c5017e07bc1b58077029e07140288519219a170c4419071232e027c453808924fa033c22940bfa6ca0292053c94d12aa240c553894880a3453c8cb8051014e12cc05f810d034a01448cb80a7096605ac05f823912c21c641888bac847305ac22341a5a32e029c2598051061502fe1b580771c5a1d5486c93a2814f0dac0f78753110607249b2912480a3465c1b5846d047202a2018c30f01cd00660738019061e00ca00cc019274e012200cc03100320ec41f79129034a36e4073851f1b9900c61d8904b081a0f141f782bb01c20af4040912905de045400c81a503a2039c1318051060a373423680bf0dee029c09e85db25da01841958dd91c9a00c417440198762412c1e283ef2252069404780950136098400c80e1026a0a0415e8305895e228c0734281963e46941278d0705010b6e0e88ea71d5e3aa475881f105e63a82088c50b02210a4e38a88bb048f003418680e682bf091c10483dd02bd091e1ed83e302c90656202878d0526065210ec5950439085e267846682ab055411941e7811e0c12054c34b069e02a41ac8e7482ab062408f401f8e32007a088c35b0136044409e401f848e0b6c00f8155035a169c0b9401f874e007c81186f102fa0dd44a89023042e0e9c00f86f106e60b6c1b281e686e704b429b8f1086cb408c00f8217074e1bc40be83750a6e3c449a7915a83cf079c15b42db8dae007a10bc21711a60e0c90f801f0dae08dc2d381730606070211bc1550606044a10bc383243e102442b801f20461b5c0a281ad042e079c1ca85a70409079e2d381e6842f08ac0b98395056d05ee3488206803f0e9c0bd9129077a20ac10b85a70e32007a10bc71900b905ee2078857204644a41dd83ef06f20dec16d853f06ca033c38c817b0b9e05140d382370606085a11bc3951e223b1411b81591409069e18182b282f705ec0d384ef026d0d9638c836486e3195c9fe436581ce44a41f7866705a2408c20783bb06f20b6c29f836485070a0c13f828d1f5d0d9678e827f1e7d0a0e7ee82831f3905160ba81ab028a49040c74169881e0e0204ec09d00c105860b0816914190aae0f18f3685230e341c9829084af082412d84db050907568d881d509b60a520b6c2ab02da095a179c52705e5085610e8215070a0a221b1c20902ca46c412d435d841e0e440d5401f8e2e007a1adc09b0a1604fa1acc34f08f23a021aacf171f8e485472a434f869602a424784771ced02a6249849101510d2e2da8e1d092a11fc7ff4349872e039a1a3c66f15d10cfe7bd8e3f24ee) (ReplayFast.packedGroup 6 0x27201bc249006e03f401693410dfa05b40a18f9d01ce17d44458663060619249d982b08287092401880330ca21a440a18f17060604cc43382b082db09240169341006200cc0b68651055a1a440a182b104d63ed4099886682db0924073830304d60ac47dd84090bea05b201bc21301fa1c5c01b827f01cd00de0169341006200cc0d5809b040e42f401b80e6840f00b49a086510d0a050c13993611f2506ae0169341035619448fa8142835709240169341013e06ac2fa888b0cc619249d98228835703ac01b8fad0356078c103421381fa00b49a0803100664e7c1688667053e0e0c1098249006e060a14fc03101fa00cc9cf866705a200b49a082490dfa084c7ce8fbb04d6060a0b6c3091116130c15440b787d60e2418a80b717dd00b601680e6828700c401986550cae050c1f38174805b2bf401682f70dee027c123871702da3374114c2af0b4e04720b6d12f269a08a490f801900b6150c0b642978c4e0d5a14ac09f00b9064e0228192813f00c404f427780d20aea133ce271526032a0ecc1eb222d06b603f80cb03b20cb20cac5ff099505ae0b5815900c2399a0c9c04b027d02de0ca875a813f06b40194089816e027a01bc27304fe3e42004c009026a12a431190d5057e064c27280370266022201bc6cb006e03f20c9c009095246f2044c28914ee099a01bc4a9003e1c5c17e4009801201ac01b809b0a16141c11981930c5e36a486890cd003e3cfc0d2808883273de40998eb31e9e3cbc9998f70806f1394148400989ca00dc148862f00da04cc04d850b1b52434400f80fd0e360ad40044037826a04cc7a782910136141c1198f5d1d663de430881191e5e3a5c77f8277059200dc055903903260d9a148cf4f1ef204e47ae41b388ce170c0d9933e85133d3c0868f5c84d30ee49b342679fe23eb48018ebb0cfa3f220e7c1cf1c723d2c0ab8f58839f073c03981651e8d09961b0800284bb00f421c425b84b63fac73481651fbd096e12d807302ae3ff212dce73021a39f212bc5ad0699094638c8bb70b26240421f424f9d920aac7ac4241819e47b4117423d9fe63f9c0b28e70847708bc55a8370845f08bc11d816302d23a0a11dce790206400a11ad1d3003a156a117ce8720320594804422b8dfa002a10ac2151d0639bc0bf8e86842b08547f881031fed08560c380732031082e32b832283ab075473c8e83021a39ba0eac1d51fe205947f241d580e6055c801418fa15605ce378855882a3171422284bc824738e40b18e34820338ec10a8e3881f7169c53540f9a5fe01f409f40bb8b5a040407c40b98dba193201dc00d005e032405d4009801a02ec0068009024200bc0d280eb26ca02240b98e8b0f2a1c7c2d28bef041500260048121005e00ec18b81ad0692048a01dc18f001300240d682cb0065002605c802f01f6089c004803a81f703ec2d28242817303ac18b802f035a02e4091c2430b4a089a05cc3eb001210743ca831f0245027605c809d006606b411581510b4e082c01782648173075405c42258baa4cac6a642218e32048210cc7150241027e056809f15820e24559409f9382027a10ac17f1c6507be37e80a883cf0d7c56341cf9c6a043471941518b4a08aa058c0b102a1068682b8859057d0606092804f097d054626884bc821f1df43e141098342082207ccf4d01f23dba077c111052d032e7188f3b03b63bda05ec67b0fae3682029c3c5234e042200bc3b1017a07bc0f880ef002e08840a882151a85005e0778017017a07bc1d4810f008a014c22885c70b861c54233939b0dd2032a029c017017a07bc0f886ef24560864029410f83e2089400b81f10df229f4376834081df026c0f780bd021e108c04986fd0de6154424f85af0b2241f404081d281971544029c42301da29c200bc6fd03de06040778017245607c405e80cb066a079c029822e819708d40c08017008a185407780bd03e2023c029813500fa113c85882bf14ee073c2e185830a3613bc06590d121ee03245484235830203bc91581ef045f108c10cc6f30aa1005e10c80ef002e07bc0f891cf0df6150c1d786f50aa2108c0648bbd143220e45ba421981de06049158124842f43dc546412584463d6c7b7810d1e990406080817102fe3d8a080cf4b02023d2207cc0611ec903be1d481ef017a4e6c8e9806f03e21bbc1d78549030208641c180ef05b2119c93b8bff0b86441409280530ffa390c16d8217060243dc07c8918824b170c2888081012a04cc092824f05c60c0487b8a771519088e111816302fe3d1a111cf5902723d2a10dceaf1d56043475441818136086c0c0421f861a248a10ec311061e2b3a10dc0bd03de043e9cd810f093e0cd20f3c045089a073e2c791c881df0cd40e7829a81970db411a4053a72602f200bc0bd03de07c4895803f0196014c00b8423051e43b49cd40cb83e2164c81083bb225604d4065833503cd005e05e81f1225600fc00b81ef00a603bc21180a12736127c910421583e207bc05e8151044610543db822082a3088c1e18221012a04cc1d5833502a102f61d880bc8423150c28c91df113102f605e8033001a0324017871a817b0ec405e420988da0a8a100c46d086d07ce23682a0839711b422e41c388da1162039c48b00e506e631c8072830f1234039417f891201ca0bcc48700e505c6242807282d7124403941698902))) (q (q (ReplayFast.packedGroup 6 0x13f44a940a781c20cca027c0ab016e029c027810b0192002c0f881eb0172031406682351145033605b80a70156013c064800b011e00640664035806a0d7c19040c58156032404a86010189032605580950cce006405386f1023207ac06482b9027e04ac10f895281931bc408c81b50352029c0f5810b0156458405b857f020e039c06f820d031a04fc37e92270236032206fc6f1023206d40d480a703d6042c2ac80790156025437e8667003205dc1f98239043a032608582351ba2248a053c0a70dee0322069c3610735033610e89228193029c2fe80ab012a03168f481c4814f0314053801703ee02ac04a80b7032a023c085858b06a6032402186ff0aae0dba062c0a702160314064c6f124ee1562062c0b70156025405381950176029c00b81f70156025405b81950956155c37f8ce91745029e0fa81fd035e06d402880c5075e02dc05590b50326025491385ff195a0e0c073801923d204ac17180df014d031611581fc809f013c85a40af81f202bc09e405981ca06340a5855c80af08bc6e2868f0d0a402c0b28e888097023c00f90b10096047c0fd8597245a4d4c2e1822f00ae0dc42179137064d015e04781fb023e051c15f8269018a06c482580c9064e3734161404b811e007c85880a900ae016400c80cd048208bc17a8449009647a404090cd0cc204dc122864907720b84071858c819b016407085cb2162194415f87f3009603340a8815901a614d429c80f1077e0cba0acc651057e033427a80c90671015e00c808f0cce08bc1b8830d00ad05167a58f59020a3d8a09cc1391fd63f840ae8fee827305147fe81392021051608281712001050e00c8ace801b095c006412d84a2003205dc0bb001904a692e800c8117022c0064121a4a6003208ec4f700190446088800c82330a6c006411385020032085c3350019041e175800c81fb2aec00640f986b6003207bc28f001903be974800c81d74e0400640e9a2560032073d221001903862c7800c81bb142c00640d78a120032055c5af0019026e2d6800c812b1644006408f801a4e4c00b809b012a023c0558f3701ae3cea055c00d011e4e4c04d80ab1eb203748ab8f6301f204147a540dd81ba185444c8f710d1e3dba06ec00d024a46f47b98685095e3dc2055c00d011e4e4c04d807f01ba02ac0708125044646f419f84af0d0a0a22070c61511323d743478f5a8157003409a80950136068c00b8163021a02ac03e8615113242c4227858f1e3629dc15f860301de09fc1738f7c8157003408c812504360a2c7478719237a02ac7a882cd0c2e203c5548acf1e4a0c1c365825f152d0376006915701f201860308f57021a3d22030c15900c23d1a047d277001a4e4c04d8095011e03748ab85af01f202ea06ec00d034604d4272908f08ce155404081b3060229dc15f821681af058c0868f35247e3cf2069c1f7002e07d205bd157001902d62d38be0815b191c05a405b8432016c9b281be813f035c09e409da3e2453c1714089a37a003203bc07705c5021600685910c46034a03bc6f10d961bf42078823111d01769c9800c80b7277400c84cd00560e82029d09f1b4101363098da0807700ec0654049a70e003201dc089015900e679d8ef70a9a3cda019c715001900c6037925e803f12c4067401b835a099a00cc719001b00c4019801b0032091c1f780490812007c00681ff01ba4e7c01d86c8801b03ac04f805d048e00c40198049003e102401c8019001a169c10280b704dd00ee112827880731c5c01d40378c5a00b60169098803300640d2402d80de03da00dc0fd00331c5c54d8294801b00340908247006200cc00f810b0e2e006400d811d05e2044a00dc717013e169c026400d801a048400d87170032050c2d18236803700c40838032801b00340188033005e1c6c09083b10032006c0168d71006e228c6e6809b1f1206e47e682731fb900de0ba82f1030500b600d802f0e3600641d8800d274e04b4073817d05060c24193401b805e1c6c00c809f0cae07042d38112801b00b40068629006200cc1238037080e007c1d390d11a06215c029801b0c52340c95180390441014e378839e806f091c006875708122194172800d0c52465401b80770d9600b400d8145034e00e637e8038806f00343149195001e45343ab8247006200cc1f788bb228204a48cd80e1140100b6006802d075200dc01880330c520bfc3148d0303f500de01680310066007c123402d801a18a401683b1064d00b607e86fd0e3600343658629005a0a6420b8293229a465484a800f231200bc16a809f006200cc07380c9044e0a14121819f102238a2016c00d0d9618a42c0908a801b014c38b8053005a003458f82e5081200dc00c8043075a016c1bf82fd02da088202dc02d001a2c7c02983ad006200cc17283c3006e0fcc37b83510de21024811801924ee027c2548091210e157c1108199022a0cec3458efa80a700b400681a5163d0036123803700b61bf40d08085006e003400c83ef01d200b40188033243e412c37b805304d20274070827d032d068600682e5075a06f2042c717001b00dc074802d006200cc38d800d01360bb414c841705be04bc0d0400d8e3603ac04f82cf07d60bb420b8293010a0032074c03100660fdc06e80e909cd065e119816d85de0cea0a1c1970606094a04ec09f00d6072484383530422) (ReplayFast.packedGroup 6 0x3c003823f27824a5437b8056800f035c06e85970012006c227800f000e047c01f83430dfa035c00680dd0002015a006c01b026e035c06e803701123e8c00990b1001a005c15f90b10475003606b864b001203742248d0706da080c0064013806e037404480ce8013037400480890026035c06e84af0011004e004804b001218dc06e80d70026112c00f807f00c60cfc3428f5c80c7018c3428f51021a3dca031c2891ee1007e0ea8685003d012e00d9277259a04da004c0630096002401b905880c7037406b801308960492004c0dd01ae004c22580010011005e06b91e88013037400b868f0012085200bc68f01ba005c6e240138066414c2e1801b01ae0374000802d00c601ac2fd82310dfa01cc0ea808f0026016c0458a7720ee28142fb815b1dde3bac0868ef280e7035c105406b9b8a0a44342868f003a04347fc4063a1ae01f402b404d8066414a01bc01b01ba00da025c0d701ba0002006c51b001900b600d80dd005900fe28c800c803f00fc11e810d0099006e025801f026a03740e786fd25ba07ec00d805a8097007c09a80dd0095007e06e80d700c604d400f813501ba035c97680631c763dbc0b28f5a80c71fcc2e280b10b860b4c85892ff21320d0c28c800d03fe0efc1e882bd01e501865e185a514e9016613183ab03d1013e4938259008210440db8324806b03ac33340018002020423380010a1e0182000c081009e047c9a98001001600d4378846325ba0462000c0010a21013e00086fd0a22002c05b8cfa809704040258103030e3d2a025cf6f00e63d32010cf6f0a963d6a00fc123020605a47ac400180661944000804f0136484c02c806300d601ec01086fd0096007c120887b11c60f641b58ab500560d1c7bd8f73020638fa010d351009e194400a806b015a0034031802100f61484000809b00b2047c29a807880f7013c328801500d6000404d8059014e33ec03cc4af003d01ae02780010136016403540218042053c9e0800c80c70004027809b00b2018c035c61500c1018e000804f01360164328801526a202b4006814b00c61484130806b0a6a17d400f406b84c2165c0e740638002013c04d80590ca20054053855f19f61bc400f40598ca2005433380eb0102119c2319099015a029c00780790aa602fc0fd81f5075e0162027c08106ae013c030c4af0249013e0c991ec806b096c0b5825b006a39ac0828e74809b055c742403f807e4012021c061028900fe11e80731cf500d612d815f02f23f8200ec1310d121a14804401782fe1a247fd4005811e15240e88017003a00d4002810b007e18dc026804f0cda02840b893ad02fe08d402180c9019a07dc7788f170aae018a027c637009e005c18286370956117c055854903a21a4c7b182f31d9607ac77d80e51e5202e46d4404d807e00d4002804f003a3d243468f4e807f007401f8f4d24ee00d4002810b02e500fe01a8005003a042c01f831b020e013c090808f009a014e00c821c809b258c7b284c11ef100fe01a8005003a02ac01f9277017500fe08585590de2049201ac01d00d601bc04980df0249001600e801703a2001404c8041006a00fc7718ee11dca49dc0bf8ee6807f152401f8f3505e63cea01fcf3d24ee3cda01ac017000a01040fb80990cda010c00e854903a200d48e9855724ee00fc026805300c6228c42f876f213a3dbc29382a480c70ca4179828721ca1dbc85f8f2b01a6000a029c04d1e9a3d2c19e82651e4901367678ecd02fe3b1a01fc03f1db23b740bf8eda807f3c4c78d82f31e3100d60218f1500823b24047801d006a026401f80410cda01343658f470be603a47938f591d2209b4293885f13f224943b880c10f4a0972026c01701320602002c08f0142127c25480051eb600747a381d10a92005c00e81eb009a06d404780a11eb2179417982090f621f745f58edf1b52182c1468052809b3f3c7e98fd505e63b8a002c01d011e0284254849f002e07440fb807b2602018c02680051e6d0136047804d0141018e0318fe30bde4032031c5e50bc63fa2002c5491e4e02f47f190011e1a4034031835f0a4a082408487bd000a41cc10040bd8c2609ec0298f0b017a0da203dc08f0142127c2af84a9002e15240e8807b018640047ea8f0d018e01347e140c784da018c1af80e3256e095430c82c7233a402a061c49f0abe007400b808f03a2013406180c71f9e3f4c7d9803d04e2184c0ce86eb1fad031e2f3855f0a920a1c375801901b6031c02982090c261ef47df8fc5215a4b1a06dc91b06222b02063c2751e1501ee24f84a9002e15240e88fa71f523e5c78380e51f16013606180da806b023c07080b70a3207340fc812903b2028200ec08f003a02dc0e69288803b011400e860701de044a00ec08f058a3c5400e808f058a005c79b401d818e023c1628f5b006a031c04782c5008a005c2a481d10bce0a1c03d8d3b086607dc252820902161ec400e87dd009a03c203dc287011e0b140f5855b02161294944866d00da3be40f38f26806b031c04782c5008a0744800810f1dda07ac2ad8f0b02161294944807b0f3201b474e9007006a3f02087c08f058a031c8008045002e054c69d84a5009e3ff4346900281e33f0c76f8f8b21ca42bc104405380a60822072c36901c7043c10440df8de2157a066cfdb02fe3f62064c13902c605fc7ef40c5975e)) (q (ReplayFast.packedGroup 6 0x8b40e48026802f0b8c03b80d50d95004e36582d7260a062c0b0868b1da5002e001800b000238dc3458e3e800700cc004801b003e007400782c7000a004c829905521223d6c1ce860b0c56005c796800313be019c3bd878f0042072a00ec01d0d26001a00ec01b003a007e0008031013d0076007801b013a001402e8080801f0014004801d004a1bc4001801100b600040858091219212842538023003e006c006802b124e00a40e481c7049e04a409d8301063a092c1bc83b9080e3604024800f02c2152c766402b80220014004801d004a016c25080070046007c013c68b067500960008005038a008e00491a101ee020200ec00b000a000409e8e37003a01d43458e3f108202a200fc00100661bf408a81c4803b0034000813d0a0204fa00bc0170101006e000800901ce02dc07b8005001a004400d801f027a007408b8260803f0024000810b0636002400d800501ee02048d080010389006e002800901ee006c017921280370024002801f003a03dc04080910002199c04b820f037636a40a6801101ce02dc07a829902160b8400d83b926f217b42ac84a10389007e0008005015619343b686f10389002e03f8005003e000409f8009001621842ff8112803f007c008805b0dfa06b200fc07f000a0076000813d027e066c00480f7016e047c656822a800b001400e86911ee1001600f8023000a076c00e86911dfd0016002801d0d2238f200fc0050002008c09f813d033601c4348801d8002001409f813d1ec638dc01181db03c23bec0cd8eca800b00240008005000e12840e94005800200cc00481d3003a129c0428004803b1a2c3488f80801b00ac17d8019078d001e011801d00120004085801f0322156c00384ab004a07742a6800d03ae3b2c0598f170c4a2b92012c0011ec5001e0008f63003a007c03281910046001c004800103ba153400681d71c6e3b2c0e184a725c61eac7a48f1720e617cc01e82010a4a1bec7b5401f803e00940008efa804b00047b1801d00021bcc001854b004a014457286fd08790096000810b0de6156200fc0011df63ce40008f630002008c00381e31c6e3b2c00480970022000407e80e701e9001e000800700fe07ba003c01100b6007c0008efb00fe000409e813f0336001a00fc01f0047004402d401f8002076c7b1401d80023d5a00bc30f00ba006400b401b8532415c17183b904ed005e186895280230064000808f001203e4008813d015e006c054886100ea009c379801701da06a408c40178002023c00d800b00220ebc8978009027a02a403a83a9024e03e400b8cad02860d543488054802f0024000801b011e02bc09e80a900ea042c00880870df20472008c1110011003600880cb001a07448ad8041002e007c2a480390aca007200fcef7003e12a424f8f3d1e6e01943088022803f042c211855b00de151a00bcef722b6004400f80cb001a07442b38017008212a4252849f1e7a3cd479b852500ca18447a181cb0f1e1f74871927d2602228a008c0cb0002042c008855b24ee0092008c0cb0022000400e800c802304b4000915b1e72054c008402580023ce43498f3c8047072c3d7909d03e5007677b80390a9e49dc1a2801c802f005c79c401f81ee003200ec4290005004600c817b13f60c3450c400d83a2002405280ca800b00040738011003a00cc002824d26ca0452002c01123b61bc400d8233000a3dc437e8f3f03ba07940f18eff1c7a3b440a384a1012e01640068558803b00cc00c8011003608cc00e801f0b4e059a00fc5a707be1c24402873111020e5c574401d8002039c2d380228037001437e8110802300cc08a8011003e03ac31180050c7e017c000813f027a1bf406c82dd06da044469981548023007c3118a01000a00cc00080970de21bdc37e801b0cea0454321829d02164d9400080050942023c034809101d60064019855900222c7c13485b3208e097c13f830d031202340308ee90caa03ea008d365058e0014250808f012208cc0f6863f00be00640198011260a050449385510006007421a80b514e100767a18f231e7e3bdc2f480248037188c15f801d163e006c33b401f800a038400f8037094e00b201bc0050002280400f8037095a110c00c80330de21bdc37e811d022200ec0b7800101a2045201dc233023a0384075912f11ce0614134814906f600ea01bc0e1000a1264016c6f70a79007e000810a803b0afc958918880370a74818401186a600449a083190105005e00c80c5061a2b7427e89228027188c848401186a20d4c1f99340800f3b2c0ef8f38800b001c002805d1131003e5a5830d1559003628c926880130014003800900ba01f2004c001016d00160038001027e0014070809525fd001e000804300020a5c05d80058156000600480e100360374000800708aa03fc9ae80050a3245ec0fc837e800f000406b80071132185406e800d1b8a00740b19058801b001c06e80d700020114026844e800f037409280dd001a0224003400d8002023c099800901ba01b437b80a3008e150a003c0090002001c37e808f00b604cc17180330de21bdc2a1804f0676154451e40078a3207340c740018036035c06e8137001a001c0078001003d003e004801b01ae037401680ff1642173434c803e800f003406e80070b8617e42ff802d00ad001e006800901ae03742cb844f0022) (q (ReplayFast.packedGroup 1 0x400181c50012002c04b80910006003c00d80050ca2005400680110002129c250800700b61bc400b812f00ba13ac01a801901021bf433380b70026) (ReplayFast.packedGroup 0 0xa6000c000821e8007000400c89528003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32171 : (runProg 6 (evenMask 217) (s32171,get4 s32171 0) p32171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h39 h47 h56 h62 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u47 (R u45 Z2297 45) 47)
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s32171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R Z7776 u108 108),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5089,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z5980,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z6656,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z160,Z4336,Z160,Z160⟩,⟨(R u24 Z1001 24),(R (R Z5287 u39 39) u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1828,Z6136,Z1828,Z1828⟩,⟨(R u56 Z2841 56),(R Z6863 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z329,Z4753,Z329,Z329⟩,⟨(R u24 Z1213 24),Z5434,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2048,(R (R Z6296 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7303 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z504,Z4923,Z504,Z504⟩,⟨Z1412,Z5611,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6498,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3531,(R (R Z7479 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4019 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z5149 u39 39) u103 103),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6016,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2600,(R (R Z6733 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨(R Z190 u84 84),Z4447,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1083 93),(R Z5327 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z6178,Z1854,Z1854⟩,⟨(R u113 Z2939 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4790 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1304,Z5475,Z1304,Z1304⟩,⟨Z2133,(R (R Z6332 u16 16) u80 80),Z2133,Z2133⟩,⟨Z3319,(R (R Z7409 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z536,Z4957,Z536,Z536⟩,⟨Z1442,Z5688,Z1442,Z1442⟩,⟨(R u47 (R u45 Z2386 45) 47),Z6538,(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,⟨Z3635,Z7522,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4134,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5199 u84 84),Z908,Z908⟩,⟨Z1752,Z6058,Z1752,Z1752⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6791 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z262,(R (R Z4590 u39 39) u103 103),Z262,Z262⟩,⟨(R Z1145 u88 88),(R Z5352 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z6216,Z1936,Z1936⟩,⟨Z3012,(R Z7181 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z406,(R (R Z4818 u39 39) u103 103),Z406,Z406⟩,⟨Z1345,(R (R Z5524 u39 39) u103 103),Z1345,Z1345⟩,⟨(R Z2185 u108 108),(R Z6376 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3373,(R (R Z7440 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z557,Z4991,Z557,Z557⟩,⟨(R u93 Z1488 93),Z5738,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R Z6574 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3730,(R Z7598 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4272 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),Z5246,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1800,Z6094,Z1800,Z1800⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6832 u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z289,(R (R Z4647 u39 39) u103 103),Z289,Z289⟩,⟨(R Z1196 u88 88),(R Z5385 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,Z6258,Z1966,Z1966⟩,⟨Z3038,Z7238,Z3038,Z3038⟩⟩,⟨⟨Z478,Z4867,Z478,Z478⟩,⟨Z1369,Z5566,Z1369,Z1369⟩,⟨(R Z2241 u111 111),Z6418,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3455,(R (R Z7459 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z580,Z5041,Z580,Z580⟩,⟨(R u29 Z1505 29),(R (R Z5827 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),Z6610,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3829,(R Z7734 u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3942 u39 39) u103 103),Z7782,(R u1 Z9 1)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5101,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1581 93),Z5992,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,Z6666,Z2574,Z2574⟩⟩,⟨⟨Z165,Z4347,Z165,Z165⟩,⟨Z1005,Z5298,Z1005,Z1005⟩,⟨Z1832,(R Z6144 u108 108),Z1832,Z1832⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6870,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z340,(R Z4768 u84 84),Z340,Z340⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5438,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2071,(R (R Z6308 u16 16) u80 80),Z2071,Z2071⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7346 u108 108),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,(R Z4937 u84 84),Z508,Z508⟩,⟨Z1416,(R (R Z5631 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z6506 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3582,Z7490,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,Z4028,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5165 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6024,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6768,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,(R (R Z4523 u39 39) u103 103),Z194,Z194⟩,⟨Z1105,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1105,Z1105⟩,⟨Z1863,Z6190,Z1863,Z1863⟩,⟨(R u62 Z2953 62),(R (R Z7072 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z366,(R Z4798 u84 84),Z366,Z366⟩,⟨Z1321,(R (R Z5482 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2152,(R (R Z6340 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3325,(R (R Z7415 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z542,Z4965,Z542,Z542⟩,⟨(R u124 Z1449 124),(R (R Z5709 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2435,Z6546,Z2435,Z2435⟩,⟨Z3642,Z7533,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4160 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u84 84),Z5213,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1758,Z6068,Z1758,Z1758⟩,⟨(R u113 Z2714 113),Z6800,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z4596,Z270,Z270⟩,⟨(R u24 Z1154 24),(R Z5357 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z1945 u37 37) u46 46),Z6226,(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,⟨(R Z3023 u60 60),(R (R Z7193 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z5534 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2189,Z6386,Z2189,Z2189⟩,⟨Z3385,(R (R Z7445 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z561,Z5002,Z561,Z561⟩,⟨(R u93 Z1492 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),Z6582,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3762,(R Z7613 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4278 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z5258,Z988,Z988⟩,⟨Z1815,Z6108,Z1815,Z1815⟩,⟨(R (R Z2786 u120 120) u126 126),Z6840,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z293,Z4656,Z293,Z293⟩,⟨Z1200,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1200,Z1200⟩,⟨Z1971,(R Z6266 u108 108),Z1971,Z1971⟩,⟨Z3051,Z7243,Z3051,Z3051⟩⟩,⟨⟨Z489,(R (R Z4877 u39 39) u103 103),Z489,Z489⟩,⟨Z1388,Z5580,Z1388,Z1388⟩,⟨Z2249,Z6426,Z2249,Z2249⟩,⟨Z3488,(R (R Z7464 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5065 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5956,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2527 49),Z6618,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3850,Z7738,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u84 84),(R Z7797 u108 108),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),Z5122,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z6000,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),Z6690,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z174,Z4367,Z174,Z174⟩,⟨Z1009,(R Z5316 u84 84),Z1009,Z1009⟩,⟨Z1836,Z6154,Z1836,Z1836⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6937 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4776 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5455,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6316 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u128 Z3246 128),(R (R Z7400 u16 16) u80 80),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z512,(R Z4943 u84 84),Z512,Z512⟩,⟨Z1424,(R (R Z5655 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3613,Z7496,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5172,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z6038,Z1733,Z1733⟩,⟨(R u113 Z2615 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4532,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R Z5340 u84 84),Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z6198,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2975 124),(R (R Z7076 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z383,Z4803,Z383,Z383⟩,⟨Z1328,Z5493,Z1328,Z1328⟩,⟨(R (R Z2159 u41 41) u46 46),Z6352,(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,⟨Z3339,(R (R Z7419 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z546,(R (R Z4971 u39 39) u103 103),Z546,Z546⟩,⟨(R u124 Z1458 124),Z5720,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2490 49),Z6554,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3649,Z7578,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4223 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z5223,Z934,Z934⟩,⟨Z1762,Z6078,Z1762,Z1762⟩,⟨Z2734,Z6807,Z2734,Z2734⟩⟩,⟨⟨Z281,Z4619,Z281,Z281⟩,⟨Z1186,(R Z5368 u84 84),Z1186,Z1186⟩,⟨Z1954,Z6238,Z1954,Z1954⟩,⟨(R u124 Z3029 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z455,Z4843,Z455,Z455⟩,⟨Z1356,(R (R Z5543 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2209,Z6394,Z2209,Z2209⟩,⟨Z3422,(R (R Z7449 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u93 Z1496 93),Z5774,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),Z6590,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3767,Z7692,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4288 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z5262,Z993,Z993⟩,⟨Z1820,Z6116,Z1820,Z1820⟩,⟨Z2828,Z6844,Z2828,Z2828⟩⟩,⟨⟨Z297,(R Z4735 u84 84),Z297,Z297⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5420,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1975,Z6276,Z1975,Z1975⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7265 u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z496,(R Z4905 u84 84),Z496,Z496⟩,⟨Z1400,(R (R Z5600 u39 39) u103 103),Z1400,Z1400⟩,⟨(R Z2263 u60 60),Z6434,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3495,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z605,(R Z5075 u84 84),Z605,Z605⟩,⟨(R u93 Z1529 93),Z5964,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R Z6632 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3857,(R Z7749 u108 108),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R Z7818 u108 108),(R u65 Z24 65)⟩,⟨Z724,Z5142,Z724,Z724⟩,⟨(R u93 Z1595 93),Z6008,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),Z6702,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z4386,Z182,Z182⟩,⟨(R u93 Z1070 93),(R Z5320 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z6170,Z1847,Z1847⟩,⟨(R u113 Z2921 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,(R Z4785 u84 84),Z353,Z353⟩,⟨(R u93 Z1286 93),Z5464,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z522,(R Z4947 u84 84),Z522,Z522⟩,⟨(R Z1436 u60 60),(R (R Z5680 u39 39) u103 103),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2364 109),Z6526,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3619,(R Z7515 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,(R Z5193 u84 84),Z904,Z904⟩,⟨Z1737,Z6046,Z1737,Z1737⟩,⟨(R u56 Z2647 56),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z247,(R (R Z4559 u39 39) u103 103),Z247,Z247⟩,⟨Z1140,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R Z6206 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2988 124),Z7082,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4813,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1336,Z5509,Z1336,Z1336⟩,⟨Z2180,Z6364,Z2180,Z2180⟩,⟨Z3355,(R (R Z7436 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨(R u93 Z1484 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2496 49),Z6562,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3710,Z7582,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4256 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z5229,Z960,Z960⟩,⟨(R Z1787 u39 39),Z6086,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 Z2750 56),Z6812,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z285,(R (R Z4627 u39 39) u103 103),Z285,Z285⟩,⟨Z1192,(R Z5376 u84 84),Z1192,Z1192⟩,⟨Z1961,Z6250,Z1961,Z1961⟩,⟨(R u124 Z3033 124),Z7205,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z471,Z4858,Z471,Z471⟩,⟨Z1360,(R (R Z5559 u39 39) u103 103),Z1360,Z1360⟩,⟨(R (R Z2236 u108 108) u111 111),Z6410,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3434,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z573,(R (R Z5029 u39 39) u103 103),Z573,Z573⟩,⟨Z1500,Z5806,Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R Z6602 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3794,(R Z7705 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z997,(R (R Z5277 u39 39) u103 103),Z997,Z997⟩,⟨Z1824,Z6128,Z1824,Z1824⟩,⟨(R (R Z2836 u103 103) u120 120),Z6851,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z308,(R (R Z4743 u39 39) u103 103),Z308,Z308⟩,⟨(R u24 Z1209 24),Z5430,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u56 Z2044 56),Z6284,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7298 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z500,Z4916,Z500,Z500⟩,⟨Z1408,Z5607,Z1408,Z1408⟩,⟨(R Z2268 u60 60),Z6442,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3501,(R (R Z7474 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z615 u108 108),(R Z5081 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1552 u126 126),(R (R Z5972 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2551 113),(R Z6642 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3873,Z7755,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R Z7777 u108 108),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5093,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5986,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),Z6658,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z162,(R (R Z4338 u39 39) u103 103),Z162,Z162⟩,⟨(R u24 Z1002 24),(R (R Z5291 u39 39) u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1829,Z6138,Z1829,Z1829⟩,⟨(R u56 Z2843 56),(R Z6864 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z331,Z4757,Z331,Z331⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5435 u39 39) u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 Z2050 56),(R (R Z6298 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z505,Z4926,Z505,Z505⟩,⟨Z1413,(R (R Z5617 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6500,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3566,(R (R Z7481 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z5150,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6018,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6748,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4452,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1088 93),(R Z5329 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,Z6180,Z1856,Z1856⟩,⟨Z2942,(R (R Z7068 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z360,(R (R (R Z4791 u39 39) u84 84) u103 103),Z360,Z360⟩,⟨Z1307,Z5476,Z1307,Z1307⟩,⟨Z2136,(R (R Z6334 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3320,(R (R Z7412 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z538,(R (R Z4958 u39 39) u103 103),Z538,Z538⟩,⟨(R u124 Z1443 124),Z5693,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u47 (R u45 Z2394 45) 47),Z6540,(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,⟨Z3637,(R Z7524 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R (R Z5200 u39 39) u84 84) u103 103),Z926,Z926⟩,⟨Z1753,Z6062,Z1753,Z1753⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨Z263,(R (R Z4591 u39 39) u103 103),Z263,Z263⟩,⟨Z1146,(R Z5353 u84 84),Z1146,Z1146⟩,⟨Z1937,Z6218,Z1937,Z1937⟩,⟨Z3018,(R (R Z7188 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4819,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨(R Z2186 u108 108),Z6378,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,(R (R Z7441 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z558,Z4992,Z558,Z558⟩,⟨(R u93 Z1489 93),Z5742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z6576 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3732,Z7599,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4274 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),(R (R Z5250 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),Z6096,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6833,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z290,(R (R Z4648 u39 39) u103 103),Z290,Z290⟩,⟨(R Z1197 u88 88),(R Z5389 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z6260,Z1967,Z1967⟩,⟨Z3042,Z7239,Z3042,Z3042⟩⟩,⟨⟨Z483,(R (R Z4868 u39 39) u103 103),Z483,Z483⟩,⟨Z1370,Z5567,Z1370,Z1370⟩,⟨Z2243,Z6420,Z2243,Z2243⟩,⟨Z3456,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z581,Z5050,Z581,Z581⟩,⟨(R u29 Z1506 29),(R (R Z5831 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),Z6612,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3830,Z7735,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3975,Z7783,(R u1 Z11 1)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R Z5107 u39 39) u103 103),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1582 93),Z5994,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z6668,Z2575,Z2575⟩⟩,⟨⟨Z166,Z4348,Z166,Z166⟩,⟨(R u24 Z1006 24),Z5306,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,Z6146,Z1833,Z1833⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z6886 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z343,Z4770,Z343,Z343⟩,⟨(R u24 Z1218 24),Z5442,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2074,(R (R Z6310 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7363 u108 108),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z509,(R Z4939 u84 84),Z509,Z509⟩,⟨Z1418,Z5632,Z1418,Z1418⟩,⟨(R u109 Z2326 109),(R Z6508 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3585,Z7492,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4032,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5166 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6772 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4524 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1107 24),(R Z5333 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1865 u108 108),Z6192,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2963 62),(R (R Z7073 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u24 Z369 24),Z4799,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1322,(R (R Z5483 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2156,(R (R Z6342 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3328,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z543,Z4966,Z543,Z543⟩,⟨Z1451,Z5710,Z1451,Z1451⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6548,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3644,(R Z7546 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u84 84),(R (R Z5214 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1759,Z6070,Z1759,Z1759⟩,⟨(R u113 Z2719 113),Z6801,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z275,Z4599,Z275,Z275⟩,⟨(R u24 Z1155 24),(R Z5358 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z1946 u37 37) u46 46),Z6228,(R (R Z1946 u37 37) u46 46),(R (R Z1946 u37 37) u46 46)⟩,⟨(R Z3024 u60 60),(R (R Z7194 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4830 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5536,Z1353,Z1353⟩,⟨Z2197,Z6388,Z2197,Z2197⟩,⟨Z3408,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3408,Z3408⟩⟩,⟨⟨Z562,(R (R Z5004 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5763 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z6584,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3763,(R Z7614 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4280 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z990 24),Z5259,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1817 u103 103),(R (R Z6110 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,(R Z6841 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z294,Z4671,Z294,Z294⟩,⟨(R u24 Z1202 24),(R Z5403 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1972,(R Z6268 u108 108),Z1972,Z1972⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7252,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z491,(R (R Z4878 u39 39) u103 103),Z491,Z491⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨Z3489,(R (R Z7465 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z593,Z5068,Z593,Z593⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5958,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2528 49),Z6620,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3854,(R Z7741 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,Z7803,(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z5133,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),(R Z6002 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6692,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z176,Z4381,Z176,Z176⟩,⟨Z1042,(R Z5317 u84 84),Z1042,Z1042⟩,⟨Z1837,Z6156,Z1837,Z1837⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6938 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z350 u103 103),Z4777,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1254,(R (R Z5456 u39 39) u103 103),Z1254,Z1254⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6318 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3263 u111 111),(R (R Z7401 u16 16) u80 80),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z513,(R (R (R Z4944 u39 39) u84 84) u103 103),Z513,Z513⟩,⟨Z1425,Z5657,Z1425,Z1425⟩,⟨(R u109 Z2359 109),Z6518,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3614,Z7497,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5173,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z6040,Z1734,Z1734⟩,⟨(R u113 Z2616 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4551,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,(R Z5341 u84 84),Z1120,Z1120⟩,⟨(R Z1869 u108 108),Z6200,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2976 124),(R (R Z7077 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z386,Z4804,Z386,Z386⟩,⟨Z1330,Z5494,Z1330,Z1330⟩,⟨Z2170,Z6358,Z2170,Z2170⟩,⟨Z3351,(R (R Z7421 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z547,Z4972,Z547,Z547⟩,⟨(R Z1460 u84 84),Z5724,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2492 49),Z6556,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3651,Z7579,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4231,Z88,Z88⟩,⟨Z936,Z5224,Z936,Z936⟩,⟨Z1763,Z6080,Z1763,Z1763⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6808,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z282,Z4620,Z282,Z282⟩,⟨Z1187,(R Z5373 u84 84),Z1187,Z1187⟩,⟨Z1956,Z6240,Z1956,Z1956⟩,⟨(R u124 Z3030 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z459,(R (R Z4851 u39 39) u103 103),Z459,Z459⟩,⟨Z1357,(R (R Z5551 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,⟨Z3427,(R (R Z7450 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z567,Z5011,Z567,Z567⟩,⟨(R u93 Z1497 93),Z5782,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3774,(R Z7698 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4291 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z994 24),Z5263,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨Z2831,Z6848,Z2831,Z2831⟩⟩,⟨⟨Z298,Z4736,Z298,Z298⟩,⟨(R u24 Z1206 24),Z5421,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1976,Z6278,Z1976,Z1976⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7273 u108 108),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z497,Z4907,Z497,Z497⟩,⟨Z1403,Z5601,Z1403,Z1403⟩,⟨(R Z2265 u60 60),Z6436,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3496,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z612 u80 80),(R Z5077 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z5966,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z6636 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3861,(R Z7750 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,Z7833,(R u65 Z25 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z5143,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z6704,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z185,(R (R Z4390 u39 39) u103 103),Z185,Z185⟩,⟨(R u93 Z1076 93),(R Z5321 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z6172,Z1848,Z1848⟩,⟨(R u113 Z2927 113),(R Z6952 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,(R Z4787 u84 84),Z354,Z354⟩,⟨(R u93 Z1287 93),Z5467,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R Z7405 u16 16) u80 80),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z524,(R Z4951 u84 84),Z524,Z524⟩,⟨(R Z1437 u60 60),(R (R Z5681 u39 39) u103 103),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2381 u126 126),Z6528,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3620,Z7516,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z905,(R Z5194 u84 84),Z905,Z905⟩,⟨Z1749,Z6048,Z1749,Z1749⟩,⟨(R Z2652 u60 60),(R (R Z6787 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z255,(R (R Z4560 u39 39) u103 103),Z255,Z255⟩,⟨(R Z1142 u88 88),(R Z5345 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),(R Z6208 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2992,(R Z7153 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4815,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1341,(R (R Z5513 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨Z3357,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z554,Z4981,Z554,Z554⟩,⟨(R u93 Z1485 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z6564,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3725,Z7583,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4258 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,Z5230,Z962,Z962⟩,⟨(R Z1788 u39 39),Z6088,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2754 62),Z6813,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z286,(R (R Z4628 u39 39) u103 103),Z286,Z286⟩,⟨Z1193,(R Z5381 u84 84),Z1193,Z1193⟩,⟨Z1962,Z6252,Z1962,Z1962⟩,⟨(R u124 Z3034 124),(R Z7208 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z472,Z4859,Z472,Z472⟩,⟨Z1362,(R (R Z5560 u39 39) u103 103),Z1362,Z1362⟩,⟨(R (R Z2237 u108 108) u111 111),Z6412,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3451,(R (R Z7455 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z574,(R (R Z5031 u39 39) u103 103),Z574,Z574⟩,⟨(R u29 Z1501 29),(R (R Z5818 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),(R Z6604 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3797,Z7706,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4316,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,Z5280,Z998,Z998⟩,⟨Z1825,Z6130,Z1825,Z1825⟩,⟨(R (R Z2837 u103 103) u120 120),Z6852,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z321,Z4744,Z321,Z321⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5431,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2045,Z6286,Z2045,Z2045⟩,⟨(R u124 Z3093 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z501,Z4920,Z501,Z501⟩,⟨Z1409,Z5608,Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z6444,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3505,(R (R Z7475 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5082 u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),Z5974,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R Z6644 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3874,Z7759,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7778 u108 108),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5094 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5988,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),Z6660,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z163,(R (R Z4340 u39 39) u103 103),Z163,Z163⟩,⟨Z1003,Z5293,Z1003,Z1003⟩,⟨Z1830,Z6140,Z1830,Z1830⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6865 u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z332,(R (R Z4760 u39 39) u103 103),Z332,Z332⟩,⟨(R u24 Z1215 24),Z5436,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2067,(R (R Z6300 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7309,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z506,(R (R Z4929 u39 39) u103 103),Z506,Z506⟩,⟨Z1414,Z5620,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6502,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3572,(R (R Z7484 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z5157 u39 39) u103 103),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4483 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1091,(R Z5330 u84 84),Z1091,Z1091⟩,⟨Z1857,Z6182,Z1857,Z1857⟩,⟨Z2946,(R (R Z7069 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u24 Z363 24),(R Z4792 u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1316,Z5480,Z1316,Z1316⟩,⟨Z2150,(R (R Z6336 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3323,(R (R Z7413 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z539,Z4960,Z539,Z539⟩,⟨Z1445,Z5697,Z1445,Z1445⟩,⟨(R u47 (R u45 Z2395 45) 47),(R Z6542 u108 108),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,⟨Z3639,Z7525,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R Z5203 u84 84),Z927,Z927⟩,⟨Z1755,Z6064,Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z6795,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,(R (R Z4592 u39 39) u103 103),Z267,Z267⟩,⟨(R Z1147 u88 88),(R Z5354 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z6220,Z1940,Z1940⟩,⟨(R Z3020 u60 60),(R (R Z7191 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z4821,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1348,Z5527,Z1348,Z1348⟩,⟨Z2187,Z6382,Z2187,Z2187⟩,⟨Z3382,(R (R Z7442 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z559,(R (R Z4994 u39 39) u103 103),Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3756,Z7602,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4276 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),Z5253,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),Z6102,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2783 u120 120),Z6835,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z291,Z4651,Z291,Z291⟩,⟨(R Z1198 u88 88),(R (R (R Z5391 u39 39) u84 84) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z6262,Z1968,Z1968⟩,⟨Z3044,(R Z7241 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z486,Z4869,Z486,Z486⟩,⟨Z1380,Z5571,Z1380,Z1380⟩,⟨Z2244,(R Z6422 u108 108),Z2244,Z2244⟩,⟨Z3458,(R (R Z7462 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z585,(R Z5057 u84 84),Z585,Z585⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5846,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2525 49),Z6614,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3842,Z7736,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3976,Z7784,(R u1 Z18 1)⟩,⟨Z715,Z5116,Z715,Z715⟩,⟨(R u93 Z1583 93),Z5996,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z167,Z4350,Z167,Z167⟩,⟨(R u24 Z1007 24),(R Z5313 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨(R u56 Z2852 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z347,Z4773,Z347,Z347⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5449,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6312 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩,⟨⟨Z510,(R Z4941 u84 84),Z510,Z510⟩,⟨Z1419,Z5638,Z1419,Z1419⟩,⟨(R (R u109 Z2328 109) u111 111),Z6510,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3589,(R Z7494 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4063,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5167 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z6034,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4527,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1108 24),(R Z5334 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1866 u108 108),Z6194,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2965 62),(R (R Z7074 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u24 Z372 24),Z4800,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1323,(R (R Z5487 u39 39) u103 103),Z1323,Z1323⟩,⟨(R (R Z2157 u41 41) u46 46),(R (R Z6344 u16 16) u80 80),(R (R Z2157 u41 41) u46 46),(R (R Z2157 u41 41) u46 46)⟩,⟨Z3335,(R (R Z7417 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z544,Z4967,Z544,Z544⟩,⟨(R u124 Z1452 124),Z5716,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u128 Z2475 128),Z6550,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3645,(R Z7547 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z932 u84 84),Z5217,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1760,(R Z6074 u108 108),Z1760,Z1760⟩,⟨(R u113 Z2720 113),Z6802,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z276,Z4602,Z276,Z276⟩,⟨(R u24 Z1158 24),(R Z5364 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z1948 u37 37) u46 46),(R (R Z6234 u16 16) u80 80),(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,⟨(R u124 Z3026 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4838,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5537,Z1354,Z1354⟩,⟨Z2198,Z6390,Z2198,Z2198⟩,⟨Z3413,(R (R Z7447 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z563,Z5005,Z563,Z563⟩,⟨(R u93 Z1494 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z6586,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3764,Z7618,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R (R Z5260 u39 39) u103 103),Z991,Z991⟩,⟨Z1818,(R (R Z6112 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u56 Z2789 56),Z6842,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z295,Z4672,Z295,Z295⟩,⟨(R u24 Z1203 24),(R Z5411 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1973,Z6270,Z1973,Z1973⟩,⟨(R u124 Z3080 124),(R Z7258 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z492,(R (R Z4882 u39 39) u103 103),Z492,Z492⟩,⟨Z1395,Z5593,Z1395,Z1395⟩,⟨Z2255,Z6430,Z2255,Z2255⟩,⟨Z3491,(R (R Z7466 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z594,Z5072,Z594,Z594⟩,⟨(R u93 Z1527 93),Z5960,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6624,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3855,Z7742,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,Z7804,(R u65 Z22 65)⟩,⟨(R Z721 u80 80),(R (R Z5140 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6004 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),Z6694,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z178,Z4382,Z178,Z178⟩,⟨(R u29 Z1044 29),(R Z5318 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6162,Z1838,Z1838⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z6939 u16 16) u80 80) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4783,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),Z5459,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6320 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7402 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z518,(R Z4945 u84 84),Z518,Z518⟩,⟨Z1427,Z5658,Z1427,Z1427⟩,⟨(R u109 Z2360 109),Z6520,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3615,Z7498,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4091 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5177,Z883,Z883⟩,⟨Z1735,(R (R Z6042 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4553,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R Z5342 u84 84),Z1128,Z1128⟩,⟨(R Z1870 u108 108),Z6202,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2986 124),(R (R Z7078 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z392,Z4806,Z392,Z392⟩,⟨Z1333,Z5498,Z1333,Z1333⟩,⟨Z2171,Z6360,Z2171,Z2171⟩,⟨Z3352,(R (R Z7434 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z548,Z4974,Z548,Z548⟩,⟨(R u29 Z1473 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),Z6558,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3675,Z7580,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4251,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z957,(R (R Z5227 u39 39) u103 103),Z957,Z957⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6810,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z283,(R (R Z4623 u39 39) u103 103),Z283,Z283⟩,⟨Z1190,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1190,Z1190⟩,⟨Z1957,Z6242,Z1957,Z1957⟩,⟨(R u124 Z3031 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z460,Z4852,Z460,Z460⟩,⟨Z1358,Z5552,Z1358,Z1358⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨Z3430,(R (R Z7451 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z568,Z5014,Z568,Z568⟩,⟨(R u93 Z1498 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z6594,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3786,Z7699,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4292 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z995 24),Z5267,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6849 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z299,Z4740,Z299,Z299⟩,⟨(R u24 Z1207 24),(R (R Z5423 u39 39) u103 103),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2030,Z6280,Z2030,Z2030⟩,⟨(R u124 Z3087 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z498,Z4910,Z498,Z498⟩,⟨Z1406,Z5602,Z1406,Z1406⟩,⟨(R Z2266 u60 60),Z6438,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3498,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5079 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z5968,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R Z6638 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3866,(R Z7752 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z767,Z5147,Z767,Z767⟩,⟨(R (R Z1629 u16 16) u64 64),Z6012,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4392 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1077 93),(R Z5322 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R (R Z6174 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2928 113),(R Z7002 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4788 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1292 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3317,(R (R Z7406 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z525,Z4952,Z525,Z525⟩,⟨(R Z1439 u60 60),(R (R Z5682 u39 39) u103 103),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u47 (R u45 Z2383 45) 47),Z6534,(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,⟨Z3632,Z7517,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R Z5197 u84 84),Z906,Z906⟩,⟨Z1750,Z6050,Z1750,Z1750⟩,⟨(R u124 Z2662 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z256,Z4564,Z256,Z256⟩,⟨(R Z1143 u88 88),(R Z5347 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),Z6210,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2997 u126 126),(R (R Z7173 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4816,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1342,Z5516,Z1342,Z1342⟩,⟨(R Z2183 u108 108),Z6368,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,(R (R Z7438 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z555,(R (R Z4983 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1486 93),Z5732,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),Z6570,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3726,Z7584,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4260 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R (R Z5239 u39 39) u103 103),Z979,Z979⟩,⟨Z1789,Z6090,Z1789,Z1789⟩,⟨Z2770,Z6815,Z2770,Z2770⟩⟩,⟨⟨Z287,(R (R Z4631 u39 39) u103 103),Z287,Z287⟩,⟨Z1194,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1194,Z1194⟩,⟨Z1963,Z6254,Z1963,Z1963⟩,⟨(R u124 Z3035 124),Z7209,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z475,(R (R Z4860 u39 39) u103 103),Z475,Z475⟩,⟨Z1365,(R (R Z5561 u39 39) u103 103),Z1365,Z1365⟩,⟨(R (R Z2238 u108 108) u111 111),Z6414,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3452,(R (R Z7456 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z575,(R (R Z5035 u39 39) u103 103),Z575,Z575⟩,⟨(R u29 Z1503 29),(R (R Z5822 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),Z6606,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3799,Z7718,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z139,Z4327,Z139,Z139⟩,⟨Z999,(R (R Z5285 u39 39) u103 103),Z999,Z999⟩,⟨Z1826,Z6132,Z1826,Z1826⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6856 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4750,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5432,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 Z2046 56),Z6288,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z502,(R Z4921 u84 84),Z502,Z502⟩,⟨Z1410,(R (R Z5609 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z6494,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3506,(R (R Z7476 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5083 u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z5976,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R Z6648 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3875,(R Z7769 u108 108),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R Z7779 u108 108),(R u1 Z8 1)⟩,⟨Z671,Z5095,Z671,Z671⟩,⟨(R u93 Z1580 93),Z5990,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),Z6664,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z164,Z4343,Z164,Z164⟩,⟨Z1004,Z5297,Z1004,Z1004⟩,⟨Z1831,(R Z6142 u108 108),Z1831,Z1831⟩,⟨(R u56 Z2846 56),Z6869,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z334,Z4767,Z334,Z334⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5437,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2069,(R (R Z6306 u16 16) u80 80),Z2069,Z2069⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7311,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z507,Z4932,Z507,Z507⟩,⟨Z1415,(R (R Z5627 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z6504,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3581,(R (R Z7486 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4027,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5160,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6022,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4520,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1095,(R Z5331 u84 84),Z1095,Z1095⟩,⟨Z1860,Z6184,Z1860,Z1860⟩,⟨(R u62 Z2952 62),(R (R Z7071 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4793 u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1317,(R (R Z5481 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2151,(R (R Z6338 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3324,(R (R Z7414 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z541,Z4961,Z541,Z541⟩,⟨(R u124 Z1446 124),Z5701,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u47 (R u45 Z2398 45) 47),(R Z6544 u108 108),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,⟨Z3641,(R Z7532 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4159 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R Z5207 u84 84),Z929,Z929⟩,⟨Z1756,Z6066,Z1756,Z1756⟩,⟨(R u113 Z2713 113),(R Z6799 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z269,Z4595,Z269,Z269⟩,⟨Z1148,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1148,Z1148⟩,⟨Z1943,Z6224,Z1943,Z1943⟩,⟨(R Z3022 u60 60),(R (R Z7192 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5531,Z1349,Z1349⟩,⟨(R Z2188 u108 108),Z6384,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3384,(R (R Z7444 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z560,Z4997,Z560,Z560⟩,⟨(R u93 Z1491 93),(R (R Z5761 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3759,Z7606,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4277 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z5257,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),Z6106,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6839,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z292,Z4652,Z292,Z292⟩,⟨(R Z1199 u88 88),(R (R (R Z5392 u39 39) u84 84) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z6264,Z1969,Z1969⟩,⟨Z3045,Z7242,Z3045,Z3045⟩⟩,⟨⟨Z488,(R (R Z4876 u39 39) u103 103),Z488,Z488⟩,⟨Z1381,Z5576,Z1381,Z1381⟩,⟨Z2246,(R Z6424 u108 108),Z2246,Z2246⟩,⟨Z3460,(R (R Z7463 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z586 u16 16),Z5062,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1508 29),Z5954,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),Z6616,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3843,Z7737,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u84 84),Z7787,(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z5117,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z5998,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z6680,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z172,Z4352,Z172,Z172⟩,⟨(R u24 Z1008 24),(R Z5314 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1835,Z6150,Z1835,Z1835⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6936 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4774,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5454,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2078 u103 103),(R (R Z6314 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 Z3242 128),(R (R Z7398 u16 16) u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z511,(R Z4942 u84 84),Z511,Z511⟩,⟨Z1421,Z5646,Z1421,Z1421⟩,⟨(R u109 Z2356 109),Z6512,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3595,Z7495,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5171 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,Z6036,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),(R Z5335 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1867,Z6196,Z1867,Z1867⟩,⟨(R Z2970 u60 60),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z380,Z4802,Z380,Z380⟩,⟨Z1327,Z5488,Z1327,Z1327⟩,⟨(R (R Z2158 u41 41) u46 46),Z6350,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,⟨Z3337,(R (R Z7418 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z545,Z4969,Z545,Z545⟩,⟨(R u124 Z1455 124),(R (R Z5717 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),Z6552,(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,⟨Z3647,Z7552,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4219,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z5221,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,(R Z6076 u108 108),Z1761,Z1761⟩,⟨Z2731,Z6803,Z2731,Z2731⟩⟩,⟨⟨Z277,Z4604,Z277,Z277⟩,⟨Z1167,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1167,Z1167⟩,⟨(R (R Z1949 u37 37) u46 46),(R (R Z6236 u16 16) u80 80),(R (R Z1949 u37 37) u46 46),(R (R Z1949 u37 37) u46 46)⟩,⟨(R u124 Z3028 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4841 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5541,Z1355,Z1355⟩,⟨Z2199,Z6392,Z2199,Z2199⟩,⟨Z3417,(R (R Z7448 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z564,Z5006,Z564,Z564⟩,⟨(R u93 Z1495 93),Z5768,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z6588,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3765,Z7688,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5261,Z992,Z992⟩,⟨Z1819,Z6114,Z1819,Z1819⟩,⟨(R u56 Z2796 56),Z6843,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z296,Z4691,Z296,Z296⟩,⟨(R u24 Z1204 24),Z5418,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1974,Z6272,Z1974,Z1974⟩,⟨(R u124 Z3082 124),Z7260,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z495,Z4888,Z495,Z495⟩,⟨Z1396,Z5598,Z1396,Z1396⟩,⟨Z2260,Z6432,Z2260,Z2260⟩,⟨Z3493,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z599,(R Z5074 u84 84),Z599,Z599⟩,⟨(R u93 Z1528 93),Z5962,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R Z6630 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3856,(R Z7748 u108 108),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,Z7808,(R u65 Z23 65)⟩,⟨Z722,Z5141,Z722,Z722⟩,⟨(R u93 Z1594 93),Z6006,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),Z6696,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z180,Z4383,Z180,Z180⟩,⟨Z1065,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1065,Z1065⟩,⟨Z1845,Z6164,Z1845,Z1845⟩,⟨(R u49 Z2895 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4784 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),Z5463,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u120 120),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7403 u16 16) u80 80),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z519,(R Z4946 u84 84),Z519,Z519⟩,⟨Z1430,Z5675,Z1430,Z1430⟩,⟨(R u109 Z2362 109),Z6524,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3618,Z7513,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z5186,Z894,Z894⟩,⟨Z1736,(R (R Z6044 u16 16) u80 80),Z1736,Z1736⟩,⟨Z2628,(R (R Z6785 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z244,Z4556,Z244,Z244⟩,⟨Z1139,(R Z5343 u84 84),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6204,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2987 124),(R (R Z7080 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4812,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,Z5502,Z1335,Z1335⟩,⟨Z2179,Z6362,Z2179,Z2179⟩,⟨Z3353,(R (R Z7435 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z550,Z4978,Z550,Z550⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5726 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2494 49),Z6560,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3677,(R Z7581 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4254 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z959,Z5228,Z959,Z959⟩,⟨(R Z1786 u39 39),Z6084,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6811 u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z284,(R (R Z4624 u39 39) u103 103),Z284,Z284⟩,⟨Z1191,(R Z5375 u84 84),Z1191,Z1191⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,⟨(R u124 Z3032 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z466,Z4854,Z466,Z466⟩,⟨Z1359,Z5558,Z1359,Z1359⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨Z3433,(R (R Z7453 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z569,(R (R Z5021 u39 39) u103 103),Z569,Z569⟩,⟨(R u93 Z1499 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),Z6596,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3793,Z7702,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4311 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z996 24),(R (R Z5269 u39 39) u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1823,Z6126,Z1823,Z1823⟩,⟨(R Z2835 u120 120),Z6850,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z300,Z4741,Z300,Z300⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5426,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2042 56),Z6282,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7296 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z499,Z4911,Z499,Z499⟩,⟨Z1407,Z5603,Z1407,Z1407⟩,⟨(R Z2267 u60 60),Z6440,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3500,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z5080 u39 39) u84 84) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R Z6640 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3868,Z7754,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z5148,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6014,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z6729,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z189,(R (R Z4439 u39 39) u103 103),Z189,Z189⟩,⟨(R u93 Z1082 93),(R Z5326 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R (R Z6176 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2934 113),(R Z7017 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,(R Z4789 u84 84),Z357,Z357⟩,⟨(R u93 Z1293 93),Z5474,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3318,(R (R Z7408 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z531,Z4955,Z531,Z531⟩,⟨Z1440,(R (R Z5686 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u47 (R u45 Z2385 45) 47),Z6536,(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4132,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R Z5198 u84 84),Z907,Z907⟩,⟨Z1751,Z6052,Z1751,Z1751⟩,⟨(R u124 Z2668 124),(R (R Z6789 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z261,Z4587,Z261,Z261⟩,⟨(R Z1144 u88 88),(R Z5351 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨Z2999,Z7177,Z2999,Z2999⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4817,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1343,Z5522,Z1343,Z1343⟩,⟨(R Z2184 u108 108),(R Z6374 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3372,(R (R Z7439 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z556,Z4986,Z556,Z556⟩,⟨(R u93 Z1487 93),Z5733,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2502 49),Z6572,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3729,Z7588,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4265 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z5242,Z980,Z980⟩,⟨Z1799,Z6092,Z1799,Z1799⟩,⟨Z2779,Z6829,Z2779,Z2779⟩⟩,⟨⟨Z288,(R (R Z4632 u39 39) u103 103),Z288,Z288⟩,⟨(R Z1195 u88 88),(R Z5383 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1964,Z6256,Z1964,Z1964⟩,⟨Z3037,Z7218,Z3037,Z3037⟩⟩,⟨⟨Z476,Z4861,Z476,Z476⟩,⟨Z1368,(R (R Z5565 u39 39) u103 103),Z1368,Z1368⟩,⟨(R (R Z2240 u108 108) u111 111),Z6416,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3454,(R (R Z7457 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z579,Z5036,Z579,Z579⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5823 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2522,Z6608,Z2522,Z2522⟩,⟨Z3823,Z7733,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨(R u24 Z1000 24),(R (R Z5286 u39 39) u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1827,Z6134,Z1827,Z1827⟩,⟨(R Z2839 u103 103),Z6857,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z328,(R Z4752 u84 84),Z328,Z328⟩,⟨(R u24 Z1212 24),Z5433,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2047 56),(R (R Z6294 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z503,Z4922,Z503,Z503⟩,⟨Z1411,Z5610,Z1411,Z1411⟩,⟨(R u109 Z2316 109),Z6496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3517,(R (R Z7477 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5087 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z5978,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),Z6654,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3876,Z7770,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32171 ok32171)
