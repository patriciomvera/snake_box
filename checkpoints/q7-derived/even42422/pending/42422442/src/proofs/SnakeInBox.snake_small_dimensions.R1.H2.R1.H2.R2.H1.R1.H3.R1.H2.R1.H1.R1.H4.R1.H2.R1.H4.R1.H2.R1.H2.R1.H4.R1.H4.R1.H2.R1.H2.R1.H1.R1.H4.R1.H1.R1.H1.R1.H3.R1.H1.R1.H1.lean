import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649520484396) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 1107975678689460260) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747527) (lf 96768029491236) (lf 7449747527) (lf 7449747527)) (lf 17114783975)) (node (node (lf 79791760605864921497911300) (lf 105564793733166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61027123585063) (lf 108862054072390) (lf 61027123585063) (lf 61027123585063)) (node (lf 48934106505241) (lf 8707655926492527198244) (lf 48934106505241) (lf 48934106505241)) (lf 3490059)) (node (node (lf 44533509398543) (lf 1130481581190922252) (lf 44533509398543) (lf 44533509398543)) (node (lf 1396180759832051734) (lf 8560027915313891016712) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 1990885) (lf 3293511)) (node (node (lf 711652314142883974) (lf 85222083985428) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559217) (lf 90169483231246) (lf 12953559217) (lf 12953559217)) (lf 16040943787) (lf 83572547584016))) (node (node (node (lf 1409392645) (lf 2064508) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 1098969578946330662) (lf 128104984289445) (lf 128104984289445)) (node (lf 15034097864) (lf 135251071254566) (lf 15034097864) (lf 15034097864)) (lf 2056435)) (node (node (lf 110511187435657) (lf 139650862661696) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715618958) (lf 134150821412952) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728715) (lf 1062946276331159600) (lf 1728715) (lf 1728715)) (lf 3473695)) (node (node (lf 114910844559501) (lf 137998105247756) (lf 114910844559501) (lf 114910844559501)) (node (lf 1564851) (lf 7674737322161552801800) (lf 1564851) (lf 1564851)) (lf 15638241477) (lf 3359067)) (node (node (lf 10268893321) (lf 882790749182656534) (lf 10268893321) (lf 10268893321)) (node (lf 118210990497927) (lf 7305703364793423233038) (lf 118210990497927) (lf 118210990497927)) (lf 8523735147) (lf 7895963147455695224848))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1130537658700693552) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327403610133) (lf 134153572876356) (lf 64327403610133) (lf 64327403610133)) (lf 115457101795695841518534718)) (node (node (lf 9887652990688889487364) (lf 1130480481410842632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524526737) (lf 1130537662861443182) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510338135) (lf 1044943972181147718) (lf 6510338135) (lf 6510338135)) (lf 3457327)) (node (node (lf 46732801155093) (lf 747682759824424974) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 9076473701182937939980) (lf 8389107757) (lf 8389107757)) (lf 7986798663) (lf 3260777)) (node (node (lf 855771350710796430) (lf 11141341222) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259986953) (lf 134150351650836) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 9298059825442386935848) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 1107993270875504708) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 16375513176) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 87420906365063) (lf 1130512367248523272) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 675614719486377992) (lf 64324987297813) (lf 64324987297813)) (lf 1843297) (lf 3277117)) (node (node (lf 1237015) (lf 1130537656418992142) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 9076689873965052117004) (lf 4228243487) (lf 4228243487)) (lf 1621353597059760168) (lf 3391869)) (node (node (lf 3154452519) (lf 16846274670) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147913) (lf 10067050518) (lf 128106595147913) (lf 128106595147913)) (lf 139104664576213) (lf 138548666662936)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 882796796832153638) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449665551) (lf 129753378816036) (lf 7449665551) (lf 7449665551)) (lf 16577896681)) (node (node (lf 84122371432583) (lf 116559910174766) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524510351) (lf 1130531063778312272) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691760790363645214744) (lf 7674638259462424887334) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375377)) (node (node (lf 44533509398537) (lf 10403020812) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482921) (lf 7231916385199915925512) (lf 1482921) (lf 1482921)) (lf 133056612319460) (lf 3457357)) (node (node (lf 963857191877664902) (lf 1130533258775068692) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11953940565910847266820) (lf 108861181181966) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7315742765) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 92369580261406) (lf 4630683653) (lf 4630683653)) (node (lf 11879653513) (lf 882802294390292528) (lf 11879653513) (lf 11879653513)) (node (lf 123159329702032) (lf 114361021104176) (lf 123159329702032) (lf 123159329702032)) (lf 114852675792889672658288700)) (node (node (lf 7379382255801213173892) (lf 138551887888456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 10402922584) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663131) (lf 9076843016143592292400) (lf 1663131) (lf 1663131)) (lf 3195173)) (node (node (lf 7674638247921714299016) (lf 1130533258238197772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466539) (lf 9076689871766028861448) (lf 1466539) (lf 1466539)) (lf 15906676901) (lf 3375457)) (node (node (lf 253979) (lf 85222218203158) (lf 253979) (lf 253979)) (node (lf 1035945575462789254) (lf 1044913185855569934) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140203773452463) (lf 94567664025616))) (node (node (node (lf 2617319431) (lf 7084324435803647606824) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 1130512371275055172) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 127556637229126) (lf 117112149942421) (lf 117112149942421)) (lf 1148555359906676926)) (node (node (lf 774698310208405636) (lf 1130484879457419272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390276241) (lf 138005084897396) (lf 97318390276241) (lf 97318390276241)) (node (lf 778327) (lf 8707908146763358076998) (lf 778327) (lf 778327)) (lf 3244337)) (node (node (lf 10182981059645284720644) (lf 882790748645785614) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16980123837) (lf 9395961868) (lf 16980123837) (lf 16980123837)) (lf 16577798375) (lf 3285391)) (node (node (lf 8191210140077751713934) (lf 13154607172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745221) (lf 8707655917696434176020) (lf 57730333745221) (lf 57730333745221)) (lf 2007157) (lf 9371657641756916432920))) (node (node (node (lf 13356032135) (lf 139649252048936) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 1130517868967493702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609976533143) (lf 130857453863016) (lf 122609976533143) (lf 122609976533143)) (lf 3350935)) (node (node (lf 96217938911367) (lf 1044920334828765192) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170901) (lf 107761266884616) (lf 12148170901) (lf 12148170901)) (lf 12987084341976450695248) (lf 3440961)) (node (node (lf 5838675991) (lf 1130485979774369812) (lf 5838675991) (lf 5838675991)) (node (lf 12953575583) (lf 8781316789903305113614) (lf 12953575583) (lf 12953575583)) (lf 1621353596925313064) (lf 3359103)) (node (node (lf 95668787273862) (lf 16509788278) (lf 95668787273862) (lf 95668787273862)) (node (lf 128107132035209) (lf 135249997512726) (lf 128107132035209) (lf 128107132035209)) (lf 16443547861) (lf 1294366)))) (node (node (node (node (lf 1204359) (lf 1572928) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 936839992360697894) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 96768163708966) (lf 1712209) (lf 1712209)) (lf 16510779624)) (node (node (lf 110511187370119) (lf 116560312827956) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015240155279) (lf 1098992668690514000) (lf 105015240155279) (lf 105015240155279)) (node (lf 12765696389844770111514) (lf 1071947978161979430) (lf 12765696389844770111514) (lf 12765696389844770111514)) (lf 3195157)) (node (node (lf 79724190736521) (lf 792718755963994124) (lf 79724190736521) (lf 79724190736521)) (node (lf 1384601) (lf 8560081958509419560968) (lf 1384601) (lf 1384601)) (lf 7047258149) (lf 3539279)) (node (node (lf 48929945346069) (lf 1130537656821645332) (lf 48929945346069) (lf 48929945346069)) (node (lf 125358554284229) (lf 130851414065166) (lf 125358554284229) (lf 125358554284229)) (lf 139104127590573) (lf 6420178585559972954128))) (node (node (node (lf 11074084997) (lf 95668115193886) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 936845489918836784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430150867) (lf 130853695766576) (lf 14430150867) (lf 14430150867)) (lf 1139548161054703804)) (node (node (lf 7379454317793767399556) (lf 138552827412566) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622097) (lf 1130534363923857512) (lf 35737416622097) (lf 35737416622097)) (node (lf 8389402717) (lf 9076689904751377694788) (lf 8389402717) (lf 8389402717)) (lf 3162407)) (node (node (lf 1204243) (lf 1130537656284774412) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 1062924286098604040) (lf 2056363) (lf 2056363)) (lf 1892455) (lf 3490145)) (node (node (lf 1269907) (lf 1130533258909286422) (lf 1269907) (lf 1269907)) (node (lf 48933166964805) (lf 6493929535256949604372) (lf 48933166964805) (lf 48933166964805)) (lf 139654017663150) (lf 95667175669776))) (node (node (node (lf 2617434119) (lf 7379481348182792060968) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 138001863344196) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364932) (lf 13288603718) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 70927023611969)) (node (node (lf 1171471) (lf 738675560167014408) (lf 1171471) (lf 1171471)) (node (lf 864788446912512144) (lf 639585919782993928) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 778271) (lf 1044949469739286608) (lf 778271) (lf 778271)) (lf 3408183)) (node (node (lf 117108257235077) (lf 85221681332238) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 135249326424076) (lf 1564735) (lf 1564735)) (lf 16040911047) (lf 3277173)) (node (node (lf 10773348927599102173188) (lf 13959913552) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 48933703852041) (lf 891794095985967124) (lf 48933703852041) (lf 48933703852041)) (lf 13724936101522781798484) (lf 7084333434206809341976))) (node (node (node (lf 22541129293831) (lf 95669054717996) (lf 22541129293831) (lf 22541129293831)) (node (lf 8707709976289488437388) (lf 1130531063107223622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568553951382) (lf 135255768875116) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761)) (node (node (lf 783713206245908618) (lf 1130534357481406472) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443154597) (lf 127552476479496) (lf 16443154597) (lf 16443154597)) (lf 15101313232) (lf 3178821)) (node (node (lf 5838725143) (lf 1130494775867523092) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 7231799294908138962958) (lf 17114325151) (lf 17114325151)) (lf 15638012073) (lf 3506559)) (node (node (lf 126455515504774) (lf 882795697320525860) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044949476249731208) (lf 8560081966206000955414) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104664330421) (lf 117659019165736)))) (node (node (node (node (lf 872488965) (lf 138552693194836) (lf 872488965) (lf 872488965)) (node (lf 15637749927) (lf 1130531060959739942) (lf 15637749927) (lf 15637749927)) (node (lf 6510223377) (lf 11140792358) (lf 6510223377) (lf 6510223377)) (lf 1007731)) (node (node (lf 110510650499205) (lf 116561118134336) (lf 110510650499205) (lf 110510650499205)) (node (lf 7010555477762724118670) (lf 138004279394392) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1810587) (lf 8560181059691454447664) (lf 1810587) (lf 1810587)) (lf 3490073)) (node (node (lf 114908697059465) (lf 891797947766325260) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564861) (lf 7305793433487435923464) (lf 1564861) (lf 1564861)) (lf 7852564517) (lf 3539287)) (node (node (lf 1261056275853262856) (lf 747682760361295894) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125358554259588) (lf 6494001589552452780046) (lf 125358554259588) (lf 125358554259588)) (lf 138554371817644) (lf 6346436645261274316816))) (node (node (node (lf 13221601413) (lf 7896107270340352737310) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1130531061630828592) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 114362363281476) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 11476787339) (lf 96767426125872) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 1130538761970434152) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101305045) (lf 8707908145663846449220) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 14161191059) (lf 1130485979371716622) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 81373255860236) (lf 4362575917) (lf 4362575917)) (lf 7047274535) (lf 3195235)) (node (node (lf 10551960982613777399822) (lf 1130537656955863062) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 107762072190996) (lf 57729796874311) (lf 57729796874311)) (lf 7852679219) (lf 7896107262643771342864))) (node (node (node (lf 10134560903) (lf 105564391079976) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 1071964473856475204) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 135253889826896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 3154370575) (lf 1130500272620437512) (lf 3154370575) (lf 3154370575)) (node (lf 942131) (lf 666607520231620616) (lf 942131) (lf 942131)) (lf 15101321375) (lf 3359035)) (node (node (lf 954862087250813074) (lf 1130533258372415502) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523358271) (lf 792710506137124876) (lf 8523358271) (lf 8523358271)) (lf 15503777959) (lf 3449251)) (node (node (lf 1026915284316102788) (lf 15570526312) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595147973) (lf 81372451110932) (lf 128106595147973) (lf 128106595147973)) (lf 13724936101521842143284) (lf 109961363914776))) (node (node (node (lf 40134926016521) (lf 109962706092076) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026184060967) (lf 1098987171132375110) (lf 61026184060967) (lf 61026184060967)) (node (lf 53332287348821) (lf 16509829238) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 9346855575561) (lf 1130538755527983112) (lf 9346855575561) (lf 9346855575561)) (node (lf 3422871575) (lf 9127854088) (lf 3422871575) (lf 3422871575)) (lf 942187) (lf 3342661)) (node (node (lf 118208171548823) (lf 891797948303196180) (lf 118208171548823) (lf 118208171548823)) (node (lf 1441222253865320508) (lf 8707538820807587446798) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 13355992209000642732074) (lf 6198790635077291409424)) (node (node (lf 57727112241189) (lf 1044925283906158628) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315431437) (lf 1071939182068957206) (lf 7315431437) (lf 7315431437)) (lf 8523800663) (lf 98967589650476))))) (node (node (node (node (node (lf 155653) (lf 105564793733166) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 90170356400164) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436399631) (lf 108862657576996) (lf 5436399631) (lf 5436399631)) (lf 17114783959)) (node (node (lf 79791760605869319544422404) (lf 109962840309806) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 114359611883600) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287332377) (lf 891802892078989348) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 26939175837705) (lf 698139315498287116) (lf 26939175837705) (lf 26939175837705)) (node (lf 1396180759026647062) (lf 6494001586253917896712) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 1925351) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 137998642118676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115624304816) (lf 91268994875406) (lf 106115624304816) (lf 106115624304816)) (lf 9224444023324234301610) (lf 92368640737296))) (node (node (node (lf 2483134469) (lf 2080894) (lf 2483134469) (lf 2483134469)) (node (lf 11342749833) (lf 1130537658029604902) (lf 11342749833) (lf 11342749833)) (node (lf 14027391120) (lf 11141120038) (lf 14027391120) (lf 14027391120)) (lf 2056427)) (node (node (lf 110512261177481) (lf 7896161336625625464904) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781505959233624260750) (lf 138005084799064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056403) (lf 1107982273275953200) (lf 2056403) (lf 2056403)) (lf 3490079)) (node (node (lf 114910844559497) (lf 1044920335097200652) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564843) (lf 891787498916200456) (lf 1564843) (lf 1564843)) (lf 15638241445) (lf 3473755)) (node (node (lf 10268876937) (lf 1130511268676403222) (lf 10268876937) (lf 10268876937)) (node (lf 126458200129735) (lf 8560081961807954444302) (lf 126458200129735) (lf 126458200129735)) (lf 8523735143) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1107982275759226928) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045637) (lf 135253084520516) (lf 64327672045637) (lf 64327672045637)) (lf 1148555360443678942)) (node (node (lf 95117487743115) (lf 698136016694919176) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751783081) (lf 1108016360619688046) (lf 106114751783081) (lf 106114751783081)) (node (lf 794719) (lf 1062958370959065158) (lf 794719) (lf 794719)) (lf 3522863)) (node (node (lf 10182981059645284720658) (lf 1130494775464869902) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11658900736126696718380) (lf 90169349013516) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 7986798631) (lf 3309929)) (node (node (lf 999886538786652302) (lf 16845684774) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852101) (lf 135249863294996) (lf 48933703852101) (lf 48933703852101)) (lf 16577880275) (lf 1245208))) (node (node (node (lf 13355835527) (lf 116559507521576) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 1130538759554515012) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426915254295) (lf 16509747288) (lf 65426915254295) (lf 65426915254295)) (lf 3293443)) (node (node (lf 96216999387271) (lf 936833943771676680) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363464594523139899412) (lf 90169080578056) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 70925010280529) (lf 3350935)) (node (node (lf 1677910035) (lf 1107970730014720014) (lf 1677910035) (lf 1677910035)) (node (lf 8523341871) (lf 936825696897597452) (lf 8523341871) (lf 8523341871)) (lf 13282128667113555558440) (lf 3416479)) (node (node (lf 10847144907794660253702) (lf 16846323828) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128107132035269) (lf 129752439291926) (lf 128107132035269) (lf 128107132035269)) (lf 16980549861) (lf 139648178307096)))) (node (node (node (node (lf 1138821) (lf 1474612) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 1130511269750145062) (lf 11342766245) (lf 11342766245)) (node (lf 1504262754990161990) (lf 130852890460196) (lf 1504262754990161990) (lf 1504262754990161990)) (lf 2023669)) (node (node (lf 92918464454791) (lf 117659421818926) (lf 92918464454791) (lf 92918464454791)) (node (lf 105015240155303) (lf 1130533262801600592) (lf 105015240155303) (lf 105015240155303)) (node (lf 12691792317210438467608) (lf 8560081975002093977638) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3457297)) (node (node (lf 10035389090457605750796) (lf 738675560435449868) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1482905) (lf 7305703361494888349704) (lf 1482905) (lf 1482905)) (lf 7315726437) (lf 3490125)) (node (node (lf 963857191810515078) (lf 1071941933398343700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377215173) (lf 114358739402766) (lf 125908377215173) (lf 125908377215173)) (lf 7315693613) (lf 116557896908816))) (node (node (node (lf 4630814725) (lf 94568603549726) (lf 4630814725) (lf 4630814725)) (node (lf 15637815465) (lf 1130511270421233712) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 11811881008) (lf 1728595) (lf 1728595)) (lf 114852675792889672121417788)) (node (node (lf 7379454313395251101828) (lf 139651399532616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189365777) (lf 16845373528) (lf 26941189365777) (lf 26941189365777)) (node (lf 9224371956932425629850) (lf 891820484265033796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227941)) (node (node (lf 936845489248256140) (lf 1071941932861472780) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466523) (lf 936823495189987336) (lf 1466523) (lf 1466523)) (lf 16443547845) (lf 3408225)) (node (node (lf 221203) (lf 137998776336406) (lf 221203) (lf 221203)) (node (lf 126458200121478) (lf 1071934784022446094) (lf 126458200121478) (lf 126458200121478)) (lf 139654017663206) (lf 7084333429808762830864))) (node (node (node (lf 4764803079) (lf 7895981175048344272936) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 936856485035114564) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470319253) (lf 129755660517446) (lf 134704470319253) (lf 134704470319253)) (lf 9408965512754617893054)) (node (node (lf 94567664820362) (lf 698140414741495816) (lf 94567664820362) (lf 94567664820362)) (node (lf 106114751766673) (lf 76974940848136) (lf 106114751766673) (lf 106114751766673)) (node (lf 8523604055) (lf 9076843028238220197958) (lf 8523604055) (lf 8523604055)) (lf 3309873)) (node (node (lf 99516071190675) (lf 1130511268139532302) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058221) (lf 127552744914956) (lf 12685058221) (lf 12685058221)) (lf 15638257863) (lf 3482023)) (node (node (lf 1351717) (lf 16845930564) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 7305793440084505690132) (lf 48933166948361) (lf 48933166948361)) (lf 68727329415253) (lf 7379454317788934766616))) (node (node (node (lf 7305658333200028598407) (lf 9372080988917983051816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707655931444491223180) (lf 108862053744710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804116066455) (lf 135255500439656) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 6420178585566483398790) (lf 1130531058946473992) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058213) (lf 108860778528776) (lf 12685058213) (lf 12685058213)) (lf 123709958095056) (lf 3473729)) (node (node (lf 2080563219) (lf 10403086356) (lf 2080563219) (lf 2080563219)) (node (lf 17114341567) (lf 82472901722126) (lf 17114341567) (lf 17114341567)) (lf 15638257865) (lf 3383707)) (node (node (lf 126455515512999) (lf 16846340214) (lf 126455515512999) (lf 126455515512999)) (node (lf 1044949476249747652) (lf 10067378198) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443547829) (lf 94569274638376)))) (node (node (node (node (lf 1204363) (lf 1638472) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 91269867700262) (lf 97318121824393) (lf 97318121824393)) (node (lf 663625) (lf 107763280150566) (lf 663625) (lf 663625)) (lf 2056315)) (node (node (lf 110512261111943) (lf 138550545711156) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221903) (lf 1130537660848177232) (lf 131403519221903) (lf 131403519221903)) (node (lf 1827037) (lf 8560172052492199690288) (lf 1827037) (lf 1827037)) (lf 3277077)) (node (node (lf 97316511015053) (lf 1130500272888872972) (lf 97316511015053) (lf 97316511015053)) (node (lf 105565197238424) (lf 8707655911099364409352) (lf 105565197238424) (lf 105565197238424)) (lf 7315693637) (lf 3424597)) (node (node (lf 48929945346057) (lf 1107970730417373204) (lf 48929945346057) (lf 48929945346057)) (node (lf 116561655931012) (lf 135249460641806) (lf 116561655931012) (lf 116561655931012)) (lf 138554371817700) (lf 7379409277394614468624))) (node (node (node (lf 13221568645) (lf 98966650126366) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 96767425839152) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 135251742343216) (lf 14295916691) (lf 14295916691)) (lf 1139548161054572732)) (node (node (lf 1006739467) (lf 139652339056726) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605737) (lf 1099005862830047336) (lf 35737416605737) (lf 35737416605737)) (node (lf 761941) (lf 1044942872669519940) (lf 761941) (lf 761941)) (lf 3211559)) (node (node (lf 1543675923) (lf 1107970729880502284) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 74775381344264) (lf 2056347) (lf 2056347)) (lf 7449944167) (lf 3514795)) (node (node (lf 1269899) (lf 1071941933532561430) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 675621313871790100) (lf 57729259987013) (lf 57729259987013)) (lf 139654017630382) (lf 9297942718657935556624))) (node (node (node (lf 4764917767) (lf 7895990182247599030312) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 1044942876092203076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990909030104334484) (lf 13959364688) (lf 990909030104334484) (lf 990909030104334484)) (lf 70926889394241)) (node (node (lf 25840603766799) (lf 747682759421771784) (lf 25840603766799) (lf 25840603766799)) (node (lf 864788446778294416) (lf 8781289765007005958152) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8523603999) (lf 1062977062656868440) (lf 8523603999) (lf 8523603999)) (lf 3424567)) (node (node (lf 117110136316053) (lf 137998239465486) (lf 117110136316053) (lf 117110136316053)) (node (lf 532543) (lf 9396289548) (lf 532543) (lf 532543)) (lf 16040911015) (lf 3309941)) (node (node (lf 95119098552453) (lf 16846028880) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 8560181044298291658772) (lf 57729796874249) (lf 57729796874249)) (lf 13724936101522781798452) (lf 95667712540696))) (node (node (node (lf 40133315338247) (lf 7822230229749414133804) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433647) (lf 1130533262130511942) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 15838740588) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 783713206245908614) (lf 1098963530357309448) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16443154581) (lf 129751499767816) (lf 16443154581) (lf 16443154581)) (lf 15101296848) (lf 3195205)) (node (node (lf 87421443301523) (lf 792718756500865044) (lf 87421443301523) (lf 87421443301523)) (node (lf 1581121) (lf 7305586271203111387150) (lf 1581121) (lf 1581121)) (lf 1049465172316979368) (lf 3539327)) (node (node (lf 1384489) (lf 891802896575283236) (lf 1384489) (lf 1384489)) (node (lf 7315529797) (lf 9076590800270807924758) (lf 7315529797) (lf 7315529797)) (lf 9298262528114529304756) (lf 1376296)))) (node (node (node (node (lf 1409359877) (lf 139652204838996) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 1130533259983028262) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223433) (lf 127554489745446) (lf 6510223433) (lf 6510223433)) (lf 1007723)) (node (node (lf 110511187370117) (lf 117660629778496) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959783715651750) (lf 138004547862616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827027) (lf 9076689893756261417008) (lf 1827027) (lf 1827027)) (lf 3522841)) (node (node (lf 114910844559503) (lf 1130512367516958732) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548459) (lf 882780299661443080) (lf 1548459) (lf 1548459)) (lf 6778560549) (lf 3211609)) (node (node (lf 1261056275853246472) (lf 1130494776001740822) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1630279) (lf 8707610878401625505806) (lf 1630279) (lf 1630279)) (lf 1135037413930598572) (lf 6420223621556246741008))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 1130533260654116912) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158341) (lf 13154058308) (lf 64327135158341) (lf 64327135158341)) (lf 70927023792239)) (node (node (lf 7453250302387237781643) (lf 107762542403652) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 138004279591016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16980386013) (lf 9076843027138708570180) (lf 16980386013) (lf 16980386013)) (lf 3375405)) (node (node (lf 12013723795) (lf 10403037198) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 6493929530858903093260) (lf 8389140541) (lf 8389140541)) (lf 7986864231) (lf 3178857)) (node (node (lf 86441664369572064459407374) (lf 1107970730551590934) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 114359142055956) (lf 44535120453641) (lf 44535120453641)) (lf 111830139851395719213236274) (lf 109960827043856))) (node (node (node (lf 11208302727) (lf 7822320299542938452008) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 1130534361507938372) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653250196) (lf 13959692368) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195139)) (node (node (lf 81604190059559036492267526) (lf 882790748243132424) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 82472499068936) (lf 12148170899) (lf 12148170899)) (lf 17114587351) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 1071941932995690510) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516143) (lf 8560081960708442816524) (lf 516143) (lf 516143)) (lf 9076870068535266164902) (lf 3187075)) (node (node (lf 1026919682362613892) (lf 16846225512) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 110514274869385) (lf 91269531746326) (lf 110514274869385) (lf 110514274869385)) (lf 16980549875) (lf 7896161310237346398232))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060943) (lf 1130537660177088582) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106603593) (lf 6494001601647080685604) (lf 48934106603593) (lf 48934106603593)) (lf 3326217)) (node (node (lf 26939175854093) (lf 85221279006728) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228177943) (lf 6125057697579801018376) (lf 4228177943) (lf 4228177943)) (lf 1594336947366314084) (lf 3162439)) (node (node (lf 118207768879239) (lf 1130512368053829652) (lf 118207768879239) (lf 118207768879239)) (node (lf 11806492703664705601584) (lf 8781325797102559870990) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16040960235) (lf 6420151563962208682000)) (node (node (lf 26940786663433) (lf 1062939682415673380) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089575492) (lf 1098960780235833366) (lf 1495254456089575492) (lf 1495254456089575492)) (lf 13798732086116386390102) (lf 105564659515436))))) (node (node (node (node (node (lf 90119) (lf 1425454) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 792724804284579878) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747471) (lf 114360215797796) (lf 7449747471) (lf 7449747471)) (lf 16577781975)) (node (node (lf 79791760605869320014209030) (lf 9371846805035894243374) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 91277957943850287122169870) (lf 138002668650576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972287513) (lf 1044925280483475492) (lf 48933972287513) (lf 48933972287513)) (lf 3244301)) (node (node (lf 44531361882121) (lf 1130484879725854732) (lf 44531361882121) (lf 44531361882121)) (node (lf 1396180759831953430) (lf 747672310840082440) (lf 1396180759831953430) (lf 1396180759831953430)) (lf 1990887) (lf 3375437)) (node (node (lf 963857191877664914) (lf 1044920335634071572) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1613893) (lf 96766553096206) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 94567664025616))) (node (node (node (lf 4630618117) (lf 6346436652957855711262) (lf 4630618117) (lf 4630618117)) (node (lf 15637749925) (lf 1107976778201088038) (lf 15637749925) (lf 15637749925)) (node (lf 15034097808) (lf 107763951239216) (lf 15034097808) (lf 15034097808)) (lf 2072701)) (node (node (lf 110512261243017) (lf 116561655005256) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 135250333057112) (lf 1450033) (lf 1450033)) (node (lf 1728667) (lf 8707908134668730171440) (lf 1728667) (lf 1728667)) (lf 3522847)) (node (node (lf 792713258540826760) (lf 1130531059214909452) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564827) (lf 8560181037701221892104) (lf 1564827) (lf 1564827)) (lf 16443613413) (lf 3539291)) (node (node (lf 84122707067016) (lf 891797948437413910) (lf 84122707067016) (lf 84122707067016)) (node (lf 117661167575174) (lf 891790797451083790) (lf 117661167575174) (lf 117661167575174)) (lf 8523735087) (lf 6420241635954756255760))) (node (node (node (lf 1006706695) (lf 139648580960286) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 96767426166832) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 13154385988) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443678910)) (node (node (lf 95117487743109) (lf 1130481580922486792) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783057) (lf 1130538762373087342) (lf 106114751783057) (lf 106114751783057)) (node (lf 8523620447) (lf 1071965570348023878) (lf 8523620447) (lf 8523620447)) (lf 3178801)) (node (node (lf 83418980840614172431630340) (lf 792718756098211854) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559221) (lf 96766418878476) (lf 12953559221) (lf 12953559221)) (lf 6912794663) (lf 3342697)) (node (node (lf 999903581552459926) (lf 11812429872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874309) (lf 9933160468) (lf 57729796874309) (lf 57729796874309)) (lf 16577880243) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 8265105207707556298792) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 138001863671876) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1048664) (lf 65426780905495) (lf 65426780905495)) (lf 3318163)) (node (node (lf 96217938927759) (lf 85221278679048) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025196665124454420) (lf 91268592222216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12986944728738600517712) (lf 3375425)) (node (node (lf 2080579607) (lf 1130538755930636302) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 1107962482066653196) (lf 8523341855) (lf 8523341855)) (lf 13282128667113555558440) (lf 3441021)) (node (node (lf 96218610196615) (lf 16509747227) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455598217) (lf 130851950936086) (lf 114912455598217) (lf 114912455598217)) (lf 16980549845) (lf 92369580261406)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 891803996086911014) (lf 92919941079177) (lf 92919941079177)) (node (lf 1504253957957533710) (lf 135250937036836) (lf 1504253957957533710) (lf 1504253957957533710)) (lf 2023657)) (node (node (lf 110510650499207) (lf 138550143057966) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524477583) (lf 1071971070926241872) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691792317210304249880) (lf 8707655927592038826022) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3522833)) (node (node (lf 10035389090457605750792) (lf 747682759690207244) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1581225) (lf 7674638242969750470664) (lf 1581225) (lf 1581225)) (lf 7852597349) (lf 3359055)) (node (node (lf 1253401) (lf 1130534358286712852) (lf 1253401) (lf 1253401)) (node (lf 117111478853765) (lf 9530179598) (lf 117111478853765) (lf 117111478853765)) (lf 8389500973) (lf 1179664))) (node (node (node (lf 9463472261) (lf 7084333437505344225310) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 891809493645049904) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839167571) (lf 127555160834096) (lf 5839167571) (lf 5839167571)) (lf 114852565098911132447113276)) (node (node (lf 7379454317793297612932) (lf 139652204838996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622121) (lf 1130533264412213352) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321749) (lf 8560181070686570725444) (lf 6510321749) (lf 6510321749)) (lf 3309861)) (node (node (lf 936845489248256136) (lf 1130534357749841932) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 2056371) (lf 8560226073697495678984) (lf 2056371) (lf 2056371)) (lf 16443547813) (lf 3440993)) (node (node (lf 221195) (lf 1044920335768289302) (lf 221195) (lf 221195)) (node (lf 1646665) (lf 1107963581578280974) (lf 1646665) (lf 1646665)) (lf 1144045712696983726) (lf 7379481334988652527632))) (node (node (node (lf 1543626759) (lf 94569274638376) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 1130517868833275972) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330671253) (lf 134153707094086) (lf 121510330671253) (lf 121510330671253)) (lf 70927023841377)) (node (node (lf 94567463469188) (lf 10402988040) (lf 94567463469188) (lf 94567463469188)) (node (lf 864788446912544936) (lf 6493884492663606050824) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376054815) (lf 8781713137456840015942) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 117108257235091) (lf 891797947900542990) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091061) (lf 129751768203276) (lf 16980091061) (lf 16980091061)) (lf 15638257831) (lf 3539315)) (node (node (lf 29140078370853) (lf 13288824902) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 882786896731209748) (lf 57729259970569) (lf 57729259970569)) (lf 64329148440629) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 7084333445201925619756) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 138001997561926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568553951430) (lf 15570305128) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3482023)) (node (node (lf 711647915559436422) (lf 1130533257969762312) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12685058197) (lf 114358336749576) (lf 12685058197) (lf 12685058197)) (lf 123709958095056) (lf 3522881)) (node (node (lf 47830836371475) (lf 738675560972320788) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226783) (lf 6124994650483552600078) (lf 12819226783) (lf 12819226783)) (lf 15638241481) (lf 3441023)) (node (node (lf 1035923583082487942) (lf 747687708499165220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044945627757707400) (lf 7305703369191469744150) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443416757) (lf 95668786282536)))) (node (node (node (node (lf 80273610948740) (lf 117661971955796) (lf 80273610948740) (lf 80273610948740)) (node (lf 128104984289447) (lf 137999850078246) (lf 128104984289447) (lf 128104984289447)) (node (lf 794705) (lf 108862791794726) (lf 794705) (lf 794705)) (lf 1024123)) (node (node (lf 84122371432581) (lf 109964048269376) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105872015) (lf 1107999867945271376) (lf 105015105872015) (lf 105015105872015)) (node (lf 1810643) (lf 8707746005082144538672) (lf 1810643) (lf 1810643)) (lf 3375385)) (node (node (lf 114908697059469) (lf 882790748511567884) (lf 114908697059469) (lf 114908697059469)) (node (lf 516147) (lf 9002803816279254106120) (lf 516147) (lf 516147)) (lf 7315693605) (lf 3424599)) (node (node (lf 48929945329673) (lf 10403102742) (lf 48929945329673) (lf 48929945329673)) (node (lf 125357748953220) (lf 6493992582353198022670) (lf 125357748953220) (lf 125357748953220)) (lf 1135037413930598572) (lf 7822131135164449013776))) (node (node (node (lf 10000375941) (lf 105563719991326) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 138000521166896) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 11812208688) (lf 14430134419) (lf 14430134419)) (lf 1139548160517701820)) (node (node (lf 9813857012692421804043) (lf 139654889193596) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 26941055115281) (lf 1130537662458789992) (lf 26941055115281) (lf 26941055115281)) (node (lf 8389369941) (lf 1062957271447437380) (lf 8389369941) (lf 8389369941)) (lf 3227943)) (node (node (lf 82814444134824463330082835) (lf 698139315632504846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150015983770) (lf 8707908112678497615880) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986815079) (lf 3539297)) (node (node (lf 10551816850382935736334) (lf 1130534358420930582) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 40136939708425) (lf 8559964871516177481748) (lf 40136939708425) (lf 40136939708425)) (lf 1144045712696983726) (lf 9371729694952907980816))) (node (node (node (lf 4765048839) (lf 95668786282536) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292645) (lf 1130531062973005892) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653364884) (lf 130855843250256) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1729453183866765376)) (node (node (lf 2080514063) (lf 1130494775062216712) (lf 2080514063) (lf 2080514063)) (node (lf 434227) (lf 81372987424776) (lf 434227) (lf 434227)) (node (lf 15101321431) (lf 1108013059601662040) (lf 15101321431) (lf 15101321431)) (lf 3506487)) (node (node (lf 810731505810817156) (lf 1044920335231418382) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592303) (lf 6494001588452941152268) (lf 4362592303) (lf 4362592303)) (lf 16577781959) (lf 3211639)) (node (node (lf 810742502202318980) (lf 1269848) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57730333745161) (lf 1044916484390453268) (lf 57730333745161) (lf 57730333745161)) (lf 13724936101522781667380) (lf 98966247473176))) (node (node (node (lf 22541666230281) (lf 9297969755648862617644) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189349415) (lf 1071965573368102982) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553853078) (lf 135255903092846) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227913)) (node (node (lf 783713206178758790) (lf 1130537656016338952) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 130851011411976) (lf 134702322458773) (lf 134702322458773)) (lf 843877) (lf 3260741)) (node (node (lf 118207768879251) (lf 882790749048438804) (lf 118207768879251) (lf 118207768879251)) (node (lf 1441187619047702576) (lf 675618015336906766) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1925227) (lf 3277185)) (node (node (lf 26940786663461) (lf 1130512369127571492) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436383245) (lf 882787996242837526) (lf 5436383245) (lf 5436383245)) (lf 2023543) (lf 138549740404776)))) (node (node (node (node (lf 2483101701) (lf 1753174) (lf 2483101701) (lf 2483101701)) (node (lf 11879653541) (lf 1071947981182058534) (lf 11879653541) (lf 11879653541)) (node (lf 6510223377) (lf 129753513033766) (lf 6510223377) (lf 6510223377)) (lf 2072827)) (node (node (lf 110512261111941) (lf 9298122889031309770816) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781442908838841073806) (lf 130852286480472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2056415) (lf 936845485422542896) (lf 2056415) (lf 2056415)) (lf 3359007)) (node (node (lf 97316510998665) (lf 936833944040112140) (lf 97316510998665) (lf 97316510998665)) (node (lf 1548443) (lf 8560172030501967134728) (lf 1548443) (lf 1548443)) (lf 15906709733) (lf 3277145)) (node (node (lf 84122774184073) (lf 792718756635082774) (lf 84122774184073) (lf 84122774184073)) (node (lf 5839069255) (lf 9002758783581515202574) (lf 5839069255) (lf 5839069255)) (lf 138554371768492) (lf 7084306408210998558736))) (node (node (node (lf 13221666949) (lf 7896161313535881281566) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 1071953478740197424) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327403610181) (lf 127556503011396) (lf 64327403610181) (lf 64327403610181)) (lf 115457138711704186634616894)) (node (node (lf 1155085) (lf 130852286586990) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 1130534364192292972) (lf 97318524526761) (lf 97318524526761)) (node (lf 16980353237) (lf 936857580050448454) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 16845488142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 7305586270103599759372) (lf 4094074925) (lf 4094074925)) (lf 7449927751) (lf 3211625)) (node (node (lf 105014031999119) (lf 85222218530838) (lf 105014031999119) (lf 105014031999119)) (node (lf 57730333745223) (lf 9932832788) (lf 57730333745223) (lf 57730333745223)) (lf 16577896691) (lf 116557896908816))) (node (node (node (lf 13355786375) (lf 7896107275837910876200) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 1098986071620747332) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 15570108504) (lf 1761367) (lf 1761367)) (lf 3219847)) (node (node (lf 87420906365067) (lf 1130511267736879112) (lf 87420906365067) (lf 87420906365067)) (node (lf 133052988022930) (lf 6493929528659879837704) (lf 133052988022930) (lf 133052988022930)) (lf 14967038111) (lf 3473723)) (node (node (lf 954862087049461892) (lf 1130534357884059662) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516127) (lf 8707655913298387664908) (lf 516127) (lf 516127)) (lf 1908841) (lf 3219847)) (node (node (lf 1026919682631049348) (lf 15838961772) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035271) (lf 96767089967126) (lf 128107132035271) (lf 128107132035271)) (lf 16443662549) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 138550008840236) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841409253391) (lf 1107994370387132486) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106603545) (lf 747687704002871332) (lf 48934106603545) (lf 48934106603545)) (lf 3358987)) (node (node (lf 26939175854089) (lf 137997837139976) (lf 26939175854089) (lf 26939175854089)) (node (lf 7986274327) (lf 6493992579054663139336) (lf 7986274327) (lf 7986274327)) (lf 1892581) (lf 3211591)) (node (node (lf 118208171532435) (lf 936833944576983060) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441222253865320496) (lf 9002686725987477143566) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 15906726059) (lf 7379382255796850196496)) (node (node (lf 57727649128487) (lf 1071946881670430756) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495245659191148556) (lf 82471962738710) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 17114783987) (lf 1409068))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105565196386356) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727649128457) (lf 1130500274633703462) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862215) (lf 127554355527716) (lf 7449862215) (lf 7449862215)) (lf 1144050111280365782)) (node (node (lf 79791760605869320014209028) (lf 7896161322331974303790) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318524510375) (lf 1044949473161969744) (lf 97318524510375) (lf 97318524510375)) (node (lf 103971162662587912732344344) (lf 7231916401692590342182) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162383)) (node (node (lf 44533509398541) (lf 698140415009931276) (lf 44533509398541) (lf 44533509398541)) (node (lf 1581237) (lf 8560036922513145774088) (lf 1581237) (lf 1581237)) (lf 1990891) (lf 3440973)) (node (node (lf 963853893275631750) (lf 1130531059751780372) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5704851525) (lf 107761669537806) (lf 5704851525) (lf 5704851525)) (lf 8389501035) (lf 95667175669776))) (node (node (node (lf 2483200005) (lf 7379454321087469649950) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 91269868027942) (lf 128104447385737) (lf 128104447385737)) (node (lf 123159329702032) (lf 108863462883376) (lf 123159329702032) (lf 123159329702032)) (lf 70926889558125)) (node (node (lf 6198790635083801870468) (lf 9298113886230101524552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189365801) (lf 138005219033176) (lf 26941189365801) (lf 26941189365801)) (node (lf 2056395) (lf 9003056039848619868208) (lf 2056395) (lf 2056395)) (lf 3178789)) (node (node (lf 936828446616682632) (lf 1062934733606715404) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056383) (lf 8707754990291166740488) (lf 2056383) (lf 2056383)) (lf 15906676933) (lf 3318163)) (node (node (lf 1269787) (lf 936833944711200790) (lf 1269787) (lf 1269787)) (node (lf 126457260597382) (lf 9076689875064563744782) (lf 126457260597382) (lf 126457260597382)) (lf 140203773485231) (lf 7084324422609508073488))) (node (node (node (lf 1543577607) (lf 6420241649148895789096) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350181) (lf 891820488761327684) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762974726248130400632900) (lf 13288276038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443547838)) (node (node (lf 79174300680324) (lf 698139315229851656) (lf 79174300680324) (lf 79174300680324)) (node (lf 106114751766697) (lf 134150821511284) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510338079) (lf 1098987168514900038) (lf 6510338079) (lf 6510338079)) (lf 3211569)) (node (node (lf 10182981059645083369476) (lf 1130500273023090702) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559213) (lf 114358605185036) (lf 12953559213) (lf 12953559213)) (lf 16040927463) (lf 3506539)) (node (node (lf 999903581552459918) (lf 16845766704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120437257) (lf 792714904183635988) (lf 44535120437257) (lf 44535120437257)) (lf 9224480056519836713138) (lf 86871619387416))) (node (node (node (lf 13355901063) (lf 138549740404776) (lf 13355901063) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 936857584546742342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151126) (lf 129757942218856) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211)) (node (node (lf 96217938911371) (lf 137997836812296) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170917) (lf 96766150443016) (lf 12148170917) (lf 12148170917)) (lf 12987084341976450695256) (lf 3408193)) (node (node (lf 47830836387863) (lf 698140415546802196) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575599) (lf 5534689832924518449166) (lf 12953575599) (lf 12953575599)) (lf 1621353597059530792) (lf 3473789)) (node (node (lf 127004935774343) (lf 16510050422) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595131529) (lf 134150485868566) (lf 128106595131529) (lf 128106595131529)) (lf 16980549813) (lf 117658348077086)))) (node (node (node (node (lf 1138823) (lf 116561118134336) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 1130512369261789222) (lf 128104447402149) (lf 128104447402149)) (node (lf 1504262754990161934) (lf 11006902308) (lf 1504262754990161934) (lf 1504262754990161934)) (lf 2007273)) (node (node (lf 92919001325703) (lf 139649654702126) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221927) (lf 1130534362313244752) (lf 131403519221927) (lf 131403519221927)) (node (lf 778267) (lf 1044926379995103270) (lf 778267) (lf 778267)) (lf 3358995)) (node (node (lf 10035389090457605734408) (lf 1130494775330652172) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1581209) (lf 792708307113869320) (lf 1581209) (lf 1581209)) (lf 7047258181) (lf 3457359)) (node (node (lf 13745439023113) (lf 1098963531162615828) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571875973) (lf 127552879132686) (lf 125907571875973) (lf 125907571875973)) (lf 139104127639725) (lf 6198817656675055681552))) (node (node (node (lf 10000343173) (lf 7822203200455068467230) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 1130512369932877872) (lf 15637749897) (lf 15637749897)) (node (lf 7718215763) (lf 129754184122416) (lf 7718215763) (lf 7718215763)) (lf 1139548161054703836)) (node (node (lf 7379454317793767399558) (lf 123159664394326) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189333009) (lf 1071984265065775208) (lf 26941189333009) (lf 26941189333009)) (node (lf 794717) (lf 8707755023276515573828) (lf 794717) (lf 794717)) (lf 3326245)) (node (node (lf 936845489248239752) (lf 1098963530625744908) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1400987) (lf 1044909887320686600) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 3473761)) (node (node (lf 1302683) (lf 1130531059885998102) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 82473304375316) (lf 44535120453701) (lf 44535120453701)) (lf 131407344877742) (lf 7895990169053459496976))) (node (node (node (lf 2617368583) (lf 7084333443002902364200) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 107762542116932) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470204565) (lf 135253218738246) (lf 134704470204565) (lf 134704470204565)) (lf 70927023841345)) (node (node (lf 94567664820356) (lf 16845438984) (lf 94567664820356) (lf 94567664820356)) (node (lf 797232803100295312) (lf 6493893499862860808200) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1040479) (lf 9076870049835984470086) (lf 1040479) (lf 1040479)) (lf 3522869)) (node (node (lf 99516071190661) (lf 936833944174329870) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091053) (lf 130851279847436) (lf 16980091053) (lf 16980091053)) (lf 16577847527) (lf 3195253)) (node (node (lf 10773348923201055662084) (lf 16845946950) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57730333810761) (lf 8560172037099036901396) (lf 57730333810761) (lf 57730333810761)) (lf 68727329169461) (lf 94568200896536))) (node (node (node (lf 13745036271623) (lf 7379481350381815316524) (lf 13745036271623) (lf 13745036271623)) (node (lf 8707709974640019669132) (lf 1044943975603830854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 999917328870719638) (lf 130857722298476) (lf 999917328870719638) (lf 999917328870719638)) (lf 3547567)) (node (node (lf 783705509597364358) (lf 1071941932593037320) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148056213) (lf 9127526408) (lf 12148056213) (lf 12148056213)) (lf 15101313244) (lf 3547567)) (node (node (lf 5838659603) (lf 747682760227078164) (lf 5838659603) (lf 5838659603)) (node (lf 17114325167) (lf 6493929531958414721038) (lf 17114325167) (lf 17114325167)) (lf 15638241449) (lf 3473791)) (node (node (lf 126455112851590) (lf 792723704772952100) (lf 126455112851590) (lf 126455112851590)) (node (lf 1044949476249747592) (lf 792716003695263766) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104664461525) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 1736788) (lf 1089541) (lf 1089541)) (node (lf 11342766217) (lf 1044926383417786406) (lf 11342766217) (lf 11342766217)) (node (lf 663569) (lf 114360350015526) (lf 663569) (lf 663569)) (lf 1040507)) (node (node (lf 92918464454789) (lf 9371846814931498893376) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384938639) (lf 127553751547992) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056413) (lf 891809489148756016) (lf 2056413) (lf 2056413)) (lf 3424537)) (node (node (lf 97316511015049) (lf 1130511268005314572) (lf 97316511015049) (lf 97316511015049)) (node (lf 94905178124558540946620442) (lf 9076590792574226530312) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852564549) (lf 3490135)) (node (node (lf 1261056275853262868) (lf 738675561106538518) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1026937276696404100) (lf 738668410120208398) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 130307833233580) (lf 86871082516496))) (node (node (node (lf 11074117765) (lf 9298023791147809767454) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 1044931880975925296) (lf 11611234443) (lf 11611234443)) (node (lf 1089988771796639890) (lf 108864805060676) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9335178535360133824700)) (node (node (lf 9597722763) (lf 85221681618958) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 1108013062084804712) (lf 35737416605713) (lf 35737416605713)) (node (lf 1024093) (lf 1107993268392230980) (lf 1024093) (lf 1024093)) (lf 3309863)) (node (node (lf 10134659219) (lf 698140415144149006) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 5534689831825006821388) (lf 4362575925) (lf 4362575925)) (lf 7047274567) (lf 3162467)) (node (node (lf 10551960982613777399830) (lf 1098963531296833558) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852103) (lf 675621316556144660) (lf 48933703852103) (lf 48933703852103)) (lf 7986913395) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 7379508369780556333096) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 1130533261996294212) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098995421161226388) (lf 134154378182736) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162371)) (node (node (lf 3154255887) (lf 792718755695558664) (lf 3154255887) (lf 3154255887)) (node (lf 7717953587) (lf 6493920521460625080328) (lf 7717953587) (lf 7717953587)) (lf 17114603743) (lf 3522871)) (node (node (lf 954846693886673028) (lf 1130531059349127182) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592287) (lf 7305703363693911605260) (lf 4362592287) (lf 4362592287)) (lf 16577781927) (lf 3252619)) (node (node (lf 1026919682631073957) (lf 2056280) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912455614661) (lf 1071938082557329428) (lf 114912455614661) (lf 114912455614661)) (lf 13724904574675183108148) (lf 7822320290746845429784))) (node (node (node (lf 40133852274697) (lf 105564659515436) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189316623) (lf 1130534361642156102) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 135256305746036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 1187857) (lf 1107970729612066824) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 135249057988616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 942181) (lf 3293509)) (node (node (lf 87421443301511) (lf 1130511268542185492) (lf 87421443301511) (lf 87421443301511)) (node (lf 11806492703664705601584) (lf 8559964868217642598414) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7449976939) (lf 83572547584016)) (node (node (lf 22542605918217) (lf 90170356072484) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315529741) (lf 1044917583902081046) (lf 7315529741) (lf 7315529741)) (lf 8523800691) (lf 139649252048936)))) (node (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 1130534359494672422) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085524113) (lf 130853024677926) (lf 123709085524113) (lf 123709085524113)) (lf 2089211)) (node (node (lf 92919001391241) (lf 138551351017536) (lf 92919001391241) (lf 92919001391241)) (node (lf 8781505959783715651726) (lf 138004682096728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1826971) (lf 1044931877553242160) (lf 1826971) (lf 1826971)) (lf 3440927)) (node (node (lf 114908697043081) (lf 85221547114508) (lf 114908697043081) (lf 114908697043081)) (node (lf 2056381) (lf 8707745983091911983112) (lf 2056381) (lf 2056381)) (lf 16443580645) (lf 3293529)) (node (node (lf 10268893333) (lf 1130500273559961622) (lf 10268893333) (lf 10268893333)) (node (lf 12027736550504451858438) (lf 747675612059320334) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1957999) (lf 7379454313390888255504))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1098975076504469552) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 130855037943876) (lf 48933972254741) (lf 48933972254741)) (lf 115457138711704186097745982)) (node (node (lf 3020038157) (lf 698134917183275016) (lf 3020038157) (lf 3020038157)) (node (lf 106114751783085) (lf 1130537662727225452) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 8560226107782356140102) (lf 1826911) (lf 1826911)) (lf 3408175)) (node (node (lf 1220629) (lf 738675560569667598) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 675616915825278988) (lf 8389107765) (lf 8389107765)) (lf 7449927719) (lf 3228009)) (node (node (lf 122606218043535) (lf 11007123492) (lf 122606218043535) (lf 122606218043535)) (node (lf 48933166964745) (lf 130851816718356) (lf 48933166964745) (lf 48933166964745)) (lf 16443662547) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 109962437656616) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 1130537660042870852) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426915254343) (lf 15972810840) (lf 65426915254343) (lf 65426915254343)) (lf 3260675)) (node (node (lf 96216999387275) (lf 891797947497889800) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 8559964864919107715080) (lf 1482805) (lf 1482805)) (lf 17114587295) (lf 3506491)) (node (node (lf 954862087250813060) (lf 1098963530759962638) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1040447) (lf 891789697939456012) (lf 1040447) (lf 1040447)) (lf 1621353597059760200) (lf 3375485)) (node (node (lf 1368103) (lf 15973179502) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 108861718052886) (lf 114912455614601) (lf 114912455614601)) (lf 16443662517) (lf 117657945423896))) (node (node (node (lf 79791760533807327459983364) (lf 139649520484396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34637770711055) (lf 1130538759688732742) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332287348761) (lf 8560081973902582349860) (lf 53332287348761) (lf 53332287348761)) (lf 3457291)) (node (node (lf 44531361898505) (lf 698136016963354636) (lf 44531361898505) (lf 44531361898505)) (node (lf 1396149972701069334) (lf 738665111585325064) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1925349) (lf 3260743)) (node (node (lf 118208171532423) (lf 1130517865612050452) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575601) (lf 9076473702282449567758) (lf 12953575601) (lf 12953575601)) (lf 16040943819) (lf 7895891089861657165840)) (node (node (lf 57727112241161) (lf 1098968479434702884) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495254456089575436) (lf 91270471270436) (lf 1495254456089575436) (lf 1495254456089575436)) (lf 16577880279) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p25986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f26ebc57b0b5637562fe85089ba7012c6e1473987b215ca27dc75d0e7213ea332c6650ded37463ab807e9b9f02dc08980ee810f15ec2cb4085810a00040434dcd803e0e226e5c57b0b5d01ce0cf80728eaf1d5c3794dc9803e36ba60ac54d1829371e13b81e29b8b09cc07a4dc38a82117c1cf4dc18e76158a6dfc37109be07123a2c7450d7136f668686fc9b770bcc0ad4db98e0236d66da855e9b6f098c0644db58e4e1d0a6d9cd610e7536c613c81e29b5f145c21e838888eb0f6c6b2447388e6126c23a4d1f80d2347a6d6c43108e136ae2de852b0a1136a621f83888e8b1b8c3a285609b4f1504232839e9b4b364c02587430106368e39386789b4300b40888d869b3f003400481809b3b00240c14d9b80c60e9a6ccc4b910eb1354276472b80d21caa3aac17909ba11c22fdc4fb0bf61ce43ae875483130cec19b833910e906160c480110309365e01b81d49b2b04dc0aa459d897213b22ccc59d09fe166235ec615096e02fc6a7858d04a61d9c3a586bc9b2714dc2b24449889212aa0e3c31d063213640e34d9186da07c26c7c61f01e5363637187449b17008c12881ce8cd3159412880230cd1362605b80ee9b0f02dc06444f38aae07c2278c4f3092613c23b6c3010eda1b4e3ac86d29b0b13642764d83816e031a6c0c1b3018d1d3e3ae874e9aff02dc0764237846e00526bec055073d1d463a487509af70c7419782669af3154c2844d778b6219c26bac0810d531aa43abc75d0ce51cfe39f86c98eae1b226b9c5631ae3078c6b7c5b10e751b163ad86c49adb02046b5c6fb0eb619c26b4c01301d9359e11a82988e271d643894d6580660e5a2e1c5090c42170c2554d6386aa0dda6b0c75b0df5357e6af8d61183607d46034d61840607f45ff4d5f980230b40fc8c109abb0a642d74d5b8a1e0f242b245f18be218ca6acc13702ad355e0e2837106da03ca067c4df06e21922065c0cb0016033a6aac41d0215354e0d4835d02ca06da6a8c1a906c203640dc45ef8bde17842844d4f8682163431541c5835e071231ac61f06d6135c323854f069212ec31a8d4d8af6057a6a5c4d70cd7187c1b5864888cf119c335869e82bf187431986350b7a1494284415982b200340af40b1806214b4178822303b502be0588009015d34de02c80ae8cbb00f41c9465b800e197432d4c2980ce30a2625c4e90c7e1da4394472d8e5a1a5e3ac8696985311ac68a4c278a420e4260ec523041e15ca60ac21903dd300e696867697b714440e74b89842207ba5c3c54d042a07b25c0c5330acd1c761ee86af8a960ea2330c75b0e75192e330871d091101ce09b818680e3187c325406f8206011c0248045008601c40378b6b17b62f741468d1080e3040c03880730092012c022804300022e246138c15051a07c40f484fd0a0614c42a682091892300c28885650e7a197435481cf047e09442cb8c4a80df040c082807100de01cc07b8049008a010c5c08c17170630445c380ef00161abc60983d7074e13f41ca46af8086306469a8c1b01ee1abc60f8551075611ac614853518412e1e5c08049020a305c0228b831832040c608807100de01cc07b8293183e1abc5c383d708451abe0218d35183614cc07b8c29075613f428183f90d5e30745ff82610b2d30a60218d351836143c22e8d369703040c0828045008634445c08c29051a2e2a5c0c0431a2215640818049008a2e045c383d7074d2e06021855903de34440388073008a352c147828d042a08245c88b8f0d5e2e026a5c559020601c4037807301ee01140218b85052e34d41d58c31185a11742878533185634de69b85649a9300fc00a4d47887212226a2c3d91a651d4e6a085648d231d7434846658cca1d4a6a1c95d12b612aa6a0cd3b0e7934fe297803f072934f639386f69a771d743544d3988ba122269bc7410cc2109438e84e1091534d61ee8d338a960e9a3ebc43f0fad34c601d82f502b51abe299850f0002159405f86698e8a073c145c6690d5d02ee0d980ba850f0a2c14383349a5f02fc3fe4d2d8e921c72695c5511a53156414d4d278c9a21f2692cd05128934660f7854d0ab20fb234ecd190d39348e2cf829e9a4310343b7c66d0d411c3e3b7870e984b15ec2d54b87970e30941468c129a3f15641d34d1d8aae07ba68dc137030134663b587289a2f05340a880149a2b15541d54d138ab20eaa688c55903e11a163ab86848e1b1dac38646cf8dea1a4e3a486928cdf19bc3674d0f8c3a18d2686c75d0de51cae2ac81ee8cdb19b438747158ec21caa335c66b0e291c5e38b87330da9342e37b87270d593426379875d0e35191630f86449a0f1bcc3ae873c9a0b06bc0d980ec9a07153c2d54d01846a0a6a67fc5050a0e16aa67ec4fd09fe16aa67dc23504d933e61a98cec99ef03a40e34cf5885a119a679c55100ce0e9a678c23506960cd2677c7610dcd33b616a830099d708ac1684ce98a560e5a2d9c6a70b631d6c35840f38b62140c2d940f181e2003c07946ed8cde1bb2361c66f0d851cde30b84cf0c7d196632c873709f51dbe3a5876e8d831d2c3604ce7826e0052672c1af038d338e21884548ec31d8c3b04ce18dca1dc63b5869c8d471dc439986a28ed31dac3b44cdf869609a266ec4fb0e761d6c39b4cdb86f633663b4876b0dc9335e0d484c706ae06da1bec35306f9160e2c1832f0955) (q (ReplayFast.packedGroup 6 0x6407c8ece9db30f8c2b94ed78c1e115a76ac43f1a153b4e29f81e29da314fc02480ff1d9f0a0c766c0811d9735dc0f14ec982420b4a763c3dd1b352e262a5857284bb09745c484fd03b60a1e173828703d1097612e82eb03a933ae2ac81ec84ab095419a437f85220dfc6754ec59ad601fa761c3b90ac53b0602b8111016e376275fc0230492073a75ec52d03b51cfe15d873f0acd3aee24984709d7313f41d34eb782ea04f275ac059034202b2759c05b1d513ac629181d89d5f156472044ed893613b2756c5391d193aae23083b7073d342e28d81cf1a160e223a9c75317b53aa62a681ee8f2714bc0ed477d8f721df40b387929d4f0c8c1364ea58a5e0762751c25f03b13a860c88e9f9c1a1184325c64b0dfd386e09980b30042386a74ec0590342029a70dce1b1c193a6e01881d49d3314443a94e97805204cc0038de69d2b34ec39e85609d2734ec0e84e9180ba3772747c03307ce02aa746c02b0a22158c39e8d3b039e3a2e11f8da09d130a4c0774e878a221592716c02b0712074421c8e2c9b6b14e46da4e858a7207fc0f14e83809207fc7074e819bb239fe00981869bb3151402a85b11bb2078a73ec2971cf7154c0f8475d852e1d72706c0531c1939e622783989cef140c2c94e7586d20e0a739c5471b9539c624d84528ad307f42b44e3d9b86117c71e4cff99fe181a737c4bb0c5d39b62858db89cd7142c2af4e6985e61142379c6f30ddd399e2a883aa9ccb12e42294db59b6a353a2b4c5691a9d398e6868e618e7a159a72fc3711cbb137c6724e5b8e76364a72cc57b1b55395e3a185668ad316c42b44e559a1a1cf46ad4e538a1a1592728c517071120e60b481651071393e0b4839e904f1f2c42e8167104d393628787489c8f00cc29083949b6736cc2b34e3d8dfe34b42454e398426016c3b145698e76159e2b484f50acd38a626c81c299d3113c6744e0b80ba0e92357c05d0d5d380626f81c893eb27cc4fa84aa9be314742b94de39a0e33da6dacd6f19ed369667b850f00521cf468683889a9f013c13b853903c533de28785629703149c1ca477589b233923b5c49b08a91d8e147875d8aa607b23adc50b0ac1001e34980068eb315641d4474d80ca391a3a5c3c11b491d2629c8db48e8f14e45c047338a7238a235ec3410d79160e31185828e63015c71e4727877a3802392c0451c151c8e2a38df08e4301246f1471f8c2a353a2f8c61d0be118d631a8d4a836b06a40da41b9835206e2316c6150c5906ee0d481ba836f06a40db470b86da33da320c6170c8118f630b863c8c531854314462b8c2a18aa31fc6170c7d1bbe1e48e388daf1bbc36b46a58dde1a9234dc6ef0d351a36377868c8cff1ccc33f47098e661cc2371c7330e151a6639986988ccf1b8c333467b8dc619ea331c7270cc51c06393871e8dc31c9c380465f8e96197a36fc74b0e111a2e3a5868a8d9b1d64366467d8ec619f2347c76b0d1d04d63b58134816b1dac05a43438e920d0a36ec7490ee91a0e3ae86828caf1d6c32b45bb8e9a16ea2bcc7470af1124639284908db71c8c248468f8e4212421a1c6e106850c5e36f83168d031b7418b467d8db60c5a09ac68f026902d633e80b48cff1a0405a465f8cfe02d2003c65f000d195e32b80068cc7198c00346678cce001a6e9c3bf1ba5362e28a8d8a9aa313446a84c1d8a9a307209ec1b10279171e31085c68c87187c32146478c3e191a324c61f0c9118ce30e86328c631874318462f8c3a18ba0e1c1af038507260d781c8838306bc0e046378c3a18da725c0651a3930560328c14970f01845c340cf8c3e033a688c0691a21392621c848c9c8f061407281e89c8b10c42364d378426045c69b4e4382e60052710c3c91c4136ee09b8dba84e3016c109828d03d909ae135831b04e139061ed83a69c7f36bc684848c9c7b08a408b80a69c2b0f2470a4e3b8aaa0e9a71cc0291c2936d60fe8db49c6f017471ac551074d1bee2bd85928cc314dc37d86611b2538ce29382ec9c63085c02d8e2f8aa607ba716c2df02b538ae02d82171a391ae637186b89ae3125423646fb8df60e7c22e8186970307f45c082791ae138a60fe85669b6b09e46b946f79b6a1bda713c187002603ba712c50d0abd388e2a7857b0a1138860148d5b1a0e3852625c4c51895387e6b785649c3b029c00580ee9c37196c37e4e198aae07aa70bc2df028938562878da89c270844395457d809215946ff8e0e889b01a46894449889a112211ec57d0479384607c808089e701942794e0f803606540414e0d88c20e7a705c5391bc5382603183aa9c0f143c702c5330ac5380e08180809c0314346c94d8d8cf636342b14dff9b1a19ea6fec757010537a60d18de89bf735dc03e46798cf20aec39386ca9bf3152c1d683a69bef152c6fac05d074d37ce2a385729be308b42b945d78a2e11142eb46878eb61a1a6f7c6b1057537b607a8273057537ae00980f49bd300bc05646d98ed61b6418b4de78266064421f8029028937960ca84410911378e0fd8dc69bc314740434ddf8a0e16ba6eec54b07c20e9a22dc19d0159115e22b849508b536f633285d68e3736f46d746c589fe16ba358c6c50d610bb601c839485d30bb417483348de71bcc21f875d0e3612326edc2f302b12e1e1468b869bb309cc07742898a3a00e412bc3d9072908f614482570172) (ReplayFast.packedGroup 6 0x211a358c031036606c46a481f31f2e09341fc88db0206082c50482790a7e012415d86b103c53e5e0f9803b006206cc0d88d49122a22fc48185131f2a243410789230a663dea7cac2790a7e01240f186b31a1a3dfe791891e93f709ec07a88fe924f27ec7bf892693f7092412689fa9f273e4c13d827714393e4e254849f093212944a082791a853e460d981af01e93b360d981af01ea341413980f71d993e3e6bb80809f1b0d5c1bc4f8b9f160fdc1f989149f1724741fc8a4a9f133e240fa820111a53e264f681fb11a13e1e7c3820303fa27b27c3c9f903ea285a7c2c11901d53e0e10187529f0306c40d980149eff092c4854f7d81ee34127bdc1b30362352448a8031007622fc48183cd1b4a1114497852d04161ba26e1c1b3035e021412080f701da23fa2f8c4bd069a17c2325c45f0c96370a374c2f103ad0bfe1a982ff06f21b4e36986e89ef3188c2bf84aa82ff05f40bf801499bb08ec14f458b856a01d408745898b16162466e4f7789ba05e40e14f7589ba05e40e244e78d3a139a66eccdd0ac53dce1b782a18c06136c323429d85420c8c14e468f885a1a3a7b8c4d70c930dbc32446bd84660aac35e41bb89a60d942fc81ba9edf01840f44f6d86ca134c31f4f6b8a520762361c2850d86103a7b4c0651a3506ee0b886410d4606ea691c0d11a453d9e03281e89ecb14a40eb4f6389723d727b0c2c307051c7e25b871e867f0cfc2e786289eb303147ac4f5b88be102a7acc0c300293d5e29383969ea30d3c25d86329a43054c22a4cff89ae13ba667c6d30d3d322e2a981ea97f3018414f4bd783ee322a316c347057e18b2456c43108dd210612184f08fbf12ec7ae412b825604bc133805704463d423b3c0671a351c4e3b7840e8e0f153c67f46df86da3d5a366c5550745090e121834705961d9c20f870709721b34079830710460c3c0ac880b10261f0c36f8817028212145eb47118b4a18fa383c243068e0b2c3b3841f08221b34383838306a21c44455888f108a03643898f5d11651c4e2688171073a34840dd4711868e0e0c1a888ad1eba1c4441d883110820e7426785a50bf21c4c2054711861e134c3e987df0b4a03640b88711081d22b61a3876701e63d740c681850fd21b7c0b28be4907310c422847d9864609a23b3c36b07051c4e38786408e0f0da41c1811b0ee91b7e2d288048db316344104243860e090a223c5e70c65090e20f824309760d243198d0f0c6a161420886d9115617942e488ad09660e1c7ae83fb11661c1c23d842d0e26111a36cc243097613bc26c83490c66343c29285970c6a141c28187671eba181c20f83a30d9a15ec187881d0bf220140c286df114a1b643ec883908fa2fe23b3c243069212ec3b2c5e50c651b7e2d2839d199d1b662d288828d9b0b14316c3670705090e12188208683114c24d84ee85cb17e431e42439eb61ff440583410b1a12dc20f84111eb23d84316875f0eca1d9c36686df07fe0fec1c28823102e0b541af84b9068218547aa849b09b2114c7b1813f0db2090c1724f618682172440b84b9061a13bc7b087f309361c1c0e684550d9a04fc16a82e29ec706a43f44f618b1a12dc1fd8385102e3d7e25c8f55093611427aec4d509dd3d6e26b87fd083e10447aa881710163d66259833d104216342e7862d0ece1b7c1fd838710253d5e07287749eab12e42774f5399fa37ca388c76f03751b0e36187109ea300c40564f4f8aaa37d27a6c52d03ad3d2e3b386df07fd3d2622a84511e8f00f45c04f45807607527a1c0d910a93d0603383a49aab02fc06982ab0372355479fc68b0d411ce602483bf0a8a020c6b5839e8d5f146c75f4681887e123469680290dea36a232fc52305f700c40ec42f987c21aba123c5210e71090602280fd00f905be33986711a7635840e7839f048e090417d82f902de1a0432f865a99cf017c6734f3d8a8a078a79dcebf020635d279ccda30e86394a73ec0611cf937ae02f8deb03153cde288801d0ce619c469d85b117b60744742833d04661b0279ac01d020635d47874f3389ba0712798c08300de0212360c0491d0a0b541ad82850d821a02797c0811b461d0c6c94f2d89ae191a795c0631c693ca62a38f278a4615ca792c2ef02b137f66fe8dae9ca3006c70787571c291d762228e508d7701843ae427f9b461d0c13ec5390ac9094e288801d008a19cc3388d3b0b622f6c0e887251d0a0b5419e827d04fe1b6435d82529bbf14146ef4f2380360f2c6d44efd8a5e3bf2790c2010a320b8403e86a903a13b8e01d8ee29c5b146c7164f1f89ba339278ec20f03b517062e082dc9e3701940f74f19807614b417a81da9e2f00e41c94f1581023c4e6d1874319ed3c462888d9288d311a41d54f0f8a223afa786c52f007e0e62785ce5701093c260408e579b46395a783c53707820074782c5111df110de00f8082827304e421b4e058a223812781cd8d1c2300640228e109e03082c3954eff843a0bc40ed4efd807e0e5a77dc0190a66041477ccd8d01013bde1468dce9deb0a0c7424ef387ae0bb2778c50f1dd13bbe28d8da89ddb146c0e7823f1b0d3bae29083e305d933a601e8ce89dd30e24259842d07fe1b6e36f86da9dcf083c7544ee58a42095a6d8c53f1b613b8e11285231dc30bbc0ed4edf80d2351276ec53f0e413b6e0338d329d8f152c7634ecf8a7e))) (q (ReplayFast.packedGroup 6 0x6340d881b31f5a082c7d7804100293ebe0d78fae9f63240c49782f302b206340cf8083008e241a7d6c1af02063cc4040818d0326012c7d68faf9ed2056417989b69f5b1cac4bc4fab8a1e22fc0128fab03e6080c0fe88d111a63eb43778daf118e3c644794fad9a3a23dc29a86f69f573eac29885330a6a14e447788f711a634740f88e7d041609cc46188d101f6092439f4fab804a143c0d885651c421cf44638d0d1a760e246d786af087223cc46882f3007605727d4c57b1af139a60d88499094a055c73481549f4f11c41d54ec59b4e063c7624fa38a06165a7ccc50f0a2228a401f89ee9f1714d42b24f399e7202027bec43d0c953cbe20489449cf739ec5164f03945a10045184e7b9462100c4a247f98ff2362a493c3cb1465160e4e2858313b901f6023818f00f9160e7c085831cf6249c1fc8033139119a628a82030a6e0ef43344e7b8b062332554c9cd07662762493c017117e00cc018802f122a249c48589031552248c7c58903122a126425283e91a6a246448f8453076210fc4524aa984062f6c3568d3d1c2a247a53cc3b31b251e161d685668b07160c48446b1809606cc0d780f5052e2434342c1fb0a8a3b322c1c5831f02005c08186b10f0a29e402586850d5625547c88273052e285c0fd854503c63b3435983b51a76294c6c5803f13f11aae025850b040e0f0479746858206093400b80b315520fe4529803f13f208046c586ab0d0a0302554c50b040e0f0429b8f0294f3005c53c8103049a29bc1038aa90d661b1c15d82731f2225346a78e7b14192aa625481b1093e126425281b31a76362c4fa8d4907f2291a53cc1b3035e15441d383ad07ae2aa47be80f5052e0fe45298a09040e29e27bec3f912912aa61fc8a53040e2a4672b8e108f0b1ac4081824d00da3e0418e832f04da0fdc7c58a87007e081c6028f0f0d561b2415d82731f2204a43c24a79809214e47664873875a0f4c7958a6e8ff31ab46d18f308d6309342c18f81002e0c74197826d06561ac40e585150402183c53c887300963cec1da83bb14962a4401e82f712fa0b843fc48738c1e040c126806d063a0cbc1368aa9075a1e140948f2b10e52aa610085151d7e1ab46d18e1107ee3e2c4a78a6707b23caa53cc6b10402145475f86ad1b46160c7c08017036606bc69a8a791e7638440258049129a3df45064a7989320c743078637049a0cbc1368873077e2a84554862710f921ce18e824d065e09b453c81cb063a126419584a514d60f2c523803d05ee25e422a82e1088221ca7cbcf9714ce0f445354f9787760efc54146b19f021ac41128499094a183c1fc89f10ae200f422a8c268d631ac4126806d063a0cbc1368f971f1221327cbc24d063a0cbc13681b10366352442681fb07f228227cac1b3035e3df614b80f48d6308642c1854703dd160e18e832f04da12a424f8325093212942c186b105363df40f98f950402081c7cb832b094a242c49185230a9a34747d14f97893212a47c0849f094a160c19783250d620a6c7be81f31f2a08041038f99063a09b47cb4fa588e2344a7cbcf9707f2294a7cbc54d0656129468e8f970a463e8e28486e90b8d3e6619584a5007e3e8c4fc4f959efa07cc19783250d620a6c24c849f095212942c18f8106563e547cc83851efe080c4748fa38a9a148468e85090c1e171a7cccf95117e0fe446d4f95865e3e0419286b1053e00cc7ca81191f153e560d981af065e0c9435880ed053d3df619783250d620a7c1398f81036606bc7be8f99002e3e5445f803300622454493890b0a260aec0e78f9f9a761b1a7cac24d05761b1c69d83f91b163dfe7bf803f006623427bfc8db006227c27bec32f064a1ac414d829f04e63e0400b8f7f124e3e5428a81cf0d561b2415d832f064a3df414f4f7f865e0c94358829b053e3e040d981af1efe3e6607b80ec9eff00ec0d981b11a9209cc00b81af1f3e3dfc7cc824d05761b2c6d183f900fa25d40c6818f1f43367c4d04f99922a0ed47cc4f7f836606c46a48f7f01013e7e0d981b11a923e7c7d080851eff19cc33a8d0d0d920aec12689151206144c7bf4fa1808e06cc0d88d49035e06340c0890707f226827cfc04b075a3e7c7ccc3ad1f3224627cfc3f9148e3e662ac8d9a9f2b005c254849f09321294493890b02063e5415d86cb1b460fe44f8803d12da3e74798807d075a012c7cc4f9d836206bc0c6818f13f706044cb46b18d6227ec4df4f999b3627d27cac5310ab215344f989f90096142c1e08ef893f73e5435889fb03e63e24100820303da153447449fb93f61ac44ef89271b161aac3648f9b036606bc07a893a93f73e547c086b113be249c00b890b117e145410081cf0d4e16c44fd8f99121a01246d84f999216145400b8201039e34ec39e8f990432248a7ccc5330ac60f5448f49fb863a0cbc13681b3035e27ec4234f959f2a24227c2c1b3035e3e127cacf8100661ac44ef8927036606bc7ca8f991b161aac36483f91f163e6c7c289489f3709ec07d82ba9f3300cc7cb4f9580663e547cbc3f913e13e560f98033040607d41fc8a531ef62822358c6b113bd3dee2a681ec8d6306cc0d88d491f0200ec018831d065e09b43588f97122a22fc48185131f2a24340f685310a9a248c1038f7a9f2b07ec7ca4f9787f2093446d8f97141207b42a68a53040e21327cbc27903f6) (q (ReplayFast.packedGroup 6 0x27d2341c95504ee285a33cc9ed04ee24fa23bc9ed1f0e353c4fc420f93a2001448481d307ea27220e9c1b1036600cc00a40c1865e0c947eb4041849227c2002c32f064a06cc0d781d310de00145338fbf151a010414d80f50812253a020c1d3000a238c4378d19138a3ebc48e8041183a0cbc18e820f04ce0864602824914ce030424f84a5182a347423b89a7152a1194425420f938a074c020886f183a15347df832f064a083c0f68fad053d030602581b1036607cc1008c051a923b8c60a8d1d149625f44d38a95076a3b12002cf9b1a32271402081d310de30742c18413000a03041fa89190d623f32060ca47009610042018a59129215ec2a385af052e1a1450440059f36346420989c503a63ebc020886f183a160c254832f03620c7424f8499094a06cc6a482671bc23f3433c89f514ea08041248dc50d8e1b2c3418da30102001406046798952127c24c84a5036606bc0258401080627f46a18201049203d404082730cf13f367e689189a3306c40d98fcb1a9234627cdc9c50082074c4378c1d0b060cbc0d8831d036622fc46f83f511b635241338de1080223ba6e2c1b3035e3e6c15d8dc512993f36200892a8d63100c35888fe9bdb27f4771898a983b248c4748a8714de3ebc02583bb003206c40d981af07ea294c6a489f90402092404086750d92100c6f68954910f0f4454b486f8082276443782190e5521ce4398a4f078e2a0a439c3cb07a2292a437c8731bf2074c44388e3117e06c40d98fcd0b0621cc437857b0a3a0cbc18e82670b2d21be44388d303a622fc43989c5065e06c418e832503660a6c4778279183a35241ec826711a209244374c1d91c6307445f4fcd9a9230761fa88da910f074c4e281b10366221c0fd8f89121a28446a48c1c910f27140e98faf10e6152c2c1851d110e24340248fe51f9a346448a80810ce619c468685b11b6224ac2bd8593123e36bc28485db125d3f367f28887121a01244e281d31f5e21cc0d881b31a920f647e68fcb12563f9e0408d771b613f9644381d3123a0f4448f488790e637e44434fcd863a0cbc0d981b11a92099c439854b03a627141928f2b048e04a414c830d1fa937ee0248dfb1b61221e4e281d31f5e21cc2a585830a3a0c7424c88871f9a15ec2c985091fc7176c3194fcd80323f3402480810ce216c46d88a8d07ea29627f0c0851fbf06545094fd99f9a006402480810ce619c469d85b11b6227f43578a589f9b284460ec3f51411221e6a288738736074c02089c5065e06c418e81b3124623a45438a170032040c0fd8049110e2abc1fa8a531a92099c4fc823104921e6409488731e7613d47664887809207ec0818019036206cc13c8db10d6a1adc3648da30576020412483c713f2352452947ed87962a5a0e9c04113b23efc4e28583065e0c74192851d1f9a099c0e988ef0fda3f6446f8887041e0a6c2048f911185221e477832f064a10244618f9103de0a6a3f6c8ef036606c46a4832f064a15342a585491f02234c14d803b04f2231c47b88df11b6127c24c84a511ca11b4229843f08be221a0e9c9c5183a0cbc7df8325053e3f7c2a6854b1f263f740e987ec9fbf271460e832f1f7e0c9414f831d1f9a099c2c1851d1fb2074c0f68f931fba1fb60fd87ec9fbb28745068fdb881225020e9c32f036606c418e8fcd04ce074c00a4fd9836206cc1ee801503a615ca7ebc29b1f21346600c801f1229307618e832f1f9a099c7df81b3036235241978325035e03d414d8c1d041e3462325c43f0c953f563d887b71fa70aa43d44fd18eba37244c04fcd8b063f342cc4fcf853e08640f64fcd863a126430786329f97007400c890a9f9308043574fbf80823efc4ec4d6d809635b46e94fc788ba376a7e2c5470b553efe2a385831b8715ec24f83250c1a370a694cd29076a0f2c5354d29948e0efc52740418b060cbc0d8831d036601046948fbf1a92099c7d94fbf875a38d47df8fc387aa0f345274fbf91be0ecc46d4fbd9f7a0f341e98a4a9f7b238c1e288da9e1f0f541e98a829a5301041d689c51f7a3efc1ea83c1123e3f0454e8d29040e27dc4a882491e1e3e7c7cd4fc1840e12a424f8499094a27d453a85111e1e14cc74a4fbf9f7a271445f88ef11a214cc28882031d2a3c3a7dec041036206cc6a48fbd11b60f244724fbd836606c46a483ad138a0f341e08a471f7a34a61978325036606bc07a8d291b353ef652c832f064a0a7c4a4827b10093eee2048948808301044ea4fb9953a381c5274fb7808a25427dac5b10e493ece29380869f63291c78389f09f5f0424081891c9e0f012c7834fad825e34127d5c0550e91370e32385aa93f7080c7874041938a06c40d9804113f622fc46d8d4911a2080c7878d3b0e7a06cc0d88d4911a2080c2b349fb938a081c4fd89150ace040c00c82070e7a1d0c69d8da31e1e02044f8804b0092291c7808a0893f7271410381b1036635244fd890b0a2200742b3873d0e8634ec6d181d11b860b7c0c68193032a241c4818e61807a36524fdc20713f63c3c69d8e6093f706cc0d88d49040e395c00c81b1035e3cc40c6819313f5010602089c49cc7398c2a9854f1449398e56185571439376e025839e80833eac1038e571f56081c7318207003e143c1c286ef071236bc21c8fb102063cc4040818d008201245108ddb12dd01067d88f310326) (ReplayFast.packedGroup 6 0x1bc437a87510c1a23dc2a185b70bae174432c82e10c4a15d47d688d082d704ac47281f3075a0ec43ee88de800f277409581f3036206bc5c481cb0a523dac130803b0012005c0eb82df000e05ac7bf88e911ca231c28783c91b5210fc37a86931a5a379c46581810316063469c416b93b207fc4e0400793ba2e2429481f304c2075c16f86e91ed600fc01d8017001200dc0e5812b093e12946a38fbd1a3a11c400386cf02d625544a8893512be25247e186671b911b3e4d689a112ce26a44dd89b70a1e3c8c21f85b71b7905ae022816b152e293c48f898115423f0c07c818f1ba23f420b5c16b08c62adc53089930a1e3c8c333c6cf1bcd05ae0b58993117e24ca0b5c04508ae06bc48a8985131e25d44818fc31b9210f405986f9107a05ac3334915917e248c49789151f8637242db8664917f064c02280f901663a5c5298a5d1f863794601807e800f005c7bf88e5118e22fc46588c31bce04cc059804d000d2e260958b891199344e09588cc971304ac73d900f171201a453780611f3d2e260f9812b1cf6351c804900f13f2007454b8193008e127c2528d1d156e11c45c48d130ce201fc1d683bf0eb229ba689cd611ba6344c5374b89825639ec80780f71712403407c892304c6032a6a3c1b1093e12940d780651c961cac236818a8dff149c4fb83d5095206c424f8499094a06cc01e8ff9002a27d40328537132e064c2308e0d0dfe34b46a38398a01f08144df4ea9836636da73dcea91cf623a2332c6650bad3e7e8058f9f081240364aa8205127d402e2a9828f1b9540264d68205132d40162a98dca9f5b09842ca4ea99d52285c0fb89f89d5307fc10289ec91df10244774e7b91a607e44684b89836606bc14680ea932b0674053496b8a5209940ec464b9f363eb42048a8c83a70fac055412b83e6127c252812b031a068c0d08e7b171234740e984711d5240143ac8aa9132a27344ea896b1392279c029864aa00f182c2384b899cf62e246828ec58222045c0024b899cf604ac0f98b891d8a401604d8f809d8b3b1404a8f809d8b14741978325015600b4002872305460c3c1684e7b8256068402b805b00ba40145c4c1f31d8a39ec5c489bea00b37bc3068e691fba401417e8a7ca00b277c20482fd12c539a649b89a5081226ca095c12b036206bc4ca805903012e260188f6a8fbb14745c4412b825600bc019896b13921264252845313aa10fc0c887dc825704ac7c047db863a12642cc85970a4a18ca095c05d00b604ac3ed8e69137e39ee4e081f913b139a66f786c682571f6c0f985291ed604ac0ec4e1b88aa3c323c3c54f0b5d04ae132800500ae0c94197805b0532025c0f98e1b1cd237bc0958f93011a1e1a734c00500b63b1270dc00500ae017473d412b865e0c7409580ae8fb707cc70d811f02460014046805b1cd214a40ed82ef0fb539a60f9831d093235ec762851d0ae6183c28186330b291f6e70d811f0246001402e8119183a07cc24c84a50a5202c40ed8459000a010c0b0849f094a11bc4ea82df0fb625345238979123202cc74b47db92d61f6c4e44e1b983a05840f9849f0932129405780a7075a0fa41ef804300ae016c2378e6908a6400c80285291ed607641328e1b14a6261453787db152d386e29c81fd128a24445198a2d1c3625ca802c4a50932114c24f816108de401480390090fb627dc0fc8a96a01329bc0fc89f2a00f27c40fc8a52a00b26140fc896c9ed709847b55003894a1264229849f02c211bc5098a0d141225bc3edc461087e06443ed47578eae383a77fc52d1dfd40061399000848f152c12350018b62078a7ffc0191c2202cc32bc6570ce13ff601c8d8084d30cbc18e81b3018e032c01b82689ff7047c01680aa9ff306c40d98069002935d628d802b1aea073a7fbc29301e13ef61468fbc9feb07dc040484b982a153424f84a500d2212a32bc68701b605ac32b4ff383ee0f4c29c8f049fe3134c0dc4f9180c63e4207ac00901e93fbe28581ff0ac53ef60d981af00c203d278acfbd1e2a292a7f6ca31151a36c45084feb94ea3fa64d98a1d013a2a72513ca4503f6289a7f2ca3d03f628727ebcce106f13f3651b83c114593efe7d68f9a99d701a46754efb87a614441028efa9f5f10144954fad880a3e9e2018a749f3f27f41028aae9f3712a424f8499094a253c6a1840112993e1e0fd8941143a10145084f858902059c4d44ec5938a27640fe89c0912f225c5028207142d225e0fd81ff146d22164428897055a07845024e99835e1e3c254832f093e0c9424c84a5053e1e6c06c8945129e350c7c9840100d2253270ac9fb1f3e0aea6f7c5471b85371613c8def1b612a5600381448b0715446e5420f8aa6370a04ec19308c21ce204bc005138a242407d81031276015c46640058b0600141078c1d152a025c04e8f80812f160c0028f81041e307454a8097084534664fe8409127d3076293803307ca0e5254ac0051f0200bc00b8a95138a307448489c912d627ec3568d3d1c2a275260ec031137d2aa655489c8952b27641078005138a160c197831d064a14741f485730a8e15347c0829b00623e141338f9310aa0cbc192829b10e20c7419282b3070622024e8ce9913f521be491824913f1212e68e8fa68083010448a46cb8a9a37c2363c9d1139a10044ef46b187b63caa342c4a9093e126425289190492)))) (q (q (ReplayFast.packedGroup 6 0x102435b892b0dc215ec1cf8787123e117c4994667864a0cbc14c80050782010c04b800713ba12a424f8499094a020433885b10cce25144a08db11a8615ec343878712c51a1e6b689508ccf0f040028043012e001c04086710b620c94197829913ba10243338a3d0af61e1c5218d6d1465199e00383c113ba353c7ee857b0b5e398c6b68a1282db00140218097000e28dc491895500320e8404086710b6205b44d68065142e079e2a2872082db25544918005012e036c020806d02c201ac4ee83a108122abc2a980430a5227742bd8019000e0c7424c80810ce235846d38ab70257057c2c940db808200140218097000e27741978325035e35ec7e58657010219cc3388d3b1ac2079c0958273053201940f280db146e27e44918955135a3cec12480b30cb613d4412816d073d036e04b80050086001c7e580810ce21a1c6b08537073e199c49f890b132e02cc0b880da8ccf025c0038f0683cf29bc516868517b627ca095c005025601b411881e7012e001c33386cf1e0e3462367cdcb13b9199e002806d0462079c03280970086001c7e589dd0082195c04086711ac219cc69d8a3713f2248c4aa89ad0d5e3cec2048da714a614645578ab71cb22aca32bcd7b1f9a0e845378919079a291c7d98fc087430f041df8a968257001c04b806d024a1e8a020c097000a01b4003806900c604ac118804102521e8a020c06d000a01a40958231064a018c19782990086002400389dd0b0617dc0208a1713da281448683a1141117de1eb8b80808300140218041147a2abc4fe892b14b20e861e68f3480833f2c6bd80050086025c2fb86b71b4602041d08283108e195c02083cd10dd195e51b83cd145117de29f8db103c60a0c4a2412b864a0014031832f00d20a64021800713ba04ac2c185fb0bee28f45148a05128a28dc48883cd1d9d17de00385f70cae256c4aa89411c9a252232bc16b0ce2368c2d887430c4a1c9476e8aae8c4b285c50e8e07141117ee1eb8d3e8bef0eb469f8fc30ba31fb452943a192aa0f344a4412b80da0014034832500c60cbc14c8097025204ac1d08f0f110e2a1a1d0c06300ce01a402180070742248c4d689550d063ffa1d0c007008601a403380630bae06bc2e88f930f221eb41d087af0bee250449b895b11fe059c00c8dfa8bef05ac20286711f6a28722ebc94f134e2474508816b003202cc13b86568ba327742bd85290aa21424031806700d2010c00385d1128224dc47f8539003202046d1874305fa158c4b1850d0b7a257a2e8c069000e05ac33885b11a9e27020b5ce11121104ae002806300d2019c00389dd140a251451b8911133a28c429c801907a63b447088a3d1b4615ec2a8874307ea0bf45148a431b56394c51f4071942209dc4a7400793ba07cc00380711a26225c095820f000a01a40f980711a2604ac294820f000a00240ed82f1112e01842e8820712aa29bc294831d093210240b58aae8ba301c4689889703e604ac107800500c214a400481db05e20c7424c8a2d128a102451e816b8af618cc2c9412b825628dc10289ee8257081c10089f880e318342eb816b03e6083c002812b119a01c452181fb144a37bc2a685d08baf04ac0f9816b041e2334002806500ce017c6f78fe50bae102451681fb1419175e4a281fb128101c609581f302d6083c466800500e226740fd89991bde01a40308e6880e3175c192849f0a8e01c40b581f30a3a083c002800903b604ac466854d05e23b8c2a38fe5065e0c9414d854b093212942b5830708aa3d5c5138d290c7622122ebc16b03e6083c00280090a3a076c0958499094a3b8c6f782f108aa37c4786830b0ba2175c03182fd2005175e466800500d60f747c389c48ba30cbc1928061053e07aa107c03712d505ae095816b0a9a083c4688c150256232c24f84a50c1e183423888f311ee04ac472846303e623ec24f84991be2175c2e888e28baf0eb41ee83e311be236c0298da700561c6a107c12b02d615340f984a9093e1264252820f182a265c023860f0c1a11c44fb89ff1402064c2318df1075a175c1ee83e313ea3df44f845d793ee280c24f8499180a174627584e3115d083e0f98201041e14ec2bac32f064a38645fc8d1c8a77083c5228a3d182a26742a6851d06561294521884b0c1e14ec31d8a2d147e171c23285b70a3217ec2ba850882d73e2450289ef03ee235a003c9dd000e05ac2e885d7137e07dc4e045d783e60c7424c82610bae18cc2cc45d78a3a09840eb85e70b3117460f9854d1f7a1cac0f5828f0ba2175c3068963081229f22ebc60d158517460f98fbd0952127c395854d03d60a3c0f780091ed6019402186cb075a05ac28e8325093212942fa80710ba2350c54e89fd136629d40c98dd3003a1c0c33d807f01ee03e4754892a8ba315340f981ef00ca010c39585d10c7617dc4de853b0bea2a046d386fd0a9a0cac252860f0b8e280c56385090a3215d427d45d1893e129423785d70ba229ac23188b28baf24dc20489a48ba31194459416b825607cc0b58fbd11861cac46f8def11dd05ae095816b1196234c30682fd11ed05ae0b5860d033e127c25281af1a360614033846c82d704ac47281f3063a126419584a5118e05ac2e888d10c1e0bdc479845508820b8444845d1807e3daa0b5c12b11b6183c0b5812b11ca231c21f802911a6147447985171b5e) (q (ReplayFast.packedGroup 6 0x2974530847714b104b60048407006e00d4208806d000e277433a812d019608fc36786731b4634ec3a18bdb1c0e33dc4b685350eba15a2367c081008a24ea33ac1af0df219ec0408085008a011c0c68d9f126d195e0a081d08ad327f450089ff08ef15ec2de85251af1101e0d780f7021203fc6bf89448743060c00483a101ee042407f8d24874301040c1803502da001c1d08081010a01247ef896e874301040c18037006a00e40b680c5000e368c3a183a1080e01247f944079b461d0c3398d0d000e2774504862512de15ec2a8875d19ee288429a8525144a16f428443a193e227b40f2c50f04f9060e0628ff902da010400381b3019a360411f80f703062f6c3568da3010201244e041839b0203dc4ee81b3019a09947fc800713de27b402480810ce216c439281831d0905b60628041000e27740d98017003a05b47fc8109019a08fc13289ed0ad21cfc0c1c1e504e63e4206dc9f112ea14a413282ef03b90316020806d13ba036c1d080c5002e007c00e801b0cae101c20881b3019a09940c189f0880f001c4ee81b30d9e033413289f112da149c1cc844f13ee1bfc4ff84771ade1c9a062c1b3018a101c07b80c6880f19d4062800713ba06cc37e804b010219cc69d80cd080e08fc5ed86ce880f001c02580810ce216c43398d3b1a1a27742bd80bd093212940d980cd047e09945ed840708ee27c42a985270732164c37f85ef08a91bf600389dd0366299c6c08115019a253411f8265008a27cc04086a917b519d60628007021219d433980810096273233ac109017a001c4ee84a9093e126425281b31a1a34ec33a89c9019a08fc1328bdb080e27d233ac41100da27740c1c3ef1c6503164ee857b0cea00dc01a8009000e08fc06281831a762f6c4df41838e3606c40d786730dfa020404180fd031a273429b839f08ba34140c18935031e24da38dc1b3035e012c0248045141a253414b80ea8ceb00dc01a8039017a001c0d780cb01ee19d43398081010a012c023818d1b3e269233ac00713ba34ec33a897513e214440e8859705c2149452e46759a1a101c4bc86ef14d5101e2878007034e012c29b80810ce2368c6b08743073e1d4430c861b0cb10e8600389dd036628b402583a102da02043398da31a761d0c20380cd1f32364a203c00713ba08fc1328bdb13dd05b60d9816c8743012c0d980f70742005c06343a181ee06cc06380f70a6e22e405e8007034e00e401b8a2913de032c11f8bdb0d4e1ab46b08d3d073e132420b8ef081b7010406d80f7074228b451e804b1b02005c29b88b9017a001c0d38039006e28a44f78401019608fc5ed86a70d5a358469e839f080e3bc21d0c0f70952127c24c84a501fa04241d086751a8636040048d048ceb14dc00386751b02032c00b8039006e08fc4f885110ea519d629b804b017a001c0d381af003e381c39e873b1a1a35841cf84071b023bc40048d7f116d0e860038a751b023ff40658017006e291c11f89f31c0e35045ed40db8082001c0d881af01b619d41d08a750a661c6c70387431b4602040428043008e06340c089a48e37001c4ee81b10366291c01c80150cae010c78243a1800e27740d9804b0a6e020433986711b46343469d8d610e860e7c38d87ed07422f6c412c23f01991d4626485370ea11fb645e84c90a6e02f400381a7007229643a8c50f1d863ba238dc00713ba10242008e071e0e1b3c01c80371f611b3e0d981e5018e033408a868784ca301233ac9dd036206cc00b801d0742195c20481e50ccf018400a46578952127c24c84a5036605ac4fa43a1836605ac4fe41e5836605ac49f416d802e05b2095c1151a09036e020832f064a0a6c06d8a2d147a1024095894482db00744f7816b84ca0332095c1af1e06045407840db81b601044ef8049000e06cc6d88dc50d6e08fc6d18081002e033206dc041000e27740d98a0d1e0e27b413280370199010600389dd000a025c021804101b6018402f816b02da0794095890d141a266400c8537010219c46b08e0d142504ae003800501b601840b589dd008205b40f2805f074200644888919025624ac7d5850d0c1624ba1d0c00500be010c04b8007010219c42d88e85074209e4516899d013a28ca1d0c005000e018402f8fea83cb00140218097146e248c50b8aaf00323f9a0b5c04113ba05ac0b6c657074205b4537416b81b627742bd800500be01840208043012e001c0b581e5123228344d28019010219c42d88e8505fa09cc3c38a7c83cb001c04b80050086010406d806100be27742bd816b121227742bd80070032020433885b11ac207944cc8e8504e61e1c4dd8d6d1351079629b89dd0af6369c7068a131d0a09cc3c38aa482d729bc4918a17135a00642a282fd01022adc33890010f0d04ae483890d05fa24ca06dc04101b604ac0b58a6e82bf057c24f83250c8d05ae48c894d02d605b61d683cd1a7e291a0b5c007152104ae06d8041000a010c04b800702da0f0429b866700ca05ac00c80810ce219d46b086c9025624dc70689508257001403289dd0a52002404b8007081204ac4ce89b30af6154c2d7827303ca076411f82ba825714dc02181df13ba14a418e84991b4e38347318a9d154a15ec095416b8a6e0f0400388ff120e05ac3388d611c1a247a333c5370782001402189dd065e0c9414c86670032244447f890d0e4a) (ReplayFast.packedGroup 6 0x3efa06dc005008201b42a580630252001404b800713ba08946e18e98818b010c5338ff900ce018c2eb40c18082030400c801b018a3f2c7718902818b030400e89bf13ba005c0d9816a8183012c00b8041000e27740d980db02be03040438d81022a033407b823f04ca34646ba83848183057c1cd89c5002e001c060864b036206cc33340c180960cbc19281af0536031407880f7010219c42d880c0818b0e6c7cd8fbf018a28420afc9dd008214742bd815f0b25069e08486ce82bf01044ee854702bd036e00289dd0082005c06d818300be018428e85470af614240258007012e02043388d610b6216bc2d582731e7a26646d385fd1449060e2a3857b065e0c946ae851d0a8e15ec284832b094a060c2e385df0bb63c746bd8594830714742a38dd681b7012c0038097010219c42d88673000a271402084a9093e1264252818301b601940d384f50a7a24ac6a189b31e7602cc32d81331bd9069e02580810ce235841cf81a71366118454e41a7881224dc23089508307012c04b80810ce235842d8800500c2017c0c1839f034e36c44cc84611425069e002806100be3fa20c1c53d0a8a287206dc39b1fba3e4c79e40c193be36c44e0408787c62e0200bc009000a00e40438a29124e00240028087006e27bc02089dd0306021c0608a2d0012001401c8a29006e27bc28d803512e6005c020800713ba036c5028a310092069c51e8ed1128a341407b80810ce634347918a32834f152c6e140c180120014043803713de2774020851d030605b451e80c11e5d060e10c8d1d0a75021e0048041065e0c940c1854d034e021c7e743859f762962043c009000a021c0d38385035e35fa1c2c1150d8d069e02081830a9a370c4ee41838306021c4ee80410a3a05b40048a0d143a03047ed4183810e002400280390082001c4ee81df009234a46f780c11f26060c33885b11b62078c2a28a748307005c04080fd127505b62bd85470b26057e2bd831d0932057c2d540c58092077c07e80810ce216c46d88fa71fd9021e00480050082277404380db0092152c01b80350072005c00489dd0a3a001c43980c502da25b44be8109010235d4338823f0b6236c46f0898a82db00e44398049006e005c00389dd030619cc3388d0d0b6236c40d3810902da3c8c4fb8a9d1aea094e11f8de082db00dc00389dd09ea146c0f189fd04e605b20d3cc051dde2a0a0c1c0811c1e0424541416d8a3a0c7424c857b0b5a057c2c940c590e6012400389dd12ea27c45258a4f018a04247078dfb1e4219c452c8a5d0b6215ec28485bd14c2150c3908ecd129104ae0ca87d6810f01040958086825b1e240a0877682571294004854b13ba127c10c8c151b8615d47d24087810e01040048005006e00d401c8017000e2774504896f13da146c06d8a1102123f843398d0d1b52284a06dc54b001206c424f84a5035e0f7438e8df1062218340c08470818b06545274087801237e4020c9dd0082021c1d68e331f86021c02089dd075a38cc2e8408793b201044ee81b3018a04b40438017003e007400d80db019a094c3434087825a031402089dd02da060c0d3812b030627740038ff91f2a00e401a8037129228a44ba89f1008a03f45278081032a19cc7908d3b010e29720d3c041018a04b40b68183000e069c7fc8039006a00dc514847701ee03f46828948834f0104062812d02da060c00389dd036206cc0d38d4904a630145468a311422144420341a794120e840248a29129203f40d3808084a7149c77941a794523e4c2b4418393ba02f400381a703660024021806900c603346c0865704ca03dc2fb89f1010222ec5048253129105b60628041000e2774197832503660e140c1816d0012010c03182990b06360406680f7047e09940408d7513de19e42b44657946219d4508416d830604b4062804113ba05b4095c12b1422012432b412b865e0c942c1812b0531195e29c86568ceb253c07e8f8f0e49195e00389dd065e0c942c18ecd053105b60c1850f070a04b4020800702da28140248f81006a19d44b9416d87423e4c0b680450ad2189607e80808ad319c46d185b10e863a14312416d928205b4203c0490e910e8603680d11a0a05b407b81150a6628440248f14830704b4062804100d23fe401a83a101ee271407e81831a0a24d20c1c40701ee3fe401b80690a1e001c07e816d030614cc39e87431b4a34ec6d1843f0ad2020c6828fb6880f3fe401b803500d23e5432b84068d9f03f44a7465781ee001c065823f0cae011407e86759ca228ca32bc93f1daa2542203c97301fa24d21d0c041018a3fe401b803500d2143c00389dd0cae0e844b68e07131615ec7ca8935008a35d411f87da8743001c0628ff9008200d401b850f0cae04b41d086731a1a34ec3ae86ef080e001c4ee89f71542021e5ed8525047e021a203c3851f710e867fc8035006e143c32b80690102021402281951f6e3e540c1ce0702db12a424f8499094a350c0958a8c825b0104003816d0306002401c8035006e0e84203812d1f2a11dc28785670caf00240d7873d0e86343469d8da3071202040428047031a15a46cf89668ad3195c7ce4477835e27c44ba851114b214cc2b187431b46021403e818d1f4104b60048039080e00dc01a800713ba04b44f889751292144402280810ce6368c69d874303a2158c17085350a66))) (q (q (ReplayFast.packedGroup 6 0x64456c425b84b60cd246fc0d71725236e0e2805f19c9235e6088b85050630c2469c02d014d1a8e266836505ca05c435148d180ae3872466c059030d232e02d81ee918f003c06348c3875a159245fcd9f1d3922f623e8cf49177059418048b986760d64327837b0dca1da40a448b789a6354a457c00903d1225e70c8d1103d20194239489186a60de2314c33b0c511dde1a684468c7b133c31e4773864609ba388c49508dd0526267871082871ddc3b940038292000c0a1488786ae1df2351c6a3036d22167b68d231fe108e63118239066905de0bb8e4290e7015c055486f86e2034472e482786c206e20d8c1b105b633c2074c0e9104d214e06881dc8ccb16dc332484b99ca02dc3d7483d885a0c72362c4fd0d89209e0738014904b052c00a46658cca175a3fcc2db00291fb611d82a28fb700e41f847d7806e3ac20dac17103691ee67eb8d528f5f0714672805f01dd1eb6670837484ab0d2c17382548f4300e41cc479189be0dc419581c519ca180c02f8e268f1f016c0f4477d81aa13440dc477b86561e1c06747798b5214223bbc6ed06f11d7601b8ea28eb305c426681b68b1702fc2c5475386c235523a8c2011e751c960138f2084bb082c12e47218c2e312a0b5c3b302d5036e01380da818b0f54062412b879604aa38ec5391fdd1c6e01187f88e17080c79a46ff8792394237ec5371d851bce1e28db48dd3013c76746cf87921bca365c52b07210cbe1b4832e8d8f14cc73545198a1a3e2a00bc519002d1a1e1588fd280fb006c03e468580323cc2341c3d51d0519fe2908ed880a7014c755467982363a2233ac0491de919ae0158d0a8ccf00a46d4465f8276061a30dc0391b6d18660278dc6826b06ac09a45798c3615e22ddc6190b75195e0d6867e816b06b405a42e586be0b92182c34d0609192e0308ef6818301740604215842a1b2a2fbc0551e7912d629686e8867f12d419f45df879637222ebc0290eb911a62a884688ba3067c7b445c7897633fa2dec1fd1a9d16be0298da68aeb0da43ba4569835e1c2a0c1c5290305023e295808e8a7b00fc752453b844e197a255c3e71c8d12a60348758894b0dac3358e230c8d12461b287710ed2124224fc3691ee912462698491036e17d40b0847089331364277449186ca18f2172c4cb05c911de0b28cd688cf248448f84aa880f119c0db43a183723cfc086439f8166008454a4385899a059c0db432f85960e0a195c4df06e2191a18ec4b309210c562f68d20860b179c318430388be2dd2144c4d10c8e190c1a8859f0e2606e212bc6011ba907761b88e0083670d4c1ba41a78062087c7b54183806e09940ee416d8a4a3ea20b5c01f0a1e1d2c29b850f1b26007c39e873b1a1a35841c4847d1bb5057e18283150605051600e85110e95036e22082e1028903360248e84818b143c37b8dc881830f7c7fd40939a1a34ec716408f807a39e2046c3e71bed022e015851b071101c602c8137033a061a020c5510b55005e17081d0800f143c1e48748800b005c4668005000e015c76240078082023402e808f13ba023402e800714d625445278c1d08062a0a003c9dd000a0104046805b0116016402e8007183a024a003c49f094a11bc192832f0532001c0608a6700e2269c2308852818327741db83cf129a29bc6f7840514e9024e4e4808f93aa0ec44e64041800a033400381b10366010400a408d819a3e02020c32f093e0c9425281af00ba023402d80590116022414c846f10a2209c0474005819a01046c08004808301040668007093e129402e805b0126024402b805908de0314192832f053206bc3cd87790f1e1e840b3808f82d62672020c00713ba0cbc24f8325094a036c002809700ba016c02b8059053211bc02080c1011e28dc516899d1466057c23087b8811f001c06d8005012e0c9402d832f00ae0a64060804100ba127c252805908de27740d7868302be05ac3cf808f0ef905ae4cc8277126d057e5548c1d00e20ee41e78a6a8183017424f84a500b211bc0d787ad0f361ebc3c8808f1f0a1dea020c0db000a017424f84a500b211bc192805b065e015c14c8097000e27746f780411f260304113879a8083017402040c1800a017402b832500b60cbc14c80971f2603043d687af073a1a12094c3110151036e6c080cd801200b4002407180e228c2060c097065e0c743d2879b044e099a021c02b0a36073a020ca2d147a015c797401793ba005c0608043008234a40438f96818b360404b404380820304021800500ce152c1d6849f094a183423883a28087005c06083ad0082033406280431a65033607b8d80818b03041d689dd1c6601040628ec710e503164ee80171ff201041978325053204a406083ad13ba38cc00b8ff9138a001c0d980cd047e27241e58a131b8a2a72060c9c5002e2774020832f064a03140608ff907ba3b1c14c85831f26220a062c0c5018303044e640c5802e06cc0d88015018a01044ee8289002e3fe44e28007065e0c940218063053204a406d8225041d04a62a58dca81b7069c06d81b313fa29644128d7481b706cc4128dc513da35d450440c58182271400b89dd008214740038005012e03140948ff900c6095c06d8d7b1bc23f647d788fe8253001c00b89c50182001404b80c500862774020851d1232006404086710b6204a40308a0d1b6205b453a41298306) (ReplayFast.packedGroup 6 0x7cc10e8a1d0ab6271c4fe87431b46007c4dd81090e7a34346d78049086e27cc6e6843b0886175c4e0874f019a09d46d885bd09f20ffc0b185870daa174c16a830105fa065c34a80b5026a196a180ca1d019a07cc10e89c700920d6c3a18da3086e007c4dd82d505620c9c30e88bb060205840b4830d106e3ccc44e41638d32195c0cb81630cb50ffe1ff857893fb27cc0f9827c9267143c310861d05e214b42f984390712341c13e455b843a271c0248a1d0a7208940f98db11266288454781090ab60bc41778ac1131a143400d895d8ac637fc4dd455b809236c42de895d0a5e188c2538333093a125c2ad8ac50b8629dc72b89c1010a24b40c18abd0e3a1cec6b089b302d226d402f8a248ab701246d885bd12ba27f42fa82fd0ab626d40318a25125a395c4e04a258092060c05b8abd1a921c7409b8743131a368c00d80809443289450e493383e6287429c85bd009236c4499873b0e86368c4e08a21144b03341398d8e94433584297895d125a3bcc08a80b7153e29dc6ec8e0d00be26d2499c1f3009236c44fe852f143a089431184a70666127424b89330a9e170c53b8a9f0e4e182c560493393fa28842a88932944327f42fd855a926727f406682730c3e24ca50ec22513b5246631186211231198e01b825f035b044c6c341ab835606b43314019803204140404a178a72394a506c6230c3a2832509c6231423187c0204a0f94da294454f855113f928361308594886f0f3421b4a0987962a62502ca0514a20f145424a0587920f3c5264a0394060ecc1de8a50940729b41e48a48940315442da49ff8a9e16d24fec6230c4214bc28449f9957a381c52b49f78a6e14e450749f59386271c2de893c93e7143c2868a5e8b6715140fa86190b66010a4f8c24b039d1d163a285bc93df013c0fe827713b127b62878a7893bf148c110826103ad27761778d9693b314e46b9444791fe08140ff8bfe869b0d3425d844693ab0dac32349cd89b20da40e249c982ca1a5c6a94951849608044a845d585e2175222dc059005e116a4e2c0f70845270600c81fb1c051f5e11087d6937f00747fa49bd8326118424449bb809207ec04047d784be1f5a4dbc45d136715146be49ad9a3e0a62456c4d51159106e20e841b0f7526a621e8e3e920f004448349a790be1f3403b87a2907312e441c44e782ca0d7427349a58972338a4d0c36f0c8926762a583a2933315ac1f5499781b21c4a4c9c0611ef5051610281448de707f43794591869e16420dac35d036905261b18148931f12e424c4017804e005a197c347065d11a6033846882df01540b7498b83fe3cda330c0550cc1261602f8e8085b700ac776414b82960b6a4c0c52b07310e161ab8384904f034c413497d8ab214224bcce4b08d925d627e83a88027004c00680c891ef0d6439040b981720cd240dcae7185a07fc6084435867623da16dc43505b51f1640d84830f8913ce279846c85f714a417d42db85b63ada1bdc35706f525ce29e845305ea11424b7ccbd19a20f04595496d8a4e0e423d0c5270f4120960178825015925ae02e80310155256e34e81b689cf131c27381b690db00c4439484f909e21b40fc8205160921b657f81ff18f9213e6428b2f03ee323a3cec32906360bda3ccc7990f391fe63b88d528f571fe419a47a784f609dc60f479d8f561e9c3ce88488f5721b442782b50f551e664ad879892cf131c1ab81b989d21a740dc4963816e00b4064495f83fa17da3cec2a705561e723cdcbef161e063c5e347998f321e94159879a92b70adc15882b9108d25560078e7e8f330aa415687988f4f0abc15387a68bbb0044004815c8bb317742ec4915897a24524a7c1af129e07224a8c0830d52073a4a7c13b066903ae07588f2929b0dc41508186891f123c16e46d386a61b4a371c05f1ad2062a076c0570dc603b24a4cebd03b614a431849458c1a357a429c00b10a525060d081c48b8b029c46640eb8026004407545918b22178c318413b82760b762e282dc92130b541ae8908927f336c172433f86760cfc49dccef1ac51db60b8876c8c830d7c320476f8ede248a49bcf4d1eca18c249ac3490ec918ae19d862a8b8715542e1467d84660cf433e48bb85aa22ea499c0f30ab524be1a78fe292570d3c19a46c384ce15ec35fc5290b25123e009801101dd0a1614286c30d7e123c33e414386b2050a17fc2d505fd17a622984550bd20e52442c7710ed22212320c4cb0c81249e05c826c8ecb12f43b24923882e103a490c425168d247e06782931cbd24761b38f609233152c28449158bca18ba3b6c35f0bf21db4172491186ca1df2486c52303b5242e291826a8da733e43698374910b0d94442475986ba1d623c9c03f0f2524260b884cd0602333c0db40a7801a004405345d98bd214222eac0371d7913de2ec84f70ba91de62d38778920f00240ab463f801e00240644143828618fa2cac5290b2919062fc864092070a7c717829891ff2bc457281f915c5214e00480ee8dc7002c053469f82c2214a34bc69f0d2e065a1ffc6e307fd23ee1ac837a91ef0d64327837a91e7017c0c048ef8e1a103a474c4a3092e114a472c41711c9101e21684cd080d239606b810a918f234c01688c685cf0b9c63f8bd716210b9e47281ff040a31ea12dc34b05ce096a472cafd03f22c0a2d6c5530b5907a600781e891c7)) (q (ReplayFast.packedGroup 6 0x18742d6819704ea295417e88eb09f20e6c1f680ad016a125c30e84a308a22ad421e85df114e1bc437a8d611a5a374c4de8ab9135e392c50c81fb1472283455d8627155909d629b82fd09f202b405a827511ba07fc1038a0b145615045068a5b14ae1b1c39d8d611ba638345318e4b134509d605a86210c3a09d42d6c52d1e320bc447485f284eb13e417e85370a1e02b405a82750a52283401d85d311ea16b446445d3840e0314520427589f2128c24b8451032e0bf41cd83ed0a6e02b413a85d311ea081c52045d38886187421e88a70c4e031447e444391da081c51d427589f214dc17e8275157e0314476427589f2128c24b8451032e0bf41cd83ed0ba609d422188f484eb02b413a45d389f2128c24b8451032e0e6c1f680ad0a82174c13a88f48ba7174c56083f9081224c432589608ba714dc06242fd8162065c17e89da8b0f00c40ce8d5882b702d401d82ef02b614a418a8f4485fb27cc29b84f9015a0bf46dc8e0c85fb174c30984a3092e114401884f9015a02d4311861f0cae0bf44cd81fd0b0e267c091815b12d21bbc686873d0d8e340c4da42fd806202d419883270c3e3a7408c8123053203cc34a82fd12851a560fe89c68caf268c5058e9d03fa048c51546139c56174e0cb86108b97016c74e81190246240c3c74587933e28344d844f989f2065c1cd8a99154e14dc3058aa30946125c2288a511532143c0568aab0b0e260c2d6c6f70bad161e05680b50c3a00ec1778f450a522a6c31388a907da0c540ad457990c2216c2e7885682b700c417781a3014f029c0ad455b801a00240c3453b815a157a27cc197153214ec27c8a9e8a83188c30f828f0b5913e62a080ad0c46187c07985ab04e6154c2ad873b09f2282c287855e89f3150405687330abe143c28584f88ab702b46b085af0b6202d450a895f019a239c01889ab146a048c74e453b8736065c29d403b80763b8229dc5f5015a187c555863b11560fb4058861088eb048c057444383fe288a1e1c59315350cb65608f191319065e0cb85230c46188419643af93123c6455f41d594ca2aac6e48ac8832f108c05a85231be6278419883af023602d42918df3064e065c2a6829b03aa02b41e143ff8b4a22aa1e1c9c7138609e44c9885103f6270a1d7c0b50a4637cc4f084091279075629181d5075e02d401883e90a76243418a830b015d0c56198831f06290ebe30785230c4618841d788f90a9214221d7c8f511ba148c1cd80ad0c46188424e8497094617d422888e708da10f422f88a3065b15ac28441d58c4618742c94197816a3c9a056c0ad032e273c46783bf13ad02b60cb80b5006202b4486879303aa280c5384315823e048c13641d5832e02d40568793006224340ea83b313b507565018a54815b065c05683ad078502b60cb83ad016a0cc418f830b015e047c09189cf015a0ecc4e5853d183a09b2056c197015a015c02d8059061602d41d680af023e048c4e78331063e07544d7853b04da30744d183b1135507564e786230c42075450c89430a4614242a382fd8812287a0eac6230c4207544ab85230a12152417e896483ab273c311862113b6148c284854708122782056c3ad016a00c40558331094e02b418a8ffb023202ea056c0b500620eb405680ab065a128c00a83ff062a3fec0ea8825034204f218ac3ad016a00c40568197092e128c1d78793062a3bf21ffc197075a048c1e1cd3f075f0ffc1e18a6d075e2a121e1c3c3076229a21ffca49149a0edc5284197875a02d40cb844312d60ffc23a81231a7e281223ac3ad032e110c05a803100ba02b44b58331094e11d40608119017600540ea814b1c15075605a8331063e07540ed852904d911d61ff8a05075a065c22180b5006201740568497094614bc3c9847502a602c422a43ff86b6276a0cbc55b06b60ffc0cb8a548ab70ffc1d683d51a7e294227cca57141a28aa221c3ff032e23721ffc3ff079a110c1d683c9078a239c31086230a12154418b80b5006225ac0ec823f01ee2a1454f81190246254c51a8a1503fa013c6e2444387fe0f241e683ad1d720174473443b816a0cc4253831f12d603040568123017609b400a814b03a90ffe1ad83ad141223ac02e8eb9016a0d6c50488eb075a0174018896b062e076c50c839f15120f0c54c439f85be02b40c68331094e046408f8957124a02ec0278015104a04c44c3839f087e2a621adc52312310d0e2ac806907e20e9a18bc6230c4225f2180cd0d0bbe2a6a17ac45104eb10f445240b5841602d209ac2f5030502d64e18223119e02d42d8873b0d66343450e821d03e606ac13a89f3026909d6310861d05e214b42f9843905b209d451542d98a1e0f346e6427594a20f5439941ab8ace065e1d68d3e826b14e42b040b58092287410e81f3016a0f541e683c1146a36c450740b5943a08740f989c7016a065c09a8732832f007c49940b5943a156c4fe8135016a278a09ac04903e6087450e855b138e1d0c6d189c10e7635846d885bd019a09cc52d894b122e02dc09a82fd1346017c0b18a491366376422e80f700e6020400d897682c7188c30f8a00826b296c311861f13fe298a05ac04903e6087450e855b138e27f43a18da313821cf4686874113e6033413a85bd0a720d6c309801f1b9a175c21b8daf137606ac15882ab016a13ec16c85cb0b9a058c1a18316816b) (ReplayFast.packedGroup 6 0xd6c0008a39147607fc2948317140d001e196835b0002081c3098aac800301040b5800106b6292430983f314e500060b589cf03aa0bd4000861311d9000600086130c46284455e4001808202b405a800114ae083c2948a0d03a6245c18b8a2b047e282c0fe810704f21cfa000c533008202b405a850f0abe1cf468683f5000e1bbc00086571e3213e2003c0b5094e127424b84a308cd000605685330082143c2af873d1a1a0fd401880b51b5e0004136820f0a52283418b8913000e243a136c92904da10144ac42f583aa010405a8aad14aa083c1fa892483ab07544e5426d8222360a0eac3f30081056e1f98a548083056c4e9804102d602b4311862103aa292453885130a463b8c1d7897b14f6175c37885090a62151c2a48a7714fe15dc2db865883ab0d6c4ed815b82d607540ad8a491426296a0adc1d513a609b40ad42a380b226520adc15b0546284c47842a387be38dc4f0415b8082142c0b580ad11c2056c686873d0abe14d44fb8e2b14fd09b62ae816b015a01b413683af14f6125c2518a6d07da0bd2136c1d5016a0ebc5098ac10e56287c29c80c5153d07660ff804913b107564e981d9065a09b42998041015a02d417e873d0e7634342d889c7075e0c7c0ea88dd11ea0fe42eb88c1054623220eac3af1a1a010405680b503aa19d45058a2307f2175c48789710547097c4ee41d58082167c15183af015a02d418a832703fe075406643279416250c1fc80631b9e243a151c331064e09cc15180cd14160fe4331890e862b288c18a843b84e603321d7c0b50c4218742d6431594be25841fc80631b9e24c20eacd0d0c3a187c2e481d50c4e169443542fd8082142c29d426d808205ac05680b5092e128c1368a49145e29b4363873d1a1a1d3c1fc86ef123625ec12f8f191b2e25cc53d82df087a13dc2c6887a84db02d417e89c683b3274c0208585016a0cb4136803100ba0f7c4b58119062a10ec4ba81d884db274c19685330082142c056826d11ba081c2b1873b0b620e7c18f8a0a873f09e4066431f816a1caa136c9d3065a14cc020850b015a02d41fc826d1182175447a86f7015a02d44738daf00021d2439588d484db02b41fc82a50a66161405a82071c0e1cf4686826d0baa278c06289d684db02b405a8331063e09b425a89310bae24141778f44865b05ac4e7415b82d629240568497094602c453d85d712f611440ad404182d601043098a72808302b405a86230c420d6c0208a55155a083c2948a0d124a0c5c2848a39004a28642988551156209e413a88eb006201741ef896b073e076a13ac1fb0206012476589ba8083188c30f8041016a09d45068a57157a14cc17e88ed003e0cb452b80ad016a2a6c1998abf1e3238844c443339caa36ba196ca0d016a0bf447681ff0e56286a17ec3df024625aa13ac27505fa0c5c2948d1f07be110a17ec9c703fa270a13ac275015a02d4198832714ae296c5158529062e282c14d82790e8e214402483df11b909d605680b50c46129c199849d092e09d44fc8e07041e14a449683170b86009450f8ac51266146456042758e7a343405680b504ea2af4107892d004a2a7c3778daf065909d639e8d0d015a02d4299885f07be184c05a8a9b11da1bbc06283ae83a7188c30e859482d7074c0b589d283a7188c30f84591f8a0bf405a83f307ea074c556820f1249074e2a0845905fa0fd405a81d304ea083c2bc427588b2150417e83f504e9150617e83f307ea283449486630b0d09d613a81d3080614dc05680b512b215044a38553040e23147158f1b12ca24e473685ae83a709d40b5839b016a1aec2da80370b96281c10381d311a9172e01b827502d60e6c05a81ff03fa23640e9c0570222074a2dac91303fa243a2a0c957128e07f44a1445988020bf430983f315790bf60b58a4d05fa116452a85230c4618842a3850888b305ac5268275016a127419384010806296c4a586bb141607fc0fe88dd145600c4398811712823fda1e1c5b514b509d605680b510be172c13a816b0a46293431186210a12151c17ec40114b509d613a83f307860bf40b580b50c1e04fc24b84a308b22a4c2228862878705ac1cd80ad016a0fac42f427582d6188c30e82750d7e2a2a13ac2fd027e05ac1cd80ad016a188c31088e90a8214b41e1843f04ea216a1e1c6230c3a0f0a233ca9b041e119a2a0c2fd027e23a40b5839b015a02d41fa8657088a216c1f586130ba50bf605a84970946150478c845105f9195e05a8abf041e24c217ec2fd0a8205ac05a8f1915262a1421e88628c27188c30e86be85fb1504311861d07e60bf429185930ba7148c31186210a12151c2008abc86030204180867285fb0fcc17e45cb82d60e6c1f54587880625622bcc40312010bf605a8f1902d60e6c056861d00760bbc29482fd157d15060b5897f016a0fcc1fa84f99312083c48242fd87d615e213ac9990a1105ae05a86210c3a16b40b541978b4a21a20b5c2fd0a6e09d427c8197073602b405a84970c3a128c22889f302d6297c2b2873b0b62358470689a30a8211044bb858707da0bbc2bc45418946125c22880ad016a216c1f6803106620c9c2e58e9d0232048c4fa416b85fa09d427c816b0946125c2288537015a150421e843f11ea26442c38d5b13721cec6b08e0c8a83128c24b845104ea02d443142fd832e276a13ac0b50c42))))) (q (q (q (ReplayFast.packedGroup 6 0x72e2888dc082b714440fa8e5b017b16c476085bd1725008e2a281f508062e4c0118c6b0a221bf4487873b1d822d42011c1f508062e4c02b802316a200b476081110d4e0b6c621822f1d1d008e0fa840118ea151402a82a5039602f41fa824918860f9c01186a70b62078c1398e7302b5008e011846718e208bc44e45b38a8a07d408f811916a22e4c12480230c3216cc3598c431a7612ac5ed8c6a92a310042048c5902322e4a4a5cdf7128e016411780aa928f07d41178c6310bb11cc062885c9287017404683db18d602a42888749034201445f44941821224f634c8d77118924e608a80ca926714cc08483d31df2158c023874317d2368c4608085178624c60ca8c6290f307cc10f820d04ca30cc6108da110f22e4a138cc6303e615741d68c4304e2313c1f58123125a308471c8c7508122e4c146878e925b14dc0f981f9181a00c40d380b11d3a31c463b8be9087a3a7c0c88bc307f20bbc5a8825f1d3509c61ef8c5904e230840fc8c0d034e24ae1f98c7084e338e42ac8c7504e210162028b929253045c492c229123714dc4f68e210e762f0c6b082a31c1a2fa248cc05f00c6031248bc19503262f0c4608be88a3f147c28e862e9227007c1e58dfc921f080c4e84905809227023adc5330eb51d4e2638752918b012446242a3805e0a8a0eac21703a91b4e1ef8e3682df07d40b742ff866e1b4a12dc33705fd0006000825a84ab000412a475180461d4212ec00104b90dae1b582a088a710cc22948d78c3a24aa315c4b70c551db616a876c8b93172446b8b9104f22e0a481c4bb1b0924060b48bdc91d723ac5a6824d849a2d0c1258b4491ff131c6a948fd96662ff40c78bd88377169406c81ba904f131c41348f9883e16721a2c1fd16010d0e1a28342888f111c47f8c1b03ee301a47bc4b919fd23d625c8431200e338a478c5f919d923b60628c4718c611945f048eb849a30241248c2e849b09441268c008b0f161c60b48e98a963822473c0bf10012386481800f801e00240634177801e00240bb48dd86da1dd22d4c6010b52268246ac36d11a916d619d85b482ef13640bb80e10385236626b89d488ab115473084508ad313642b447218b4a1c8245cc2b11171235626c877519ce071234bc4bb09dd06de34b81b691a7265c6a848cf90b221a432788668123026c0488014919318cc24982570c8d23160fd8db084ff143c02481ff04fe10da460c0b7006a339a45dc34f125e1644687858f0a11229e2a78d4d1a1d22762a38df090f3013c6d845e182da15ec2f0859a90d7009c2b18da50e7a050474940418a3610fc0204625808a1892430c063074909062de8d770481216e62c8b9301fe2bda42bc4d51c891dae3b58f5490a3131c4ad84e48b9b145c02181d10b9a162241bc553051e07aa412c1151b0d206e2958636835b098c0d647db8092262c34c47ad89b6180c32147a7823221ca3abc05d1c810826104872a8e9f042478547478eae3c8a1a2c747068a2baa3a3c3cb077e30da39fc03307251bde00e80470105024e09b819d005e024a363cf4f08dd1afe2a6821b11951a7602583bf1c791a6602489be8d2b048c33ac2290155195e289802b04963e0a1ffc3ff110503ee07d86238406092470a4621801a3672309c81b0c262bc40fd8c1a8c27081c0fe8ae48bab1ca43b48148853f08d4160829e86f30cdc1bc45d389ae190a2e5c40118b1172606885c88507308463a8283172517263d388d68a5b14b460744a3840207d41018b06870b194447b43318f5a0e12072c0e506610afe15f84a28b87039472f45b599c23e32203c171080d102e1ce840a8b5f105427445ad86e20a822cac5411aa1161e0fb8c048af305044e445418d3a139229dcd5101b210543894535816a2ef2298c3b515e114b657c81f71845146626a846c89f303545b542fd85fa325a27bc4d508dd12d61b48f1e894f089c2b944a386ce359a233c51513e11166125804288870db47ba43c388ca2cfa1d7cc5d076630ea1adc60d06550d161d88ae8868730ec62383b515dd0cc61b68ce4865b100463a4327883e13c218fc36d03890c5e1a28382862b00b43ed43018a2a254217ecca308ca2fba17ac11f11a509b627e8fa283ab016c6f441d3808a03fc1e9808082d73584727416398562bbc07e8b8c82b709ac43c40c5818a2f7c2318c4e818b118422f8be8816b02d45dc843d178102d6220843f188102b62018b92808300ac1c44001816a00043c982f1016a0004297803b092e128c70d400787b634fa000c04108220004036832d06b60d0c003832d06b6000402080ad02d6056c28580c51456282c02481d90e9209cc0b18a5a82d7001c196835b0082056c0038001008202b405a86230c3e142c0628a0b0e3a076439d82730b620fdc48b875d0cc613f44a586750785031602083f3000f0cb41ad8001008202b431186210c26295c556801f07ea143c49480c5157a1544284852d157e001c50d853903fe01240838a3b0cc6256407f8f38820f07fc29c810912b9001e30986210c460cb40628abd0aa214242968abf0002295c00f8041015a02d403487630d76001c51d89590212011418040c58c26295c196835b155a0004299810714360c5c2968abf018a2a6a083c6130082295c1fa8929065a0d6c556850f0002007c05681ff00923b443a489590cc628ea003c007065a) (q (ReplayFast.packedGroup 6 0x34b40df83f718b106fe08d83e3084e3bf42708e4882b701244f3807f01ee0dfc12a412f803230340438af713ce3b9c61081fb1786065400d80490a4227ac04e8739077e2fa422e80830ce216c44628c75025e31641f182251be504be0fd8049010619c42d885f704e637ac0df81bd1ce60a9401f8411044a16c42fb82731d6224341a5812f1bb2212c493412f869604bc06e82590f55021e01f822707ce21cc0468c4f07ce14844a88df318e900665e1801918422e1c619808718b23bac76383e316a2313c631811315ee086c01987a68227040c0ca804b0e4a05ba043cc63178600646108087170e30cc089815b15ee086c01980aa82b7080408483d104321e7a089c3d9189e100463a82190d75021e2088b8718661534013852101ee318c04383ad07ce0f6457b812f189e0654025840106021c9463a8c7118ee15ec3d085ef0b25021e5c38c631866021c57b821b011a1aec1968c4e810f03dc208802700da08041e88195025e0214719867318e234ec2334019804630cc0438c4f07b23b1c62c801902262d441fb8c7104561f72043c0231866029457b802703b2316408d8eeb16a224c40ad81f70092020c38d867118e23764005808683b3008c61980a515ee07dc00c83bb01ee044c34c840116a219cc63a8d3b052639cc6c58c708397008c61980a515ee07dc00e805f00c62fa46278187813a318a00cc05518d6008c619822b003104066a28c4e8033008c619805518d6029457b81f70092079c08083d9189e061c22e89b30e061ae433d85f7003209cc6e78b50830f008c619805518d6029457b81f7003a04041ec8c4f18c602745f481e703962f0c09b804903b219c4041818d030d07660118c3300aa31ac0528af703ee007408083d9189e318c04e8be903ce16c46ec89850bee02dc0c6827308022d4463a871b1ce631c20e5c0231866015463580a515ee07dc63180491c1e19cc69d801702df183c63b410180aa31ac0118c33014a2bdc0fb81e70a421e7c08282ed16a1029602b8117045a3a3a02ac0a516a2040457b81cb00ae008c6198113007207e429c85110ac61cec7608055189d04060528b51004630cc08980b70c3631c40fc851101a227944f4801d07a61c740ec873d0e7609cc69d85b117b6074412782450d82100462780631b110296068802313ca27a40528af700920f4c0828efb0fb502960118c3300ae045c019810102de1cc463181f9082202940d08473018a31e427884e310c905be01980230cea30ca094c19d1785040601980231866045c02b805587b619d2011c023189e015457b816f18860234635810117261ac463a8279025203dc088862316a104a60b78c4300aa2bdc0118c4f02022e4c3588c75025231640468c6b0066250c0e5c3cf18c5040602a8af70046313c0b78c43011a31ac0948c5907b607d413b85bd01f6040435a8b510d9238cc15d824b18e104a602a8af70046313c0b78c43011a31ac29c851103ea04a43a28b928253015457b8023189e05bc621803307b601743d38119025105be02a8af702de2e4c16d8c590232072a16dc16f1726015457b8023189e07d416d8c751e560eb41f083f518d63ab45a842db82de2e4c02a8af70046313c0fa853f05b60fd45a8802d02223a3463583e112950b6e0118c4f00aa2bdc02e83ad078a34cc63541cb82de2e4c015805515ee008c62781f51d8e1b4c6358c7503962f6c69d873d1c0e09261e48c62839708fc124896316a105be02a8af70046313c02e816f18b21bcc6ee8c6a82df015457b816f16a2013c0118c4f03ea1b4c08f8c751b621acc69d8043047e032a0b7c04f00aa2bdc0118c4f03ea1abc35385b107ea36c462c81078da631d202ac055188605ac0838c6b00aa310c00e80490046313c0fa816f17263b1c62c8109128235d463a83f3047e3784638416f81fa05ba083c0551886146c0248023189e14e41e6865705b61d2463882730b0631d202ac01d0092008c62781f500aa31ac2888539039636c42de8c7517263cac1d683d7020e31620e5c01d0d6616c469d81cb13f6119c1d68b511c6631c202ac01d0092008c62781f507b201541cb8b9304ee189433986711a7616c423381e318e213d47198ebf16a10e5e0118c4f1d8e3cac62c894118e9079e1e88c6280ab318c1e8805518b105be13b81f502de119c0218c71047e0b6c0f38c6a85b707d429c83cd019a16c40e541e79bc231d40b5893c82df1ab46d1862502d70f2c63140558046313c76383dd0a960a9404685211dd6049469a8009084e0e8c7b183968047008c02a8af702b70efc63140558046015462183b118c50156255815a8047056c02a8af7004631641f485b30736251c11781a1015d01560ad854500aa00740b78c5902d62d443a8810304ea145449e827318e239cc63a416f803a056c2a2805503ea10040848c750d32151c33986711a7616c423381e318e209cc6e5416b803a056c0fa8eeb1886146c0b586710d4e18940e78b93047e24e20b5c54500aa16c46d881e30c3231d41398b9301e6045405b80f11bb2017c6df415b80aa31ac288816b02de2bdc00e81070ea2056c62c416f98d605ac2a2802318b2243c0b7416b82d631aa0b7cc6b02b605ae1de8c6282b72d44288854500aa07d44f289e902b62bdc00e81cb0b62079c0668b9304e6045405b80ef00be2fa40b5816f0105) (ReplayFast.packedGroup 6 0x15641d682a5040e1d3c003803d03262fa409b85d1002a36440f880e919b9013602681f3040e1d8c619404d80ae0f5c62c8c630ab20eb4003804d18661d3c0c98be90ba211a46c88e7d19c9015e0038ce90aba184201fc1d51841006e297803a803320dc0df401780ba056a003c007186600646358bc318c6005c57b83d50036313c0298057181a00fc77f820918ee308428681ff0af9015e00c8c6b000e30cc00d8c4f00a6318c00b8af707aa2f0c288820500ae15f46104057800e30cc00d8e13189d014e29c8533184231d4034804d84221d8a00dc01918d614dc5e18c63002e2bdc0ca83d50036001c61989e7009a303401f8eff18ee1434220874b1d4207fc5f48c2100ca0972026c1950289005e6318017181a0134627801918d614dc0298511000e30cc1148db9003231ac29b8033000e30cc7068be91d6a3a741f28117015a3162026c007186608a46318017181a2f0c00c8c6b000e30cc019805307b60174055811d16a2045c5c980b30a22009c75a8be90266013402b81f900fb347c61040578cb61cac39e827d1841014e01980071866006463583ad077a0f3c6278c5900ba1a52010c73d0eb5005e0038c33034e31c4297821f0eba2d441fb81e6800f0064635807d1726005c60680fb000e313c010845d18c6044c1f28c5900ae014c61081318d760cb2029c3bd03fa014a02bc3bd03e6083461080539b6626ca010c00701f6005c606803f00fa2e4c00c811307ca3164010822318d6313c63183bd0a6e2f0c02b8be900a61b843a18e25025f02c463b405798d6015c74e40b981de06f405c405798c60284058874d18ee308422081fd10c5008600c8c6b01f6044c1f28c59000e313c63183bd0a6e01f45c98057002e3034297803f178610e411180b103b631dc16f850d0abe1cf439d86911ac2014c5f48e9d034204445a880210e9a30840fe86610262051a089c0171a7e3032003c0fb002e001c60640fb802e303403e8b93003231ac5e18af7003603ec0fa8c4f0226308457b8c6b043606ac097855118e9086e57b8c21009231ac103821a83eb07d457b421b98b2042478441f5803231ac1e0801918d62f0c07d8c2118c61a0c6d187430e6504be29c8049007e09e43a482750a162d446388265104903ee00c8c6b040e2f0c0978c710a1607d463a853301f6313c1e0804b0ac61d0c6d18e0f18c503ee0fa8c75002e303403e8b930ab206ac07d8c5883eb005c606807d1726082c35d41ab87ae366a097c07d172604bc63a8297200904be00c8c6b040e005c606812f1b461d0c0d5412f803231ac1038017181a2f0c07d8c590bf634fc62783ad18c6012c70740fb88023c04627401780fa2e4c00c8c6b1786009c01185110406308407d8af7044231c4293812f0e7a34ec4fd8bdb002e2d4411f8c7700721e8441285e118b224cc63a412f95ee31ac101812f03ea313a097c023184231ac1018559043604bc2ac82971b95088657b8023184231ac101802708ce34ec39e81f5189e156410d8e870a6639f463a421b875a366a0fac3c11e2103ee0118c2118d6080c07d8d3b0e7a07d410d8c4e83eb018475740fb840627ec5ed8e8b16a101f607d807d15ee0f6c1f2815a80fb03ec1d6807d181a008c610801918d6080c5e18027008a189438581f50ce6368c5a88c711a761d0c29387a117b6005c11f8c770bc204be7028c7481f701f460680231842006463582031786009c07d8c7108ce34ec39e801918d604bc10dc5110a6e15820fac01918d601f460682031786009c23386ad1b461894089c3d518c503ee03e8c0d0046308400c8c6b1786009c07d827b18ea154c1398527072a00240f840fb8046308407d8b51022604be68f8c4e822714dc10185111c6631c474a846680fb03445e1852f00fa008400d8b5115ee044c6108277025e313c2018c5907ca0bb203ec07d15ee07d4089c20d00b61cac08981ee83eb01f457b80d1184209dc0978c4f0806079e62c83e51a7d04be00c8c6b184207f415287570aa20a74111885480fb00646358bc3126201f2089cc4f0aa606fa03ec2071a7e0eb403e8087989e0f5c3a78c5880fb081c1208c2101fa01b429780d1054a1aac204840318e231d462c8fb30af6154c13285ab0b2604942e3842480332f0c00c8b93010e30cc0898c4f07b2023457b801b01fa3b7c610802303f6303401f8d451dfa019c21c8be9031e04cc03e8673044a1a4470b890c8227021c6198bc3025e316477583e316a212ac69f8af7181a044c631412f803202b2043c019172614840438af7011a0f9c391812e83972e4c0468c4f0a420f9c39181be810f0064043822b02032e4c290810107c637cc123812f98ea10246274101972631642018100810f00645c9808717d2019c627822b025e14841f18df3037f102463a40879786318c0ca801900da05840d2822b00da318c0438c0d030e308403581f70a960f643e5867f07a231620c3cb930a9a01a433f815b989e04be2018c58810f00240368c6317261f5c5a880f91dca01ac23980c50a9a1dfc33f812680332f0c00c800900be015c031806117d22bdc6278c21031e006c0e58c0d010e30cc1108eb1121a318c48c83bf02b635ac4d94087803607ec0c3401998c600646068d45189e3b9c610803f1786021c57b801b032a0efc0978c3304423dac3eb8eb1121a31c45a8815b0cee))) (q (q (ReplayFast.packedGroup 6 0x15c606802318660134014800315ee001c6218c6300821bc46b0805907d20f8462c8c4f080626cc5c9845d018a045c0d085c480b301340038c4318c610fc09f860f08ae229202bcc6300b2001c621843f00ae151c63a801b1842000c57b8e91189e15140268ea117d2000c57b80291d22313c0188eb507d2172a02bc00315ee00a47488c4f0062013400d8c21000e310c02b83e918b23b8c0588bc318ee175c3788d611366100c0628b931d3a04441fa8b5080af00a4793404d80062bdc0038c43075a318c1d88df7189d00a60018af7003601346104003800e310c0b5801b184201240038c43003e318c0148057178606540398c0d044a021c0fd8c330c1e1f5c63b8b510a2e175c3408c790dea1be427186930cf6316403f800301f224345c9800b001219e2043c0071886006c6108c6300ae2f0c0ca8049122605ba039c0490a3607dc3a340578052318c00d8c21000e310c7718c0d03ee183c63b8057087a31c4129866a80af07dc0038c430a36012400f8c77087a177c489866b0df206340c9825105162fa45a881d1026e00d416f81548053001c621802918e2144c0398057186501ce631801b184201240038c4303f6008c3a38c0d00b33b8c5e1405798ea00a46388577000e310c289801b184214fc6318049003e27944f480571dc630340fb860f18ee10f42ef89130cd61bc437c81930b62196414581e30b720744140867d0da233b202bc01b1842318c0038c43005231c42898bc300921d1c0fb8c0d0fae01561fc8b508007001c6218c63032a10fc16f80028053318c00d8c21000e310c01481f703f630346198ee313be2f0c16f82f1087e065463b85d70dea1a4c001402998ea318c00d8c210092001c6218029181a3b8c5e187471c1e145c3388c770b620bc446289df186500a600d8c2118ea14fc6318049000e310c00f89e713d6008c28d8c330e8e08ac5e1802918b2015c5a886e917263b1c11e811b189e02745f4819f00b208fc0e786a71ac2015202cc05f059e0b4c13982910702078c19a86b70cbe1b844db405784c600d47648121059e20941b387ed019100a6631801b184201240038c430a361d1c5e1802318660fd45a88263005101564d9845d1309011e0038c430cce0fcc1fa8bc318e204d45a8403f80be02e4075403b984231d41418ed28053001c621801b1842008c619801f07ea0fcc5a88c71006a37840d68c751da22e4a00dc2190052303401d8eb315ee006c5e18c15007e183c5f486f518c631dc099869301b500a60148eb315ee011c61980fd17260184773404780523acc57b8b870fae2e4c07c8b50805300ec7598af7000e310c00d8bc30052011c5c9804500aa1be433d816b00fd011e023803b1d662bdc0038c4300362f0c0148ec7189e0ed4025807f0ce6343402aceb3007e2bda023ceb318b2011c62c8af70212216c5c38c32808f3acc57b8c1517d2011c0038c43078e00ec00d8bc3005201fc3398d0d0bae05ba01dceb315ee006c5e1818f182a2fa200dc54d0036232c57b401b80e6006c01d805707ba0154631405798c600ec22e84a900ab3054062403b8076015457b83e903a901560038c43182a2fa401f86f51a5a183c6318c770796064c21e8488807f001c621860f18c6177c63b403b98b200ec57b81d507c2313c09880ac80773b8c606801b98b2001c62183c7005630545f48c790c1e318c2718c77032626a2003c00700762bdc00d8c6b07ce00fc00d8c6b00762bdc02a8c33014a072a02ac007003631ac0118072809b08b41138c330046303200dc057009a313c00d8c0d00aa1b843a18511075a14dc2af405580aa006c606803b15ee015c1f28c5918c60eb40268c4f0a6e001c706840317d22e4c15181170222021a02ac01b181a00ec57b805707ca316463183ad009a313c29b800700b21cec6b08e0d08062fa45c980551842084c46080879866243c5a8405983e6006c606851100ae0eb40268d93189d006e003801b011e31da00dc057075a0134627853718c6006c5f48e0d0dc21d0c712401b80762bdc02b83e518b2013462780590036308410681ef0aa60cb200dc03b15ee015c0038137033a021c63b850d00b20eb40268c4f0cc207cc00d4087889e34c2026c03b15ee02341ed805718d500ee003803b18d60134039cee31819013600e8007007631ac6318521007a3b941ca8c4f07c631640268c2103ee02745f484031726017c0ec404d800e00ec6358c63007a3b94290839507c631641cc8439075a086460a8be9018a01341008c33170e061c080404d83261bdc33b8d2d082a121a01dc00700ae0eb401d8c21009a313c29b808f18ee318c0438c0d040a051439381930e762fa46b080651f8e01ca043c03b01f6308201dc03b1b461d0c0ff8057075a001c0478a1718ed00ee02481ff00ae0eb4036800700763034288801d0d32020c0c6808707ae318c627819317d204dc0478c770e4e1cec33085b100be237c066408798b2015442d403b80ae0eb4003852f00760874619890516a2001c177818318e2142c02b83ad0a5e00ec10e8c3313de2e4c4608be90e3a1cec6b081ff0a72318c48b8e0d010d0136034804c81f7001c29780b3841600ea055c4091725013602b83ad07ae31640268c750a6602ac6198209181a081400e8e870e86368c0e98b93051a084467540ab80ae0f5c62c804d18c6) (ReplayFast.packedGroup 6 0x6461980131842008c606801b18b20f7c6318c4f004a1c9c0974025802e006c62c83df189e000c6358013184214e400c8c330002001c621873b005202f40128b508037006c63880191866004c6108023181a000c635800718860fd43798b51172609946d0401b800631ac0098c210a7200646198001002e001c621850f0ac627bc39d8b9307f22d44760803a8027005c0018c6b000e310c0098537189e0f7c62c892b000631ac00b80130a6e313c1ef8c5918c614cc63a8001000e310c2bd85670e7a343469d83f516a2006c606802b008636bc11f8c770a4a01040b6401b841a083a009c007188600040018c6b0036143c2b1802918b20fd45a8873d1a1a34ec00b8c6307d60ccc3338c771786011c60681a3008608fc0168e2d0026028c39540418bb6166a014c0071886000c635850f0e7a34341c484390e763584000801707be318c62783330cce383463b8bc317d2067404981371a62303200dc001002e000c6358007188600940158b51181a08341078c7107e631641ef811f18c6246c6274019800e310c00c8c710052000400b800318d6001c00d8c42803300040018c6b000e310c0208c75009a316409186d3003101360d38c0d008231d471c8c21000631ac29c8007188600ac000804d18ee0ccc631404d8af614940038c4307ea2d4413185968083001c62181a7181a00040018c6b0a66010462c83f516a23a3420240418002005c0018c6b000e310c1ef8c63189e24a4055401b82460f7c00ccc63124a313a000c01918e2006c0008af68037013461081f3000631ac4f389eb040e081461980411819000600b800318d6001c0008c0d040609c46194001803231c40268c2100b6006c63a81f313ce14a401882fb03b607bc2ac8c4f000210243c78295172501360018c6b03fe07e40fe8af7181a069c619401b800631ac00d8c33009a30840ff81f915ee069c606404d803630cc0f9800318d6279c4f580411c7230341028af68037000c635820703fa2bdc7188c20803307cc0018c6b000e310c00c8c33040e07f41018af71842303402a80b118ee016c00b8007188638c463a801b0077313c1ef80288037000c6358533000e310c2008c5905ea318c0c681a1087a3a7c5f44019802e001c0018c6b003230840ff801a8033005c003800318d600646068205003709c457b4019800e310c4f3801904ba00dc02a401983e601840348b930032313a00bc0071886000c63589e713d6005c57b801b03e6081c0ff820518663084606803b18b2010463883f916a200dc12f81210c7e0972020c52904c23dac0eb800905d60a1a01dc00718860fd45a880411255006e026801b189e001c621801715ee007c0018c6b0a1e1d0c6d1804f16a2014462c83f303a631c45c98f2b18ea14cc01d8933186500ee0038c43000631ac287803b0cc606b421b8c0d006a21ac5e14051809e2d440288c330242108a028c7431b461cec2d8801b189e001c621801715ee007c0018c6b0c4a2e4c7958d9b18ea15641cf8c20809f001c621801715ee007c3a18da30036313c1fa8e1118b22e4c6cd8559184201244e280808037001c621801715ee007c0018c6b009627b43a18da3010203dc20b801a809b001c621800318d6143c6c98565189e000c635853900f901060018c6b03e608141078c0c807701247098c20802f005c610821718c601040018c6b0076313c29b80071886217422d8e211785010663180171842000c6358041181a07545e18203186638e463a803b189e14dc0038c430dde1bc46b08e0d08122fa45c981a11a6d01060f9803b002e3084003803118c602c475a81d5018a115c05a8473114500ee00b807c80530fcc62c4017800e310c00b8c0d000631ac01481fd1866069c6388055002e30340018c6b005207f461981f3000e310c01d811d189e24b46314029802e30340038c43000631ac0148c71034e30cc0208db5172501060148c71002e30340d38c330082313c0268c590232108a026c00318d6001c621850f0dfa1cec1fa80bd16a1010600b8c0d005231c40d38c330062001c621804d1726010401d87a716a20fd462c404d800e310c0018c6b0a1e1bcc0278c590e92041a020c05d002e30340148c71034e30cc018800318d6001c621850f1e5631d43a48e0700a21cf439d8be91a1a16c443c8b5107ea316463181190cce04a40544029802e30340038c4307f22d440148c4f044600ee0018c6b000e310c4b580c1023a044462c8c330de62e4a014c0071886000c63585390a1e158c1fc8b510e7616c400b8c0d0bee3b0405e8b931866035c10f811d0f3d005e0018c6b03f2005c39e8028802f005c627805d004630cc0038c430056000c63581f91a762f6c11f80410e7616c40268c7104da00ec62c83f516a200b408e86748077077c3698d9b1726013c01d404d800631ac0fc80071886143c0158d3b03a22f6c686808b004630cc29c806d07e616241fc85cd18b210bc16b85bb02461a3408787ba8083000c6358029800e07946214017804630cc11480168037108c62c4017804630cc00b8c590246108a00bc0231866000c63581f9082e1e7c08b80ac8007006c610800315ee00a402b8c0d004630cc0208bc3005e068c3988b93009a37a423a8016809b006c6108057181a008c619800315ee01045e1802f03461cc45c983e907c2056a020c01b1842)) (q (ReplayFast.packedGroup 6 0x74c62d40f990de03e20e9c383023612d20e8c4d511e9051e0a3812d81ee04b207cc41501f106fe1af81be8397006440e400581ee00120dfc16911e105b625c876a826b0d541ab883080ff105409a816d037e194c4468135037e19440b6888f02da01fc150831906a21d9425787d31062222424181ca837f22040b6c13500fe06fc328882302da1fa20e5c16510a106fe0df81cb010e22820e5c1bf02db180c26d816c837f01fc41a4135839606fc2638135095e13a4394877108ee1f4a09ac1bf095e04d40e541bf80fe20c40e5807f098612bc27487350dda0d540df837910520c2441941cb80fe072c41684c70fa212bc27481cf8ff21ca20e5c07f098612bc27487290ee2354441a40fd895e0d8407e40a38f4a028c3da41c98e3e16347a540a3898a028a0dfc2ad06f906f6328882280ff16b44088805095e01fc41141b9817e0aac472418386c61c8202ac33b00a9051e44082ab10ed04b634382b710e104a61e6827e80af3dbc02b401f8342111a00cc129061e007c00c812906d624d4096401f803204a41b5801f025b02f40a3401f825200642708425082a1ef4183812d003e2eea02bc1e900ad05f668884f282ab161c57640f98986103a04bcba3162203e45ad4005800a025c2c28268825714744854101865204f411b4057915e015a00cc1290c5a006207dc7c30906205a053c7cd0906218a039c5d90c2100662708425003203c407d401982520d1c73a801901d50166434864d10cd00fe0198980803304a424f836909ba06bc163834709c20c1c25a81c502fa01cc1d680a70c3a24d42c8801f00b20004429803f084a10644a483990b820062053c129058e13741b481c5096a0c1c24f836b025613740e2817d09c2212c4298155084a10640808c5315da2eec0ca80a68257214c74e401998722eec602801918ad040657c8b53020a316a057c46b0c2101ce094849f058e0dac27080af00e6109c20c8aed18b6060c053407389c224d400f80730852106c0808c39177604ac57641ad89fa39da0d5c53518c2069e2228c3a833b0ebc623418780ea061a0cdc4c70a82209a0c3c2e709460d1457d418380ea269a0b9c49501d21d9c23640eb89c21064075405980b20b7411c402b8282120c01584e482df120c0a084e505c619bc39a4129828e04a43db86510f82136c2d68f730c061e5c3d8841502db0364144416b884a05aa094c811028e194441184e1084a10642d68f73025103f606c80fc82d703c45c5815b81aa035c416414789c2109420a8c5a82870ac415c885481d703c421280ea827f0ac4402413581b2259a099c7350dda0322098c4ad101d04be238846d02f638d2094c0f101d5047677e826a809b05e426e804c82270e341f641118222044c1d98530822731241e68aea822330dc61e83c115d1043e0fc8e20821300cc01e81a4820f1f1c241883e82072e3407c8b4882031384214841b18a503f626381b881f71064075c029171503a624a8eba81b70bcc30840cd9a3e3cac68040c9866e2242062c8450183193442140bd8f8219343df40b986d61f02053c7e30c9a1f82017c02f014d00ae396802a816f0d3c3b240b38b22095a056c591019e02a419540ab8b2222ec49787790c022682054c5fd0ef1029618a8d82814712c427487150e3d027626781428127193c459408d83262faa045c36d11ba07140b980e8810f131420a8d5101b2169438940818a9e372c182407f882a16941c2407d895e16ba02dc55500b501ce1a7839112da14ac3184061897a17bc317405b875630a403181dc80b318142ff850880af13740bf81c880ab1c7c154893a80a71054272405181c2037400a404f87460e9427e8009072901363aa846f0c0a366a024c2511905011e0b482fe808712ec24c40418db60ff201dc0a1034900d620884f0805701d40cd402981ae03544184025898623bc3724023897618da00fc307126a056200dc23b017500661708664802f06440ca8adc802730d457c81fb1845001e39589788007322c70c86428003000c63580071886092400180070026005c1f880130002001c00183ed002d000600c8c33000631ac0298007188600040018c6b0a1e387c631800318d600040038c4300262bdc00f833318ee0064619801b1726046c0318023004a2d44342818d032606545f48bc305e6384c61080cd04e603bc0058d94804b0064619801315ee000c635864b1b9e10ec6104023800e310c00080031e2631aa00dcc63000631ac00080071886004c57b801f066631dc287801b05b210e46c6801315ee00040018c6b000e310c02286ff1786384421b8b51031a064c01a8dbb17d1006e000800318d6001c6f18c428033004c003801700060fc4000801315ee001c621801f00361d0c6d1862517261cf469d801907f211645a88c0d022a00dc6c1401998e20064610800100262bdc0038c43003e006c3a18da30c4a2e4c030800318d61cf4686850f18c6177c3338c771786149401180f7020610945a880b71afe00d446a80ee8047006c39e8d0d000e310c0018c6b0a1e199c5e1800100262bdc00f87431b4618945c98d3b00323084042891716a202cc7e48c0c80370004001856718d500660038c430002000c635850f04fa004c57b80071886000c6358c630092000439d87430b62368c2de8437120a2e4c48b8b508027000400b800318d6) (ReplayFast.packedGroup 6 0x1a84428859f0cda3d6a071c8230f86038c40b4081837e0c3c04080fa80af201402b87e8810302b404085f1016e24543b280dd04da0c646e586450bea03963f489091015020640880ad0102130440288170fd211e4072408183960cac6df80810bea05840a782fe815b02b44084063874a3d0403181c0840f0504407405b80b60caa0e6c7fb100e07343f742019c160e9407ec0630249039625780e4818b031438280fc826704cc0df41fd9a2e0e3476b811283f7169444041f9824a09ac04f809503b504be301812f0f59029e78b80a683cf13444694173892605ca099c30f10220724405813303cd07d62c6889e81c3155470440dd819e1dec2bd891480773ddc07080dd1a2e05e401d81e588620132083c337020d03261728cd90191053e0a7880483c734ac70441d9877633020eac2b71099074e28084fd0c0d005604a8014805700ac3ea41cf855a1fca0a7c2a90ff9051e0a3814f028e05e404a81a4839706fc185880a83930c2c0dfc02b0f8506f61ab8330833716842d184fa8333189c5ce4183801a00240c5417f984e0d0a0bec11b1cbd05be5de8baf03262b520afcb2d12de0ef45904155807a0e520a5cddf0d8a17ca07ac00b01e9005e3cd80171762064c56b41498ab63652053c96d014d051e7bb814b00a103062d280c081c7132c0df85f902d2038a09dc43108a9045e6058df3180d0306320870f018101360268f76820f0d6449f40b386221f0a00ac089002902ae1b780aa81030d3c0d78080815702ac24986490c8e169c05940c589921a3a060c4c90826102a05ecf5904d5026604c83a2814f3c34137409990c2154468f829c80fb148c17b40538c06174a015c0a7013206f40628371019e0cac2fa802b098211fc02980ad0be201f41828de10af6095c294835302d2205c3fe88bd06721c64376869b0dae0dd40cc815f054a0acc03681df04621fca056c6531041014e23f84c1065617d4257880b02d2014c67c4081815a0dc4067832b1b7e02043c3813b047102664088013017a030449a84af060e0c3440e84c110161fcc40b87fd082a0262060c0bd018a0cbc0e58935061a0c1c06040f980ea1fca060c4c1095e030205ec0f9018a004c40e841508fe130425784e50e521c3405e80ce81f3021c05340c58026207406287e8810f021c41140c582ce11fc25784150189039620a859481c71c5c45e40538daa1c2402940c586ba214205ec59f01f102e60a38fd4814f004c40e847f18c9028e4048141102901f61a585e7060a16442c788c88057004c40e401986ae1ee2009c415002600ac26e80e50032138421280cb0f1a01663fe80bf168d00ae3e180131ee600ac03e8107005601f405384af0026031449a8349060e24743cb841d108a131405c402b80263dcc03e80a700321384051841d0056016405f80cb1241016643f865110ed00ae05180a70026016449a8349123a0c1c20e84c7095e00aa02cc0a3083a01f405380190026038c08b858b00b20b0c05e4117898e1fe434440e39a4e21fa05ec0cb061a02f40fa8b4510020ad43fb40bd8c9a1ffc05f8b45056a1fd2051c07d014e028c3db86510f81028e2638415014e006403e87a9002602f41a4891d126a12bc18380a281bf037c071801481fb0e1c1fd40a7814e03f403e4107906a194442240fd80263dcc07dc1bd102101f63f484c701fa01f2053c013014e1fa41b382c5062e208449a84c7101603ec2bc881681fb131c0e740a786d6029c3268822814f004c16287e9098e029c3fc875f0e3e1ff2053c36b06ce08d441184c7110a1ca403e4013900a12bc009407f8b1a22d2009c07f00260dac4114057898e14ea009c07f061a01fc0098057010e006426282cf014e0da449a83170f860306015841d0f1900ae3f98817101600ac3c640a780ae006403f8013010e105405387810f8e1d4c3e740b9905220fc0158832814f24d43f480a70906066c3c640a78f7a1d4c43d40878c9a208202bc07f061a01fc05c89350692021c1b4832f03a60e0c25a830700ae045c49b841518a6055405340878c7203cc49a8897010e20a408385a503c2324205cc3630026193431c861700fe016404380c1065e12d4183887d01a2224c20a85a504660a9c19e82d50509028e3c4878b0f06026619e82d5039a05ba009c4150292028c05c8013017e223425781c88027028c0098019029201fc1b580988173028c009801910e1028e009814900fe07ec051836b01721af445a40b986d6006443f40a383f602e204cc0a30f65004e40280fd00fe004c1b581e3096a046c62d401380fe0dac07e84af03c603cc0ec801303061f12009c1d500fe03f41b581e306d213740e284b501ba05fc04c843102fa12bc1868013030621a20ecc36903b20c3402b41e3895e060c42240fd81fa12bc26384e90e521dc447f87d283ab13840ea41d99856306413c8c5e83ab108462d4149882a076403f81d503c624d40f284af098a13a439487690ee2060c0fc8483029107e645b882e83cb12bc26184e90e521dc40f241d580fe07641a481d5003207e20fdc4af030507e606584af09c210945b181f5098a13a42ea880483eb239c3e041d586d207520f2c1e5111d07a640285a51045078e0f1872903cf130c03e41e59aa221120a4c1e51aa2052442241e589ce20c20f1c7690ee21f4c6a881490f9107661b5807e83ab)))) (q (q (ReplayFast.packedGroup 6 0x33ac22340eb89e2048c090841f07fe01ec5658ae915de0fe41e48af3029e2bc201dc0d9011a167c0b7803b05920b0426b80531eaa174c001818509e2048c30680411e4a111a06cc08d05920b0406c859f019e03aa06cc2c105920234075808d0b3e05bc16482cb054a014c2e98601018a0362075c19710a9023601a803d05920b040468c3f18721b14091841f1be62ba461e80eb10be0f5461d40eb83fe322c609408d89e203ac20f808d02fa0b043628123059203dc090811b022e04d420f883b03ce220a09ac3cd07922bba08bcdf315e22d2c5c781170796317208bcdf315e2011411f83f918ce09848058117088e35d2075c0f718aa048c090811b083e2bd45a78b9101d60f2c62f40eb808a08fc1fc8c6f04c2302c6ba81f7040a307c10a8c68811b0b0416582c9007605bc01e808d09e203cc61f812315ea107c7b38313069a317c0ca83cb177e0bbc075852d10bd023616080f302de13c4091808c807b00f427840a783f62282046cc5f15ea064c5f24061892a13b201ec41f1a7e048c0b782c905820b2c0538041011e00f432e8f47072a13f427f8521097213bc03084d70c22386422388cf0119029e20f80a70076367c1c98f630309029e01d84d909e2048408d841f0eea070c0e38d3f064604d40538b811ec6156a0b7c03b0f8504d618c877281b31fbc3f887f50fca02be19d81bc808305bc020818f032a2f82020caef03222b6a01dc057064e0b2c408830b05820a940da803b00ae02bc024804102fe0e6c40580d910ea12ec0dd40d9826a202c19b841106ee1b9438687e9100a134406c840c82ff204c0bf880b102604441c8896d0a5639bc0ddc821100a0cfc40b40af80ae00ec0da82c905820b2c185804909aa3d7424a84bb037605ec00380af08da183440981111dfa0e4436287ad088e233a057cd33074e141427e85f3015d06ee0d2847108de177471d415d9a663b6c0088009034a0c2c0ae40238a56008a0dcc4bb069a3d740244171910220d40b8889a807700ec0a8814d02a6015c0cf812705820b2c06080491102226c41a84b919fe05c60dd88a0824f014471440c19ec6015a01dc03b024206ca01dc03b036a0b0402b8171083e06946cc8deb024d00ee16581bf037200340048057036a0694160803b1ec6062a01dc1e51b0a05f401d8881112a226c06088a0837f12e402b41b980ae13bc24d85e8836b048c0d9c4f100ad066e074887483330e8c36685510ba50096012880a809b17b44d240419eee013408d84951b0900ee01d830b008104764b6811c82e3136447c407f80fe21fa0b5c6d90ff9056e0248312829f06b46f8413387ce3592009c0130d3904c600986ce825b004c24541078026195207dc013091903ae45488950c9e22aa046caf9011a3192071c2350d8633ea06ec51d0df5034e1ad80d30ad615c42b680a903d60c9c05480eb0f461e5c07881e101c60b4406e80d9173103ae05487b081bb0ab43db40d38ad615c42b680a901ee0374069834d018a12ec31a82d30f32075c075815b01e207345ca40eb8656033c3048e730c5d034e1ad856d0152034c41880d301ba15b405488811a960dac2cf881d01aa13343b781b481a703742b585710ada02a40f580eb01a603dc07880fb10b2105c6a5859f03cd03ee07b82af03c22e6407182d081d703dc0548835108620a46a588d903c21bec30480f100522e7c0cc8b9a81c7183446c40bf817e1faa06ec56d01ba02a440240dd81ba15c42b680a9028603dc1b982d10ad607ac1ad802901e207845cc40dd8ae21fca054c0a90159031625d88ba815b0dbc79640a981523dc2055c3191d4d021e29184a68093004c40f8041808233fc25c84f1083e02dc2e3881d101620844098817070e0e742e7847b19561b2c6634041810e02ac25d804309e213bc208841f093612fc05680b71046185c40e87e91026205c0d48387073a10b4259847b195601040628d3f009102ae411881d01ba1fa436f80aa81bb202c410864f0ed902de7a083a51c1617740d240ad8bca3d2448a4087810e207436f80430157208c4058821100a193c0838311039d021e40e87e90352021c25d84f10822107c41187fd1026185c1a780b71a1e205c2c284b30189021e4058821010e022e3278822810f1db441140838c9e0b92040c4d9011501661d6808280af004c40f402183360082015c0810f29004e09981c91016004c02b80fa804b050440b4013815a004c27080250156032c20a842500b2021a012c01301ba033c2cf832b0bea02b41b884df035e021c015861f05be1dec2c08415029e04b401240dd810e004c075402b815a015c16f80e3002604c42d6881d06e2033c19584df035e187c3bd80dd0b0200ac0a7c34f11ae123c4a7402b8056200a098c419002613840b540e380ae004c3db40ad80ae02b206bc30f0f85021e009878c8103035c4174057861e06fa015c4150262130c01584e508f2203a015c72f0d1606e43fd402585fe1a7c01283370365004e0158013061e03ec0158f730b5a1eb42cf805680572074040817106ce0b1418b830f005605c4187814f01c624d4043417181f6053e040814f06de05c4162830f062e00aa0b8c14f01020dbc40580ad10221ddc2f88493102e191c23c83530bea170c20387e8829f0b7c0df80810b860c3c3f484c1102203941ab84150bea12bc3ac81711342) (q (ReplayFast.packedGroup 6 0x6a000c001061e0c4407b81430145000602b8311000100b647587fc80032374073836d09b207147ba80810ad203dc152830f0086207403080630122000443686bf005a01e405382b9056a21da053c1d510b101e6680889d04d50006306800100f202b42fc886880f301e40534091861e03dc00a84230079018607b82a5103a00340488061016a0eac39581e3035a184c11a80cb016102d60068091061e0fb41c780a9061602d404dc2b9102101860068091061e23a40fe809b033e183c27883e300c102d646787ef10d2032440540a7840e2baa050c211186d026e44c82b910c50256307816d00ad01f621e85df1a1203ea036c41f00ad017e07880ef00be2732028c07d113500d67a08cc480370c3c00ac0570342068c01a80151c52014409e8872802b00d400a80330726015c0d081a303a2382c40e806d11d9005602b81a30376005402b81a10346006c41f80610c162074044c0e91eb9018605a81aa803700d400d80df0616117405b4035802a015c0d081a30136028410f881d00c2022427883e507be06ec476860b006a025441f80b5034e14d204acdbf00860312044c0570036068c0c684f118da31945e283e502623112030c83509b236fc0408d57009a028c0538c308037015c00d83e909e100d663081cb17cd006e02b81a10c1a006c27780e905f2088200dc4d5133a088200ac057034607e400a860f02da02e200ac03503f2068c02b801500c2086a00ac035084600d40fc80330f4e307404a80570346022408f81230e7e0e5469f826b11d6086427e852b094210cc00a801b017607b43ce8d5f009221220fcc1f9012a068417c860d044323b440e41f9812a00d470580df8442312462e814918790316411864f104102560d08057018a1cac02e87df061600d406f8e351bea3a447fd84fd084606b404a8123023207e40ed829d0b92357c4758846844f081c6234221844206041078c368443311c0a78c3a80db182c0b6403581421e3402b8221103a1334036881106ae1fcc15c80d5006a0e82110c0570342087e26a84f109de0f7c38840c589aa031210ec4631679086e0198393043312e42f4419b83a6182c737826d0b2e141c303414b8c16174c056814a81bf135403086c70335006e06f801a842f2d6459d846116ad028e42c80a30f1904f60d181a100ae014426c81c506da214c714405189b207141908e29012a04640288061027908561d6855e825b0eb409640fb875a03ea042c3ad0109084e1e5881284230f34409420f8792204a03cc079102507be2408812833b0f044094199877e204a0c0c3bd102505ce1da8812829f0ecc40941498762204a099c3d5102504be1e98812823b0f3c4094111864e0442087cf170239036e01f81988173148409940938a0613f40a780230b2d01f604988b080a714840aa403f80ae3dcc029803f0c063d8c7ae84f1020203a40338d350c221f7c0a5403f80ae136c30185ad007e036c069807d09d60184097817280fb180c01f80db01a60524211403f8c060dac7b982a106420c64087832300a60d3401f830900fa18442f581810df6337c0a480b880fb034c2a385730bd601f2087c309009b0b3401d82d0807f0134150832306320c847b98053069a136c301819d05ee17ac307830906161bec00187c319be07bc01f810f041b357c0bf410f979231c46508c8d194a320464a8543021d07be173817f179232840ca8b12833b014c301818186120bc430880d31e51052602986031eba04041938cf301d104fe242881282770c440f7413785fa118422f8bf2826b2fb417e84631935048611a834706ce0cd208bc13f1021044608b8111061a0a8a088c1110242023c1f64121826e019c18783070302263c0ac4111861e0c1c0884117861e0c1c307811182b2052425c813a8203135408b40b182fe02fc5a6407780ee204a051c2b9055e2202011c0570366107c08880230fbe382a011c34f0eca008c08881a300ae008c1a681588047015c3ef8057036604441a781970c6613bc24d80230342022404a81010161008e02b81b30f8604440cb834f0c6604d420f80231026183c1a68121014612040ce413580ae06cc088834f032e04d2011c033004504d668784ef183a39c2088c0571ea20d3c3b2819700ae06cc20f834f026a082c26a8813069a183c08883a51e8202dc0ecc90703b1082e34b8056841306940ec40b18076047c058826680472e040118394840f0e74409407b80f6204a01ec3ef007a204a0fdc0671ccd07de088881283d70d3402b41e79082015a0f2c8f700ad0786184880a83930e444b681c883b301043e141cf83262ed20e6c5e5122a05b47a38f5e8397118462641c98bc639ba0e3c4d500ad01960328e2f1c9626847b340d98dbe015a062c7111eb902366df805f1cbd00f601e80c5011a036459141c1872a0e4c295816c837712e41a041b59eaa05620cbc4bb00ad05fe426858d10cd05be103880682bf2d7c66183f9195504860908bcb17a60f245e8412182422f541d88bce82430ef40904135872225b440d412187662f3208bcd7109dd03ae7a1882881b303141dc8b2e818b00f404683cf076e2c92046c3d307a2076201ec15f12de0f541df8cbe8077015c046859f0076033c04682c103d100ee160816f011a036401d803d059213c4091841f01d60ffc25d834f018a343c1a1854b04c2) (ReplayFast.packedGroup 6 0x51c07a839500cd015e09b8095009e01b400980ab0232015c69f823104d6111c475884c8157004c14e8804812b02ac09b854d0a92152c027806d0026025408c84ab053a006c3e185c90166057c1038101111502ce09f81ef1112068444540958156152c27e806d00f20e440aa8094815701b405585730026013c095852300da050c0278013005902ae11780b3031a013c00981251d8e15bc036807901330e440aa8395041203042ad404f809e047c0368099037e01e40338d331db605740ec409982ee0264027811f00da267403c4099809e047c02bc06d00cd013e036804f023e015c08f806d1dd6013c5788c5d03323122027cf170182013a047c06d002902260b481650fcd020664f8b0f033a325a035c6210411019e04080670266084461d406798ba084c61e4057817204cc0ce8c46805300a43c6403d82fe02fc5ae403b882e1e3201cc431036d00de01c80c102f205d400a80670036004c01d8d1f074e13f409b831103b6075c01b81250156027c07a403b8026347c1d3823109fa04dc1c88107009200ec01e4049802602f201cc039002a0e9c2aa8088807305ec09e80390bb900f6009820c8073005409e801302a605340a8812701820264024830f01b605c200ac311002a006c03080f6802b032401c8013003603dc087817d0182005400680090316042201cc013003603dc064810f02e6056c24d8d3f007a1614135808f022a0bb401c80c30a5633f40dc8057053e067c0358e190c21032600d80f70b32014c187830b019205fc69f8013009205dc0808495000e251202bcd17037100d601a8056800f001c02b406180c2015a0ddc8ad00ad022604480568373086402b41b79cca015a02fc05f00ad044608880568297052c02b41018202015a0dac1b500ad036e06d8056824f049c02b40d381a6015a054c0a900ad02b60568056835b174c02b41ab9cde015a0d3cf2d00ad068e7b880568343215c02b419b91ba015a0c7c83900ad06264e68056830715d402b417d931e015a0bbcf5d00ad05ce7aa805682df090c02b416d8b3a015a0b5cd4b00ad056e26b8056829f136402b414989de015a0a1c1371be104f600d81a48273015c20f801301ee00547a38e33001a01044798124826f09b401181ac826b146402b412380ae127424b84ee823b23f408e88e315c104760ca8193176d046e23e8bf517f611145d940fd80ba399a07bc3ed03ed03be07783a903ed03be1d583ec81d31544066c3a70026017407e40c58266326205bcd41118502be35480588117022c40840a182660474586407b80f62b8c578820315cd027e11a80cd0531020e041881c8127112c09c4091826e04d201ac5470ae63d4c3068034811f0c643ec407980f22bbc61d8173188d01e603c8213033230da01ac5d3015a1b12009c013006a207202acbd5031e2fda01ac09f007600fc062803480771f7c02b4035807602ec01a803f00ae135415287e9104606a41bd861709a61b943768491085610c418e88168027015422e8035002606340c281eb011e059c01d8599012603a45f140558026023c0f3803b054a015404880af013f079c408405580ae027c48a832700a9027e047809f06ca024c0098167099a079c05b847d014102de0b781b68143024c0f38898813f015c25d8cff0126079c4504093811e004c01d82a5017606f2048c89f031206f2047c0350fd1015602b803b039a166200dc09f003500560fb8b8100a5004e02b832700ae004c3ef801300ae1f0c0f38311002a3d8c02a860d02ba040202ac0571ec60c440f380150076166402a816b020d01560f380150076166429e865d07260e440d2800909fa3c6c1d38053088e05fa029c13d00a606040ce8b3080a72c9c0998cc2800f1354395800709ed004e3e180f70026015c0d98055009e00ec2cc8311024600d40f3830b02b603a4029809301de023c0484093834a060c0e0409191ee18440b681d302a9014e307805302da309a02ac03b00ae06cc2cc81e706220134091830b02b603a4083860d133a046c0568c7100aa0144593845f1661004e07b8057002601860e681c88027015c01d87c301ee06cc0918311016e171c25d819b012601840098143014202445914143830206740a78b1a8027050c0098b2f02922c72009c01302e632ca0a1ccad1982084c59240938c1e147c2b980930c5d01860308ccb1652084465840b78616073405b413d966a334c0cc8cc882372be4622817318a1041e0838b31163e083c59a4107820e32d40998cb8820f08441098cd281df197402a8b271662052458f405580aa32d40cc8cae80ab084c0b98cc2806b00ec3fe80d901de201441181e71022015c01a87df00a900d60f380ef01ee204406c803b00ae207401a87c302ee06e407981e9074a166436c8207199900d607780f7103a208c0f3881101b2201402b81ef006a240c02a403581de03dc40e805701b2046c07981e91c52081c01a40559042193c02a40f7864e015a077c05702fa13c2074c1e7007603260fa887681770ce43fe40b995de0604575408195e2020457740b58f0a041c36e87408163183447640a7814e02c42318465174902c61818b72814f2e9c5d6846116fd028e065823511c1026e04d87f281232c641078b248103083c574407995d6052457440638072360a030c0610302052465d406199aa053c65b40438622))) (q (q (ReplayFast.packedGroup 6 0x204441187e90c2a13440f2803f0352221c40b881d0d4a20f201bc47d103900b6017820a8057166401e402980fa084a012c5bf012500862858020804700bc00a830f060e00e401181af030606241b4817d11b6048c0da89550ab6197c02f80c700da04840384023805e05cc183830f001a1f0c01c81590046061408e81b307be014440e4023861e0c1c0ac8039030a1f0c020802f041600e418787c300d600bc00a8029006e17f40068039004a00b4252860b103a06cc1f2830d061e03b41838159030a1f0c08d802b00461e32015cb6716fa00ac5bc4037802a00940148039103a0c3418780ed030a1f0c38381e900c1009600a80291c5600e440e830d061e03b4463830702b206143e182bf02d201640128b368053005401c881d036600341ef830d061e03b44638185014e00dc014862d00b100e600a830f060e00e40ac804f00de18b4065807180b22ce2037c03900db0c3c1838032809f0c3c18380390f86009400a830f061a013c0c188d1060e00e40ac87c315aa03e401a404f802a00a400a80f1007e03cc1878307007205643e1830d009e22fc0f48ad3175606545b4404f807e03cc1878307007205643e181e916f62eac0c88b68807300bc006816d007236b40dd860b07ae063a01cc02f086205b40df8307001a0c3c08884550072182c027406b82d22072034c0150051016600a805880c300540308167107e11f40148baa80cf00bc0b94061802a00a45bd402f838e207400a878d001a00540e3806101ae0c3c0a7830d060e06140338069005e05a40128bae80d3053c030830f038e061406b81590081019e0a78061061e071c0c2830d0366035c034806701f22b6a033c14f00c20c3c0e381850926126c1f283df00ce1142034c06102d2035a030c061029e1fa2030c06102b6208a030c0150f1a071c40e86a301aa0d943be86a10cda071c40e814f097e01840f589230c760392033c60b11d901860ad804a80b334bc3c6405788920e62024c04915bd012e0458820808b00540784035802a1e32013c7c300ea1e3200ec04301ed004e2ae8027002a007400980070f1a01143958034808b011400e4035991203fc0828b99014a2d52013c01d0026001c1eb8027006a321c022c1ff0fe500d60038027003a06340948c10804f01a42ac813a803b010c00a801d00762c3200ec043161e004c003818d0aba0f5c584850f02622b5c00e82150a721cac581401d8e8234b409680fb08ba10f42268b151e320b9c3f940138086005421180a1161e04bc64e4007803a071c22e80430aba004c07b818d06161e4c6008057025a1c043a1878505ce001c24a8148803b010c2ae80f7003a0c2c3c9401d903a15740218c0100ae007417382051616118422f8add1c962c5a00ecc01002a010c2ae801301ee063401a823f004e2c2c00e8bdb0d5a368c042805900de01145ab80631741009e02b8511103a010c2ae8013031a11840258add00c22f6c013819f15ad018629b80b68097007402580af17b500d600a8c01008606340658035159a05145ab4057808615740098015031a2c3c64b8205003a012c02c86731a762f6c11f80cb006a2d6202ac043061606940f9881d0bba06cc02a8057088e3c6478686111a2a03da02bcd1d0e5623b202ac3dd0161014e0a7831e80a33194628846117d5013e1eb8134809301540ca81ce806f00dc02483c316bd012622f821c806f2d045b2846116c100d605f87828057189c0154033804a1f0a016c6c502d6074a015c80d02822062011c0d50055006e48f804c801b06cc00684228033178c0d54015801a06ca009c01901010036011800d00da004c019873f072a079467e4013805a003400a801b00da014c0278013024a008c04787c31a7e09ac030803500f605fa01ace7d046100b6011800d00da00d4255852106220262011c02300ae00b4036800d0046015c3fe85470036013c0098079010e23aa016c00d00da00d400d804f002608941354023802a003200dc00d00da004c09b8dcb184a0dbc056801b1bc216647d98197114e0c6c02b8f2b1359006e036800d026e372c612836f0026008c06e86fb0a4e015c68f809e802b013c03680e8801b05bc4088095002a006c01b808f0f8601b469f800d02de013c0098061005a030401f810f0e7e25b402988eb00fe193c43e402d80c234fc024810f12da00b2024c1e500a207bc113401980320664062401996160604588400d812a00dc00a801b011e1f0c0368d3f009e004c035803300e2003400c88eb049a04e200cc16f10ee20ac05d84d1003100360198067001a023c3e1806d1a7e01242c2813880e300dc035801300da025400a801b011e1f0c69f803300f6019c06c87f303e208c2035c01300da00dc69f804f170209ac016406780da00240278013170234fc6328c5118da30d45a98c0f0cd231ca01bc0150036025402b401b809e01b406640158036155c0368d1f09fa025400a803700ae0e440aa8395034200cc035405780da037a01bc06d0036347c04a855709fa00dc1c880de806f01b468f8015034200dc07b815500ce0e5201bc1bf029e01b408c81c300e22334006839508a5006e0098057003604642e4401b812a015c139801b09fa01b401b809901ed019e2ad8208806f013c00984fd00da080404a806d00ce03041c8401b89fa013c0368013002a006c1008125006e) (ReplayFast.packedGroup 5 0x118c64c8ca901c2345400780708007001c0118009009a01e40018001001a034c3e18011008a06cc01283df002e3c6403680eb16de064c5674025804601e401f860b0121001e00380630023182c1954007806a008c004804d00f2000400680d3007e001c64c845f0c1632a2004c3110012002e03a8062801300b46df800903e6000400680d3007e11740228069001606cc30583110612052c0d380a70f8606fc19283d70aa2017c0398b7f16ee2dc45b680510a8638840128b66801700fc22e844d0c16029a004c60b03590006000803f08ba00dc68a805d0012004401a80330622002a01bc001006a00cc01f845d00b60c4405680450f8601a40404035807e11740fd8c29035900ce0118079007e003406980330152013464f8bef002605a43e14033800200fc22e84fd1c120eac02e800f006a2bba00ec03f08ba13f41d5805d00120044005c06702ae0822000c00d00160074000803f08ba019c0cd8053123e039c2ad8ce7006e0c240198bbc806f008c03c8c2a8003034c000891f0622015a00ec01d00fa00fc22e801d007a018c00680d301ee00dc035407d8086018a00ecbe1003a017c3e1401d801a034c00e800d01a6008c0d9831107ca01e401b8057800e327a01bc00d001602a418880d307163c340c681a300ae0a3c041884f006e1f9202fc169007d002e033800d01a601f407b807f019e0dc436283990016017a041cba517522e5c0a28ad080fb01f403f4081807e11740448b7480ff01140348b8c80fb010c03a403f805a008c40e803f0096006a031c03f030900d60818034805700ac01a4015802a018a03dc015014501e604d80348003000401a4077822e00d203ac0150f2101c604b803480df0054468406d830e00d2002c005006900be00a88c6800700bc001400f802a003a035c1630069018600a85c480bf005401787ae80af00547fb4051805e3de2027c0151d39010600a80c6807b0054371403b811a253201cc02f00ad00de06a8034804f13e401a4021805e052200dc0210072009c4118023036600fc0678dbf011a397c61a801b0cf20c444aa4027806a00043e1882303ca00fc6328037102d008601a8039007a00b40108001104222e421a86e5100a1da42218082804300b44108015005e00d401c803d06b200ec45c833b0f86201418f819b02c2034402088fb0dca1b9c37587690ec21a2c31e87370216043401380770fe615c425b862b1a5e18a415e85b7004230b201dc0150075010601a88b9067620141b68023054a0adc04d87fd046a02742cf829b03be096c0f0403d8046204201cc023102200e43f4802d006a24442da8820807300d401680231042)) (q (ReplayFast.packedGroup 4 0x177407740078006003406980a9000a14bc0008209006a03da000c0030152001429480190346008c01f845d008603f41118031000201e4189802f009e0022002c0670006001400681a3051e000418880d3000e007c3f94007807e117402a87f28003000c0d18293000200fc3e1847d00ce247c02f8007004e20fa002c067007e000400283110f8611f440b40078006066c0314005804601e400680d3000a000c011807903460dbc054800d01a600fc18981eb000e0074004802f00f6005407b4009842e01641a580e2800f07ac011807900060dbc00680d30c3e00fc22e806500c625542ad80610076010417381b10055000e00680d30046000c1888079009a00160098c2c8007002c00680d30036000c00283091016001c11482a5007e000418887c308fa07cc30885f50c3e18e4011845d02d224240238835016a22640d780cf00b61dec02481130d8a15fc01c80f6800f001c0118076800f001418887c3120200fa002c003004601e402680070f86001402f8008800b008c001804d000e0c4c3e1800500f2187c022806f019e0dc43bd80170b020ba2004c1dd00d22dba003c02300f2003406981b3000200fc0c6804300262c446538bf10052118464983d71931000e000800d01a6008c01f845d001201e402680070006010c0098bf108c2) (ReplayFast.packedGroup 1 0x420004011801b032e012a000c03f08ba00340698003015216a4002852f000e0bbc01081bf0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25986 : (runProg 6 (evenMask 217) (s25986,get4 s25986 0) p25986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h14 h16 h39 h56 h78 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u27 := (R (R (R (R (R Z5134 u14 14) u56 56) u78 78) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5161 u14 14) u56 56) u78 78) u102 102) u120 120)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s25986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5101 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z6394,Z1001,Z1001⟩,⟨(R u39 Z1983 39),(R (R Z7399 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3030 124)⟩,⟨⟨Z164,(R (R Z5538 u56 56) u120 120),Z164,Z164⟩,⟨Z1166,(R Z6598 u128 128),Z1166,Z1166⟩,⟨Z2251,Z7507,Z2251,Z2251⟩,Z3368⟩,⟨⟨Z363,Z6032,Z363,Z363⟩,⟨(R (R u27 Z1383 27) u28 28),Z6800,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,(R u113 Z2508 113),Z3649⟩,⟨⟨(R Z559 u91 91),(R Z6206 u108 108),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u92 Z1643 92),(R (R Z7068 u16 16) u80 80),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R u113 Z2720 113),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1028,Z6438,Z1028,Z1028⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z7421 u16 16) u80 80),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z185,(R (R Z5749 u56 56) u120 120),Z185,Z185⟩,⟨Z1199,(R Z6642 u108 108),Z1199,Z1199⟩,⟨(R u109 Z2322 109),(R Z7668 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩,⟨⟨Z395,(R Z6076 u108 108),Z395,Z395⟩,⟨(R u93 Z1489 93),Z6848,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2551 113),Z3733⟩,⟨⟨(R u92 Z599 92),Z6254,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1800,Z7109,Z1800,Z1800⟩,(R u39 Z2801 39),Z4793⟩⟩,⟨⟨⟨Z87,(R (R Z5299 u56 56) u120 120),Z87,Z87⟩,⟨Z1096,Z6484,Z1096,Z1096⟩,⟨Z2152,(R (R Z7450 u16 16) u80 80),Z2152,Z2152⟩,Z3237⟩,⟨⟨(R Z268 u14 14),Z5956,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1230,Z6692,Z1230,Z1230⟩,⟨(R u45 Z2383 45),(R Z7776 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3540⟩,⟨⟨Z475,Z6118,Z475,Z475⟩,⟨(R u29 Z1509 29),Z6930,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2589 49),Z3797⟩,⟨⟨(R Z771 u80 80),(R (R Z6298 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1828,(R (R Z7199 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2928 113),(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5380,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z6562,Z1134,Z1134⟩,⟨Z2198,(R (R (R Z7471 u16 16) u80 80) u108 108),Z2198,Z2198⟩,Z3324⟩,⟨⟨Z331,Z5996,Z331,Z331⟩,⟨Z1327,(R Z6778 u128 128),Z1327,Z1327⟩,Z2435,Z3602⟩,⟨⟨Z512,Z6160,Z512,Z512⟩,⟨(R u29 Z1567 29),Z7007,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2650 u56 56) u60 60),Z3874⟩,⟨⟨(R u27 Z941 27),(R (R Z6336 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1854,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1854,Z1854⟩,Z2978,(R (R Z5052 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5121 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,Z6410,Z1016,Z1016⟩,⟨(R u39 Z1996 39),(R (R Z7406 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3080 124)⟩,⟨⟨Z172,(R (R Z5568 u56 56) u120 120),Z172,Z172⟩,⟨Z1177,Z6608,Z1177,Z1177⟩,⟨(R Z2266 u60 60),Z7570,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3392⟩,⟨⟨Z372,(R (R Z6042 u16 16) u80 80),Z372,Z372⟩,⟨(R u124 (R u92 Z1454 92) 124),Z6819,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3675⟩,⟨⟨(R Z563 u91 91),Z6216,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R Z1736 u33 33),(R (R Z7073 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u38 Z2744 38),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5204 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1032 92),Z6454,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7426 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3181⟩,⟨⟨Z189,(R (R Z5784 u56 56) u120 120),Z189,Z189⟩,⟨Z1203,(R (R Z6650 u108 108) u128 128),Z1203,Z1203⟩,⟨(R u109 Z2326 109),Z7676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3489⟩,⟨⟨Z402,Z6084,Z402,Z402⟩,⟨(R u93 Z1493 93),Z6854,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6266 u108 108),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1815 u97 97),(R Z7152 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2831,(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5316,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,Z6536,Z1107,Z1107⟩,⟨Z2171,(R (R Z7455 u16 16) u80 80),Z2171,Z2171⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z296 u102 102),Z5964,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1239,(R Z6708 u128 128),Z1239,Z1239⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7782,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3547⟩,⟨⟨(R Z485 u14 14),Z6130,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u93 Z1530 93),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2603 113),Z3823⟩,⟨⟨Z776,(R (R Z6310 u16 16) u80 80),Z776,Z776⟩,⟨Z1832,Z7233,Z1832,Z1832⟩,Z2946,Z4936⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5414 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z6572,Z1143,Z1143⟩,⟨Z2233,(R (R Z7475 u16 16) u80 80),Z2233,Z2233⟩,Z3328⟩,⟨⟨Z343,Z6006,Z343,Z343⟩,⟨(R u92 Z1336 92),(R (R Z6783 u16 16) u80 80),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R Z2459 u16 16),Z3616⟩,⟨⟨(R u27 Z522 27),Z6172,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1582 93),Z7049,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2654 u56 56) u60 60),Z3880⟩,⟨⟨(R (R Z983 u81 81) u91 91),(R (R Z6343 u16 16) u80 80),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1863,(R (R Z7305 u16 16) u80 80),Z1863,Z1863⟩,(R u124 Z2986 124),(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1020 92),Z6418,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2030,(R (R Z7411 u16 16) u80 80),Z2030,Z2030⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨Z176,(R (R Z5634 u56 56) u120 120),Z176,Z176⟩,⟨Z1182,Z6618,Z1182,Z1182⟩,⟨(R u45 (R Z2312 u37 37) 45),(R Z7614 u108 108),(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,Z3413⟩,⟨⟨Z380,Z6054,Z380,Z380⟩,⟨(R u124 (R u92 Z1459 92) 124),Z6823,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u49 Z2526 49),Z3688⟩,⟨⟨Z569,Z6224,Z569,Z569⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7078 u16 16) u80 80),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2778,Z4770⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5231 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z6462,Z1038,Z1038⟩,⟨(R u109 Z2110 109),(R (R Z7430 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z193,(R (R Z5858 u56 56) u120 120),Z193,Z193⟩,⟨Z1209,Z6660,Z1209,Z1209⟩,⟨(R u45 Z2332 45),Z7739,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3498⟩,⟨⟨Z406,Z6092,Z406,Z406⟩,⟨(R u93 Z1497 93),(R Z6864 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2575,Z3762⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6276,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1820,Z7176,Z1820,Z1820⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5330,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R Z6544 u108 108),Z1114,Z1114⟩,⟨(R Z2183 u108 108),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3274⟩,⟨⟨Z300,Z5974,Z300,Z300⟩,⟨(R Z1252 u120 120),(R Z6741 u108 108),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7797 u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3574⟩,⟨⟨Z500,(R Z6142 u108 108),Z500,Z500⟩,⟨Z1553,(R (R Z6944 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2613 113),Z3847⟩,⟨⟨(R Z907 u17 17),(R (R Z6318 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1836,(R Z7258 u108 108),Z1836,Z1836⟩,(R Z2967 u60 60),Z4968⟩⟩,⟨⟨⟨Z147,(R (R Z5427 u56 56) u120 120),Z147,Z147⟩,⟨Z1147,Z6580,Z1147,Z1147⟩,⟨(R Z2238 u108 108),(R (R Z7481 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3351⟩,⟨⟨(R Z350 u103 103),Z6016,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u92 Z1348 92),(R (R Z6787 u16 16) u80 80),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3632⟩,⟨⟨(R u27 Z531 27),Z6184,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1595 93),Z7058,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u124 Z2674 124),Z3885⟩,⟨⟨(R (R Z988 u81 81) u91 91),Z6362,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R Z1870 u108 108),Z7337,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2991,(R (R Z5082 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5176 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1024 92),Z6428,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u39 Z2039 39),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z180,(R (R Z5734 u56 56) u120 120),Z180,Z180⟩,⟨Z1195,(R Z6632 u108 108),Z1195,Z1195⟩,⟨(R u109 Z2317 109),Z7654,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3437⟩,⟨⟨Z386,Z6066,Z386,Z386⟩,⟨(R u93 Z1484 93),Z6839,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2531 49),Z3724⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6242,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7095,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R (R Z2784 u102 102) u120 120),Z4784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5271,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z6472,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2136,(R (R Z7445 u16 16) u80 80),Z2136,Z2136⟩,Z3211⟩,⟨⟨(R u65 Z232 65),Z5907,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,Z6668,Z1218,Z1218⟩,⟨(R u109 Z2356 109),Z7754,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩,⟨⟨(R u65 Z441 65),Z6108,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2579 49),Z3767⟩,⟨⟨(R Z748 u16 16),Z6284,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,(R (R Z7192 u16 16) u80 80),Z1824,Z1824⟩,(R u49 Z2902 49),Z4862⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5369 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z6554,Z1127,Z1127⟩,⟨Z2187,(R (R Z7466 u16 16) u80 80),Z2187,Z2187⟩,Z3318⟩,⟨⟨(R u39 Z320 39),Z5984,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z6763 u128 128),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,(R u109 Z2412 109),Z3589⟩,⟨⟨(R Z508 u78 78),Z6152,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1557 29),(R Z6975 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2617 113),Z3861⟩,⟨⟨(R Z932 u81 81),(R (R Z6326 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1847,(R (R Z7277 u108 108) u128 128),Z1847,Z1847⟩,(R Z2972 u60 60),(R (R Z5017 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z5469 u56 56) u120 120),Z160,Z160⟩,⟨Z1155,Z6590,Z1155,Z1155⟩,⟨Z2243,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2243,Z2243⟩,Z3357⟩,⟨⟨Z354,Z6024,Z354,Z354⟩,⟨(R u27 Z1374 27),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u49 Z2499 49),Z3641⟩,⟨⟨Z545,Z6198,Z545,Z545⟩,⟨(R (R Z1629 u16 16) u28 28),Z7063,(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,(R Z2705 u37 37),Z4735⟩,⟨⟨Z993,Z6378,Z993,Z993⟩,⟨(R u38 Z1943 38),(R Z7379 u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u27 Z3018 27),(R (R Z5089 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5104 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1002,(R Z6398 u128 128),Z1002,Z1002⟩,⟨(R u39 Z1984 39),(R (R Z7402 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z165,(R (R Z5547 u56 56) u120 120),Z165,Z165⟩,⟨Z1167,(R Z6602 u108 108),Z1167,Z1167⟩,⟨Z2255,(R Z7532 u108 108),Z2255,Z2255⟩,Z3373⟩,⟨⟨Z365,Z6034,Z365,Z365⟩,⟨(R (R u27 Z1384 27) u28 28),Z6806,(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,(R u113 Z2511 113),Z3651⟩,⟨⟨Z560,(R Z6208 u108 108),Z560,Z560⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7069 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2731,(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1029 92),Z6440,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z7422 u16 16) u80 80) u128 128),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z186,Z5768,Z186,Z186⟩,⟨Z1200,(R Z6644 u108 108),Z1200,Z1200⟩,⟨(R u109 Z2323 109),(R Z7671 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩,⟨⟨Z398,Z6078,Z398,Z398⟩,⟨(R u93 Z1490 93),(R Z6849 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2552 113),Z3738⟩,⟨⟨(R u92 Z605 92),Z6256,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7112,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u39 Z2804 39),(R (R Z4795 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5308 u56 56) u120 120),Z88,Z88⟩,⟨Z1101,Z6486,Z1101,Z1101⟩,⟨Z2153,(R (R Z7451 u16 16) u80 80),Z2153,Z2153⟩,(R Z3258 u128 128)⟩,⟨⟨Z276,Z5958,Z276,Z276⟩,⟨Z1232,Z6694,Z1232,Z1232⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7777 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3543⟩,⟨⟨(R Z482 u14 14),Z6120,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R Z1526 u14 14),(R (R Z6932 u16 16) u80 80),(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R u49 Z2590 49),Z3799⟩,⟨⟨(R Z772 u80 80),(R (R Z6300 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1829,(R (R Z7200 u16 16) u80 80),Z1829,Z1829⟩,(R u113 Z2933 113),(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5399 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,Z6564,Z1137,Z1137⟩,⟨Z2199,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2199,Z2199⟩,Z3325⟩,⟨⟨Z332,Z5998,Z332,Z332⟩,⟨(R Z1328 u28 28),(R (R Z6779 u16 16) u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,Z2452,Z3613⟩,⟨⟨(R u27 Z515 27),Z6162,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u29 Z1568 29),(R Z7015 u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2651 u56 56),Z3875⟩,⟨⟨(R Z959 u17 17),(R (R Z6340 u16 16) u80 80),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1856,(R (R Z7302 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z2983 124),(R (R Z5053 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1017 92),Z6412,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u39 (R Z1998 u37 37) 39),(R (R Z7407 u16 16) u80 80),(R u39 (R Z1998 u37 37) 39),(R u39 (R Z1998 u37 37) 39)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z173,(R (R Z5573 u56 56) u120 120),Z173,Z173⟩,⟨Z1179,Z6612,Z1179,Z1179⟩,⟨(R Z2267 u60 60),Z7572,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3395⟩,⟨⟨(R Z377 u16 16),Z6046,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6820,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u49 Z2523 49),Z3677⟩,⟨⟨(R Z564 u91 91),Z6218,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1752,(R (R Z7074 u16 16) u80 80),Z1752,Z1752⟩,(R u38 Z2753 38),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5218 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1033 92),Z6456,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2083,(R (R (R Z7427 u16 16) u80 80) u108 108),Z2083,Z2083⟩,Z3182⟩,⟨⟨Z190,(R (R Z5785 u56 56) u120 120),Z190,Z190⟩,⟨Z1204,(R (R Z6652 u108 108) u128 128),Z1204,Z1204⟩,⟨(R u109 Z2328 109),(R Z7734 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3491⟩,⟨⟨(R Z403 u80 80),Z6086,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1494 93),(R Z6856 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z6268 u108 108),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7154 u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z2834 u103 103) u120 120),Z4815⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5321,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z6538,Z1108,Z1108⟩,⟨Z2172,(R (R Z7456 u16 16) u80 80),Z2172,Z2172⟩,Z3263⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z5966,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1241,(R (R Z6716 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u45 Z2394 45),Z7785,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3550⟩,⟨⟨Z488,Z6132,Z488,Z488⟩,⟨(R u93 Z1531 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2604 113),Z3830⟩,⟨⟨Z883,(R (R Z6312 u16 16) u80 80),Z883,Z883⟩,⟨Z1833,Z7248,Z1833,Z1833⟩,Z2952,Z4942⟩⟩,⟨⟨⟨Z139,Z5417,Z139,Z139⟩,⟨Z1144,(R Z6574 u108 108),Z1144,Z1144⟩,⟨Z2235,(R (R Z7477 u16 16) u80 80),Z2235,Z2235⟩,Z3333⟩,⟨⟨Z347,Z6008,Z347,Z347⟩,⟨(R u92 Z1344 92),(R (R Z6784 u16 16) u80 80),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R (R Z2482 u108 108) u128 128),Z3617⟩,⟨⟨(R u27 Z524 27),(R (R Z6174 u16 16) u80 80),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u93 Z1583 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z2662 124),Z3881⟩,⟨⟨(R (R Z984 u81 81) u91 91),(R (R Z6344 u16 16) u80 80),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨(R Z1865 u108 108),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z2987 124),(R (R Z5073 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1021,(R Z6422 u108 108),Z1021,Z1021⟩,⟨(R u39 (R u38 Z2031 38) 39),(R (R Z7413 u16 16) u80 80),(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,Z3105⟩,⟨⟨Z177,(R (R Z5648 u56 56) u120 120),Z177,Z177⟩,⟨Z1184,Z6620,Z1184,Z1184⟩,⟨(R u109 Z2313 109),Z7646,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3417⟩,⟨⟨Z382,Z6056,Z382,Z382⟩,⟨(R u92 (R Z1460 u91 91) 92),Z6824,(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,(R u49 Z2528 49),Z3710⟩,⟨⟨Z574,Z6226,Z574,Z574⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7080 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R (R Z2781 u102 102) u120 120),Z4774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5243 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R Z6466 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2116 109),(R (R Z7432 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z5859 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1212,Z6662,Z1212,Z1212⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7748 u108 108),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3500⟩,⟨⟨(R u1 Z408 1),Z6094,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R (R Z6868 u108 108) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2576 49),Z3763⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6278,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R Z7181 u108 108),Z1821,Z1821⟩,(R (R Z2838 u103 103) u120 120),Z4824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5334,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,Z6546,Z1119,Z1119⟩,⟨(R Z2184 u108 108),(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3280⟩,⟨⟨Z308,Z5978,Z308,Z308⟩,⟨(R Z1253 u120 120),Z6744,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 Z2398 45),(R Z7818 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3575⟩,⟨⟨Z501,(R Z6144 u108 108),Z501,Z501⟩,⟨(R u29 (R u27 Z1554 27) 29),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,(R u113 Z2614 113),Z3848⟩,⟨⟨Z921,(R (R Z6320 u16 16) u80 80),Z921,Z921⟩,⟨Z1837,Z7259,Z1837,Z1837⟩,(R Z2968 u60 60),(R (R Z4975 u56 56) u120 120)⟩⟩,⟨⟨⟨Z148,Z5436,Z148,Z148⟩,⟨Z1148,Z6584,Z1148,Z1148⟩,⟨(R Z2239 u108 108),(R (R (R Z7482 u16 16) u80 80) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3352⟩,⟨⟨(R Z351 u103 103),Z6018,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u92 Z1349 92),(R (R Z6788 u16 16) u80 80),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3633⟩,⟨⟨Z539,Z6186,Z539,Z539⟩,⟨Z1606,Z7059,Z1606,Z1606⟩,(R Z2677 u120 120),Z3886⟩,⟨⟨Z989,Z6366,Z989,Z989⟩,⟨(R u38 Z1936 38),Z7341,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z2997,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5177 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z6432,Z1025,Z1025⟩,⟨(R u38 Z2041 38),(R (R Z7417 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z182,(R (R Z5739 u56 56) u120 120),Z182,Z182⟩,⟨Z1196,(R Z6636 u108 108),Z1196,Z1196⟩,⟨(R u109 Z2318 109),Z7658,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3439⟩,⟨⟨Z389,Z6068,Z389,Z389⟩,⟨(R u93 Z1486 93),(R Z6841 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2532 49),Z3726⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6244,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1765,Z7102,Z1765,Z1765⟩,(R Z2785 u102 102),Z4785⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5273 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z6476,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2144,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2144,Z2144⟩,Z3216⟩,⟨⟨Z244,Z5915,Z244,Z244⟩,⟨(R Z1224 u56 56),(R Z6672 u128 128),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2358 109),Z7757,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3527⟩,⟨⟨(R u65 Z446 65),(R (R Z6110 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1504 29),Z6920,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2586 49),Z3793⟩,⟨⟨Z750,Z6286,Z750,Z750⟩,⟨Z1825,(R (R Z7194 u16 16) u80 80),Z1825,Z1825⟩,Z2916,(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z6556,Z1128,Z1128⟩,⟨(R Z2188 u108 108),(R (R (R Z7467 u16 16) u80 80) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3319⟩,⟨⟨Z321,Z5990,Z321,Z321⟩,⟨(R u93 Z1286 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2420 109),Z3591⟩,⟨⟨Z509,Z6154,Z509,Z509⟩,⟨(R u29 (R u27 Z1564 27) 29),Z6976,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,Z2626,Z3866⟩,⟨⟨(R Z933 u81 81),(R (R Z6328 u16 16) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1848,(R (R Z7294 u16 16) u80 80),Z1848,Z1848⟩,(R u124 Z2973 124),Z5036⟩⟩,⟨⟨⟨Z161,(R (R Z5490 u56 56) u120 120),Z161,Z161⟩,⟨Z1158,Z6592,Z1158,Z1158⟩,⟨Z2244,Z7489,Z2244,Z2244⟩,Z3359⟩,⟨⟨Z356,(R Z6026 u128 128),Z356,Z356⟩,⟨(R u27 Z1377 27),Z6793,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3642⟩,⟨⟨Z547,Z6200,Z547,Z547⟩,⟨(R Z1630 u16 16),Z7064,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2708 113),Z4737⟩,⟨⟨Z995,Z6382,Z995,Z995⟩,⟨(R u38 (R Z1945 u37 37) 38),(R Z7380 u108 108),(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,(R Z3020 u60 60),(R (R Z5091 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z6402,Z1005,Z1005⟩,⟨(R u39 Z1987 39),(R (R Z7403 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z166,Z5550,Z166,Z166⟩,⟨Z1172,(R Z6604 u108 108),Z1172,Z1172⟩,⟨Z2257,(R Z7546 u108 108),Z2257,Z2257⟩,Z3375⟩,⟨⟨Z366,Z6036,Z366,Z366⟩,⟨(R (R u27 Z1385 27) u28 28),(R Z6811 u108 108),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,(R u113 Z2512 113),Z3671⟩,⟨⟨(R Z561 u91 91),Z6210,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1712,(R (R Z7070 u16 16) u80 80),Z1712,Z1712⟩,Z2734,(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5193,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1030 92),Z6442,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z7424 u16 16) u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,Z3158⟩,⟨⟨Z187,(R (R Z5770 u56 56) u120 120),Z187,Z187⟩,⟨Z1201,(R Z6646 u108 108),Z1201,Z1201⟩,⟨(R u109 Z2324 109),Z7673,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3467⟩,⟨⟨(R Z400 u80 80),Z6080,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1491 93),Z6850,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2553 113),Z3741⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6258,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7138 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u39 Z2807 39),Z4799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5309 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R Z6490 u128 128),Z1102,Z1102⟩,⟨Z2156,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2156,Z2156⟩,(R Z3259 u128 128)⟩,⟨⟨Z285,Z5960,Z285,Z285⟩,⟨Z1235,Z6696,Z1235,Z1235⟩,⟨(R u45 Z2385 45),(R Z7778 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3545⟩,⟨⟨Z483,Z6122,Z483,Z483⟩,⟨(R u93 Z1527 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2591 49),Z3800⟩,⟨⟨(R Z773 u80 80),(R (R Z6302 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1830,(R (R (R Z7201 u16 16) u80 80) u128 128),Z1830,Z1830⟩,(R u113 Z2934 113),(R (R Z4920 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5403,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R Z6568 u128 128),Z1140,Z1140⟩,⟨Z2209,(R (R (R (R Z7473 u16 16) u80 80) u108 108) u128 128),Z2209,Z2209⟩,Z3326⟩,⟨⟨Z334,(R Z6002 u108 108),Z334,Z334⟩,⟨Z1332,(R (R Z6780 u16 16) u80 80),Z1332,Z1332⟩,(R Z2457 u16 16),Z3614⟩,⟨⟨(R u27 Z518 27),Z6164,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u29 Z1569 29),(R Z7020 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2652 u60 60),Z3876⟩,⟨⟨Z968,(R (R Z6341 u16 16) u80 80),Z968,Z968⟩,⟨Z1857,(R (R Z7303 u16 16) u80 80),Z1857,Z1857⟩,(R u124 Z2984 124),(R (R Z5057 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5125 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z6414,Z1018,Z1018⟩,⟨(R u39 (R Z1999 u37 37) 39),(R (R Z7409 u16 16) u80 80),(R u39 (R Z1999 u37 37) 39),(R u39 (R Z1999 u37 37) 39)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z174,(R (R Z5582 u56 56) u120 120),Z174,Z174⟩,⟨Z1180,Z6614,Z1180,Z1180⟩,⟨(R Z2268 u60 60),Z7573,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3399⟩,⟨⟨(R Z378 u16 16),Z6050,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z6821,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,(R u49 Z2524 49),Z3680⟩,⟨⟨Z565,Z6220,Z565,Z565⟩,⟨Z1753,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1753,Z1753⟩,(R u38 Z2754 38),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5224,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,Z6458,Z1034,Z1034⟩,⟨(R u45 Z2084 45),(R (R Z7428 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3183⟩,⟨⟨Z191,(R (R Z5849 u56 56) u120 120),Z191,Z191⟩,⟨Z1206,Z6656,Z1206,Z1206⟩,⟨(R u45 Z2330 45),Z7735,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3495⟩,⟨⟨(R Z404 u80 80),Z6088,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1495 93),Z6857,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2557 113),Z3760⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6270,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1818,(R Z7156 u108 108),Z1818,Z1818⟩,(R Z2835 u120 120),Z4816⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5323 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z6540,Z1111,Z1111⟩,⟨Z2180,(R (R Z7458 u16 16) u80 80),Z2180,Z2180⟩,Z3267⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5970 u16 16) u80 80),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1249 u120 120),Z6719,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u45 Z2395 45),Z7787,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3566⟩,⟨⟨Z489,Z6134,Z489,Z489⟩,⟨(R u93 Z1533 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2605 113),Z3841⟩,⟨⟨Z894,(R (R Z6314 u16 16) u80 80),Z894,Z894⟩,⟨Z1834,(R Z7250 u108 108),Z1834,Z1834⟩,Z2956,(R (R Z4948 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5420,Z141,Z141⟩,⟨Z1145,(R Z6576 u108 108),Z1145,Z1145⟩,⟨(R Z2236 u108 108),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3335⟩,⟨⟨(R Z348 u103 103),Z6012,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u92 Z1345 92),(R (R Z6785 u16 16) u80 80),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R (R Z2483 u80 80) u108 108),Z3619⟩,⟨⟨Z525,Z6178,Z525,Z525⟩,⟨(R u93 Z1593 93),Z7055,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z2668 124),Z3883⟩,⟨⟨(R Z985 u81 81),Z6350,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1868 u108 108),Z7334,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2988 124),(R (R Z5074 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5172 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1022,(R Z6424 u108 108),Z1022,Z1022⟩,⟨(R u39 (R u38 Z2032 38) 39),(R (R Z7414 u16 16) u80 80),(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z178,(R (R Z5713 u56 56) u120 120),Z178,Z178⟩,⟨Z1191,Z6622,Z1191,Z1191⟩,⟨(R u109 Z2314 109),Z7647,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩,⟨⟨Z383,Z6062,Z383,Z383⟩,⟨(R u29 Z1473 29),Z6826,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2529 49),Z3719⟩,⟨⟨Z580,(R (R Z6234 u16 16) u80 80),Z580,Z580⟩,⟨(R (R Z1761 u97 97) u102 102),Z7083,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R Z2782 u120 120),Z4777⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5264 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R Z6468 u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z218 u37 37),(R (R Z5871 u56 56) u120 120),(R Z218 u37 37),(R Z218 u37 37)⟩,⟨Z1213,Z6664,Z1213,Z1213⟩,⟨(R u45 Z2335 45),(R Z7749 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3501⟩,⟨⟨Z429,Z6102,Z429,Z429⟩,⟨(R u93 Z1499 93),Z6869,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2577 49),Z3764⟩,⟨⟨(R Z745 u16 16),Z6280,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1822,Z7182,Z1822,Z1822⟩,(R Z2839 u103 103),Z4825⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5336 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1122,Z6548,Z1122,Z1122⟩,⟨(R Z2185 u108 108),(R (R Z7464 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3289 u56 56) u60 60)⟩,⟨⟨(R u39 Z309 39),Z5980,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z6749 u16 16) u80 80),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2409 109),(R Z7821 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3578⟩,⟨⟨(R Z506 u78 78),Z6146,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1555 29),Z6959,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2615 113),Z3852⟩,⟨⟨(R Z930 u81 81),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1838,(R Z7272 u108 108),Z1838,Z1838⟩,(R Z2969 u60 60),(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨Z158,Z5441,Z158,Z158⟩,⟨Z1149,Z6586,Z1149,Z1149⟩,⟨(R Z2240 u108 108),(R (R Z7484 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3353⟩,⟨⟨(R Z352 u103 103),Z6020,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,(R (R Z6789 u16 16) u80 80),Z1353,Z1353⟩,(R u49 Z2490 49),Z3637⟩,⟨⟨Z542,Z6194,Z542,Z542⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z7061 u108 108),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2681,Z3890⟩,⟨⟨Z990,Z6368,Z990,Z990⟩,⟨(R u38 Z1937 38),(R Z7355 u108 108),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2999,(R (R Z5086 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1026 92),Z6434,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u38 Z2045 38),(R (R Z7418 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z183,Z5741,Z183,Z183⟩,⟨Z1197,(R Z6638 u108 108),Z1197,Z1197⟩,⟨(R u109 Z2320 109),(R Z7660 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩,⟨⟨Z391,Z6070,Z391,Z391⟩,⟨(R u93 Z1487 93),Z6842,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2549 113),Z3729⟩,⟨⟨Z593,Z6246,Z593,Z593⟩,⟨(R u39 Z1770 39),Z7104,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2786 u102 102) u120 120),Z4788⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5292,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u81 81),Z6478,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2150,(R (R Z7447 u16 16) u80 80),Z2150,Z2150⟩,Z3234⟩,⟨⟨Z247,Z5939,Z247,Z247⟩,⟨Z1228,Z6676,Z1228,Z1228⟩,⟨(R u109 Z2361 109),(R Z7769 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3531⟩,⟨⟨Z455,(R (R Z6112 u16 16) u80 80),Z455,Z455⟩,⟨(R u29 Z1505 29),Z6923,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2587 49),Z3794⟩,⟨⟨Z767,(R Z6290 u128 128),Z767,Z767⟩,⟨Z1826,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1826,Z1826⟩,(R u113 Z2921 113),(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5376,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,Z6558,Z1132,Z1132⟩,⟨Z2189,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2189,Z2189⟩,Z3320⟩,⟨⟨Z328,Z5992,Z328,Z328⟩,⟨(R (R Z1304 u81 81) u91 91),Z6767,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,(R u109 Z2421 109),Z3594⟩,⟨⟨(R Z510 u78 78),Z6156,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6977,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,Z2628,Z3868⟩,⟨⟨(R Z934 u81 81),(R (R Z6330 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1850,(R (R Z7295 u16 16) u80 80),Z1850,Z1850⟩,(R u124 Z2975 124),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R Z5504 u56 56) u120 120),Z162,Z162⟩,⟨Z1160,Z6594,Z1160,Z1160⟩,⟨Z2246,(R Z7494 u108 108),Z2246,Z2246⟩,Z3361⟩,⟨⟨Z359,(R Z6028 u128 128),Z359,Z359⟩,⟨(R u27 Z1380 27),Z6794,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u113 Z2506 113),Z3644⟩,⟨⟨Z551,Z6202,Z551,Z551⟩,⟨(R (R Z1631 u16 16) u28 28),Z7065,(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,(R u113 Z2714 113),Z4741⟩,⟨⟨Z996,Z6386,Z996,Z996⟩,⟨(R u38 (R Z1946 u37 37) 38),(R (R Z7382 u108 108) u128 128),(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,(R u124 Z3026 124),(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5116 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1008,Z6404,Z1008,Z1008⟩,⟨(R u39 Z1994 39),(R (R Z7405 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R Z3051 u91 91)⟩,⟨⟨Z167,Z5566,Z167,Z167⟩,⟨Z1175,Z6606,Z1175,Z1175⟩,⟨Z2264,Z7568,Z2264,Z2264⟩,Z3382⟩,⟨⟨Z369,Z6038,Z369,Z369⟩,⟨(R u124 (R u92 Z1452 92) 124),Z6812,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,(R u113 Z2515 113),Z3674⟩,⟨⟨(R Z562 u91 91),Z6212,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u38 Z1723 38),(R (R Z7072 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u38 Z2742 38),(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,(R Z6446 u128 128),Z1031,Z1031⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7425 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3169⟩,⟨⟨Z188,Z5772,Z188,Z188⟩,⟨Z1202,(R Z6648 u108 108),Z1202,Z1202⟩,⟨(R u109 Z2325 109),Z7675,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3488⟩,⟨⟨(R Z401 u80 80),Z6082,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1492 93),Z6851,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨Z618,Z6262,Z618,Z618⟩,⟨(R (R Z1814 u97 97) u103 103),Z7143,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2828,Z4802⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5313,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1106,Z6534,Z1106,Z1106⟩,⟨Z2157,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2157,Z2157⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5962,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1238,(R Z6706 u128 128),Z1238,Z1238⟩,⟨(R u45 Z2386 45),(R Z7779 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3546⟩,⟨⟨(R Z484 u14 14),Z6124,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 Z1528 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2602 113),Z3808⟩,⟨⟨(R Z774 u80 80),(R (R Z6304 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1831,(R Z7231 u108 108),Z1831,Z1831⟩,Z2942,(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5413 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,Z6570,Z1142,Z1142⟩,⟨Z2212,(R (R Z7474 u16 16) u80 80),Z2212,Z2212⟩,Z3327⟩,⟨⟨Z340,(R Z6004 u108 108),Z340,Z340⟩,⟨(R u92 Z1335 92),(R (R Z6781 u16 16) u80 80),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R Z2458 u16 16),Z3615⟩,⟨⟨Z519,Z6170,Z519,Z519⟩,⟨(R u93 Z1581 93),Z7037,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2653 u56 56) u60 60),Z3877⟩,⟨⟨Z972,(R (R Z6342 u16 16) u80 80),Z972,Z972⟩,⟨Z1860,(R (R Z7304 u16 16) u80 80),Z1860,Z1860⟩,(R u124 Z2985 124),(R (R Z5067 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5141 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z6416,Z1019,Z1019⟩,⟨(R u39 (R Z2001 u37 37) 39),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u39 (R Z2001 u37 37) 39),(R u39 (R Z2001 u37 37) 39)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z175,(R (R Z5583 u56 56) u120 120),Z175,Z175⟩,⟨Z1181,Z6616,Z1181,Z1181⟩,⟨(R u45 Z2305 45),(R Z7612 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3401⟩,⟨⟨(R Z379 u16 16),Z6052,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z6822 u108 108),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R u49 Z2525 49),Z3684⟩,⟨⟨Z567,Z6222,Z567,Z567⟩,⟨Z1754,(R (R Z7076 u16 16) u80 80),Z1754,Z1754⟩,Z2769,Z4768⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5228,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1035 92),Z6460,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u45 Z2089 45),(R (R Z7429 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z192,(R (R Z5853 u56 56) u120 120),Z192,Z192⟩,⟨Z1207,Z6658,Z1207,Z1207⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7736,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3496⟩,⟨⟨(R Z405 u80 80),Z6090,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1496 93),(R Z6863 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2558 113),Z3761⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6272,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1819,(R (R Z7173 u16 16) u80 80),Z1819,Z1819⟩,(R (R Z2836 u103 103) u120 120),Z4820⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5329,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1113,(R Z6542 u108 108),Z1113,Z1113⟩,⟨Z2182,(R (R Z7459 u16 16) u80 80),Z2182,Z2182⟩,Z3268⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5972 u16 16) u80 80),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1250 u120 120),Z6736,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7792,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3570⟩,⟨⟨Z499,Z6138,Z499,Z499⟩,⟨(R u93 Z1535 93),(R (R Z6942 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2612 113),Z3843⟩,⟨⟨(R Z906 u17 17),(R (R Z6316 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1835,Z7251,Z1835,Z1835⟩,Z2965,(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨Z146,Z5421,Z146,Z146⟩,⟨Z1146,Z6578,Z1146,Z1146⟩,⟨(R Z2237 u108 108),(R (R Z7479 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3339⟩,⟨⟨(R Z349 u103 103),Z6014,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u92 Z1347 92),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3620⟩,⟨⟨(R u27 Z528 27),Z6182,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u93 Z1594 93),Z7056,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 Z2669 124),Z3884⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z6354,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R Z1869 u108 108),(R Z7336 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2989,(R (R Z5077 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),Z35,Z35⟩,⟨(R u92 Z1023 92),Z6426,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u39 (R u38 Z2034 38) 39),(R (R Z7415 u16 16) u80 80),(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z179,Z5716,Z179,Z179⟩,⟨Z1193,(R Z6630 u108 108),Z1193,Z1193⟩,⟨(R u109 Z2316 109),(R Z7653 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434⟩,⟨⟨Z385,Z6064,Z385,Z385⟩,⟨(R u29 Z1483 29),Z6827,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2530 49),Z3722⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6238,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1762 u97 97),(R Z7088 u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2783 u102 102) u120 120),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5266,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z6470,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2133 u97 97),(R (R Z7444 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3209⟩,⟨⟨(R u65 Z221 65),Z5883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,Z6666,Z1215,Z1215⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7752 u108 108),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3505⟩,⟨⟨(R u65 Z434 65),Z6106,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z6901,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2578 49),Z3765⟩,⟨⟨(R Z747 u16 16),Z6282,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1823,(R Z7187 u128 128),Z1823,Z1823⟩,(R u49 Z2895 49),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5342,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,Z6552,Z1125,Z1125⟩,⟨(R Z2186 u108 108),(R (R Z7465 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3317⟩,⟨⟨(R u39 Z310 39),Z5982,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1261 29),Z6752,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2411 109),Z3579⟩,⟨⟨(R Z507 u78 78),Z6148,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1556 29),Z6973,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2616 113),Z3854⟩,⟨⟨(R Z931 u81 81),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1845,(R Z7274 u108 108),Z1845,Z1845⟩,(R Z2970 u60 60),Z5014⟩⟩,⟨⟨⟨Z159,(R (R Z5460 u56 56) u120 120),Z159,Z159⟩,⟨Z1154,Z6588,Z1154,Z1154⟩,⟨Z2241,(R (R Z7486 u16 16) u80 80),Z2241,Z2241⟩,Z3355⟩,⟨⟨Z353,Z6022,Z353,Z353⟩,⟨Z1358,(R (R Z6791 u16 16) u80 80),Z1358,Z1358⟩,(R u49 Z2492 49),Z3639⟩,⟨⟨Z543,Z6196,Z543,Z543⟩,⟨(R Z1628 u28 28),Z7062,(R Z1628 u28 28),(R Z1628 u28 28)⟩,(R u49 Z2682 49),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z992,(R Z6374 u108 108),Z992,Z992⟩,⟨(R u38 Z1940 38),(R Z7377 u108 108),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u27 Z3012 27),(R (R Z5087 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z6436,Z1027,Z1027⟩,⟨Z2074,(R (R Z7419 u16 16) u80 80),Z2074,Z2074⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z184,(R (R Z5748 u56 56) u120 120),Z184,Z184⟩,⟨Z1198,(R Z6640 u108 108),Z1198,Z1198⟩,⟨(R u109 Z2321 109),(R Z7667 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3463⟩,⟨⟨Z392,(R Z6074 u108 108),Z392,Z392⟩,⟨(R u93 Z1488 93),Z6843,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2550 113),Z3730⟩,⟨⟨(R u92 Z594 92),Z6248,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1789 u33 33),(R Z7106 u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2787,Z4789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5294 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z6482,Z1095,Z1095⟩,⟨Z2151,(R (R Z7449 u16 16) u80 80),Z2151,Z2151⟩,Z3235⟩,⟨⟨(R u38 Z263 38),Z5954,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1229,Z6680,Z1229,Z1229⟩,⟨Z2382,Z7770,Z2382,Z2382⟩,Z3538⟩,⟨⟨Z459,Z6114,Z459,Z459⟩,⟨(R u29 Z1507 29),(R Z6925 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2588 49),Z3795⟩,⟨⟨Z768,(R (R Z6294 u16 16) u80 80),Z768,Z768⟩,⟨Z1827,(R (R Z7198 u16 16) u80 80),Z1827,Z1827⟩,(R u113 Z2927 113),(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5378 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,Z6560,Z1133,Z1133⟩,⟨Z2197,(R (R (R Z7470 u16 16) u80 80) u108 108),Z2197,Z2197⟩,Z3323⟩,⟨⟨Z329,Z5994,Z329,Z329⟩,⟨Z1307,Z6773,Z1307,Z1307⟩,(R u109 Z2424 109),Z3595⟩,⟨⟨(R Z511 u78 78),Z6158,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 (R u27 Z1566 27) 29),(R Z7002 u108 108),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,(R (R Z2649 u56 56) u60 60),Z3873⟩,⟨⟨Z936,(R (R Z6334 u16 16) u80 80),Z936,Z936⟩,⟨Z1851,(R (R Z7298 u16 16) u80 80),Z1851,Z1851⟩,(R u124 Z2976 124),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R Z5505 u56 56) u120 120),Z163,Z163⟩,⟨Z1165,Z6596,Z1165,Z1165⟩,⟨Z2249,Z7506,Z2249,Z2249⟩,Z3366⟩,⟨⟨Z360,Z6030,Z360,Z360⟩,⟨(R (R u27 Z1381 27) u28 28),(R Z6799 u108 108),(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,(R u113 Z2507 113),Z3647⟩,⟨⟨Z556,Z6204,Z556,Z556⟩,⟨(R u92 Z1637 92),Z7066,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u113 Z2719 113),Z4745⟩,⟨⟨Z999,Z6390,Z999,Z999⟩,⟨(R u38 (R Z1948 u37 37) 38),(R (R Z7398 u16 16) u80 80),(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,(R u124 Z3028 124),(R (R Z5100 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25986 ok25986)
