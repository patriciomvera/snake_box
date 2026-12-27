import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 12416508041) (lf 109961632350236) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 1080980466318344270) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 118756651761676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13490004101) (lf 1080971123422527516) (lf 13490004101) (lf 13490004101)) (node (lf 167133284139052) (lf 8265105202209998159902) (lf 167133284139052) (lf 167133284139052)) (node (lf 121510599237781) (lf 698140415144149006) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194665) (lf 9076770944255903072278) (lf 7584194665) (lf 7584194665))) (node (node (lf 5704687637) (lf 878307492667850806) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 9371810776238875213870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 828753601303609382) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 134155988795496) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663780156267462668) (lf 1144030866671910996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 8265060179407863906358) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 16846340214) (lf 1925349) (lf 1925349)) (lf 3440925))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 117658213859356) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 123159664394326) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 9530015758) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217805837) (lf 10603749406) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 810742496161595436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 698140415546802196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 8707836070477622345764) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563219) (lf 1080971125838446656) (lf 2080563219) (lf 2080563219)) (node (lf 105565532897460) (lf 123156980039726) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 1130537658029604902) (lf 6241820749) (lf 6241820749)) (lf 2089087)) (node (node (lf 15100797085) (lf 16912769148) (lf 15100797085) (lf 15100797085)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 8707502788712033533960) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3211639) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 95668115193886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 138005084799003) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 9002839851673342902292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 112161729380396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1098963531162615828) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 118759604551736) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963857191810515078) (lf 13423108168) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 7822320306140008218676) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 138001997414468) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389533761)) (node (node (lf 10773132750418740527108) (lf 9371657643955939688476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 9371900858127027437632) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611172) (lf 8707610875103090622472) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3342721) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 8265006123018195828766) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929188018558074372242) (lf 1130534357481406472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735783) (lf 9076545764274534137878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171593) (lf 1135002771931029550) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123407855638) (lf 810743595673223214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1071941933532561430) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 16509747268) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1261056275651919880) (lf 117653516173379) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389107741) (lf 9371909858729212428340) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111)) (lf 3211529)) (node (node (lf 10847144907794593103878) (lf 8264952078723155656732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 117661166649416) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 135249057988616) (lf 16040911047) (lf 16040911047)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 15637880997) (lf 9298077833243826683932) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 14362001486) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 8707836057283482812428) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 1134992876326379548) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 828747553117241358) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 7305739405685070168100) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283283) (lf 963877534855512118) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 112161863598126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 891803996086911014) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 135255768875116) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1144014369366589494) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130538760896692312) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 131951865233436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153092) (lf 138552827412566) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792233005) (lf 127552879132686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988683) (lf 783720904101576748) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740181) (lf 9371756731943835041836) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 1130494775867523092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 11140628518) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 1007679) (lf 139649654702126) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 891813891691561016) (lf 6241755165) (lf 6241755165)) (lf 1148555360443678942)) (node (node (lf 1843357) (lf 17046683715) (lf 1843357) (lf 1843357)) (node (lf 532543) (lf 9298077853035035983936) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 7969660047360073564168) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 738671712145571973) (lf 3187075) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8707709974640019669132) (lf 8855247890182446678046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 747682759421771784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 127553281785876) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863667727) (lf 1144008871808360492) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 9298113870836938735660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 828744803063103510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298262528114529304756) (lf 8560262128882793775160) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026205551422750854) (lf 1144024269602144328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 118755510911044) (lf 8523620447) (lf 8523620447)) (lf 1729451533659799616)) (node (node (lf 12148121765) (lf 9297933718055750565916) (lf 12148121765) (lf 12148121765)) (node (lf 46734412128261) (lf 9298122889031309770816) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 891787497708224520) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 9371810767442782191646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 698139315498287116) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 10066886678) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 7379517380278345973806) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687700) (lf 828752501791981604) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805189939383) (lf 127556637229126) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269787) (lf 639043) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 138550545711156) (lf 16980123837) (lf 16980123837)) (node (lf 6510338137) (lf 1107994370387132486) (lf 6510338137) (lf 6510338137)) (lf 3178765)) (node (node (lf 11745419399) (lf 8264961085922410414108) (lf 11745419399) (lf 11745419399)) (node (lf 1035937878814244998) (lf 139651399532616) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 6789077436038792790028) (lf 15503777959) (lf 15503777959)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 127555698213028) (lf 10469621788) (lf 127555698213028) (lf 127555698213028)) (node (lf 127556839325832) (lf 16912449614) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 6789077437138304417806) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 878301993499017246) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 9372026940224896368670) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1130512367651176462) (lf 1761367) (lf 1761367)) (node (lf 16175186152) (lf 11006410788) (lf 16175186152) (lf 16175186152))) (node (node (lf 117110136283269) (lf 1135007169977540662) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 8855392014166615818286) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 972868789379727398) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276)) (node (node (lf 10551960982613777399830) (lf 15033172035) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 117659958689846) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130537662458789992) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 6641602572536254922782) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871693) (lf 138553498501216) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 7969669061156398088212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13758472325) (lf 900827139401121836) (lf 13758472325) (lf 13758472325)) (node (lf 103916265447589) (lf 7527136367765052981292) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 137998641954836) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724936101521842143284) (lf 118758396592166) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 100615985488019) (lf 1144021520621748288) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 9371765743541136310324) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 972878684984377400) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 12953575609) (lf 1008911876090347584) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 7305586267904576503816) (lf 7852564517) (lf 7852564517)) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 3154468879) (lf 8264961087021922041886) (lf 3154468879) (lf 3154468879)) (node (lf 7718232147) (lf 85221278515208) (lf 7718232147) (lf 7718232147)) (node (lf 1957999) (lf 9002983966861419020308) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 900815587818102830) (lf 10671480971) (lf 10671480971)) (node (lf 65425170178103) (lf 9298122878036193493036) (lf 65425170178103) (lf 65425170178103)) (node (lf 53332287348821) (lf 891797948437413910) (lf 53332287348821) (lf 53332287348821)) (node (lf 65428660084791) (lf 13288128580) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3825393673) (lf 13691543628) (lf 3825393673) (lf 3825393673)) (node (lf 4362575917) (lf 12080234548) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 138004682096708) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 15369412773) (lf 8264925057125391384604) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 108860778528776) (lf 7986798663) (lf 7986798663)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 900805692213452828) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 112160789856286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 828747552983023628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374702) (lf 9002902903167637831702) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8264961095818015064110) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 11006148635) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 135253218738246) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302683) (lf 963886874261880899) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 16846225512) (lf 123709958095064) (lf 123709958095064)) (lf 3211535)) (node (node (lf 15503515783) (lf 7896071240443822080028) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964805) (lf 116561923440716) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551800420) (lf 90169349013516) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 131955623329876) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 91268994875406) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 954849988058832926) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 6715398563727063498796) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 1130531059349127182) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852679251) (lf 129753378816036) (lf 7852679251) (lf 7852679251))) (node (node (lf 954862087049461892) (lf 954868679756505152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 8265105211006091182126) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1130533259983028262) (lf 6510321749) (lf 6510321749)) (lf 1139548161054703804)) (node (node (lf 14966579351) (lf 16107044931) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 131953610063926) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1108016360619688046) (lf 1990819) (lf 1990819)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 8264916051025648255006) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 139654889193596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 828743699860488212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95118293049477) (lf 1080958476085649452) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 105564659515436) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 972862741596012564) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 135251071254566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532423) (lf 963880277192015939) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 8855301945472603127860) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 1071957876786708536) (lf 14832803997) (lf 14832803997)) (lf 8523751521)) (node (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 7449468943) (lf 7527136360068471586846) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 10402988040) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 7305658333195195957270) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 11745353871) (lf 1080971124630487086) (lf 11745353871) (lf 11745353871)) (node (lf 30239992635415) (lf 138550008840236) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 972862741730230294) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390070) (lf 15570108484) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5972860937) (lf 1135019269370642508) (lf 5972860937) (lf 5972860937)) (node (lf 4094074909) (lf 9298113875234985246772) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 13288824902) (lf 15101321431) (lf 15101321431)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 7379508363183486566428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 9372081002112122585152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 127552476479496) (lf 16577798375) (lf 16577798375)) (lf 3342661))) (node (node (node (lf 1188989884648439812) (lf 954848888547205148) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7583834157) (lf 1144001175227056158) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400518164) (lf 16845471756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946281) (lf 130851950936086) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946329093) (lf 1144013272338382900) (lf 1946329093) (lf 1946329093)) (node (lf 135801968418967) (lf 7527136368864564609070) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 972867689868099620) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 130856380121176) (lf 1024123) (lf 1024123))) (node (node (lf 10478020865789331144716) (lf 14227767363) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 16846274670) (lf 827427) (lf 827427)) (lf 3408153)) (node (node (lf 8486322024707295297670) (lf 9298023790048298139676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 9371954907919625748556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551784008) (lf 7969822179145682452492) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 15637880999) (lf 7822338307344378200092) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745161) (lf 14227767374) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145189) (lf 127552744914956) (lf 16175145189) (lf 16175145189))) (node (node (lf 13490004101) (lf 10940022812) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 8855401012569777553438) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 738675560569667598) (lf 134704738771093) (lf 134704738771093)) (node (lf 925805) (lf 6789149506826970382372) (lf 925805) (lf 925805))) (node (node (lf 46732801187861) (lf 900827140072210486) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8855337970971087274030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130504672680280102) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 135255500439656) (lf 2089211) (lf 2089211))) (node (node (lf 10537312397) (lf 1080981565829988419) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 112162400469046) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130531064315183192) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 9371909845535072895004) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 108861181181966) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997285959254020) (lf 13087522846) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93091568025198314593337364) (lf 7822230229749414133804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 675621316220600340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 101166210285606) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 12885426211) (lf 3691175955) (lf 3691175955)) (node (lf 516157) (lf 131953073193006) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941)) (lf 8523800687)) (node (node (lf 1581215) (lf 16912449603) (lf 1581215) (lf 1581215)) (node (lf 9371810785588483047582) (lf 7896125303430559924288) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852597349) (lf 5534689829625983565832) (lf 7852597349) (lf 7852597349)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 7084360459103108497438) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339946054) (lf 698134917183275016) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590605) (lf 9932668948) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 1135001672419401772) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759972) (lf 1008900880974069804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 738675561106538518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 127555697705016) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851410) (lf 13422362691) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 109963242962996) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1269828) (lf 1826911) (lf 1826911)) (lf 8389402689)) (node (node (lf 10773348923200854310916) (lf 7895981168451274506268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 101164197019656) (lf 1892455) (lf 1892455)) (lf 3211577))) (node (node (node (lf 11208302727) (lf 711654507528044572) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 8855301933377975222302) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 1098963530357309448) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 101165136543766) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155209) (lf 1144009973803499566) (lf 1155209) (lf 1155209)) (node (lf 93696104703966975552176150) (lf 8264952088618760306734) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441764553) (lf 1130534358420930582) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323415) (lf 1044953867785797700) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261056277933637652) (lf 117660831105102) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953559221) (lf 123157382692916) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 1130531063107223622) (lf 17114587295) (lf 17114587295)) (lf 3227913)) (node (node (lf 10847144912192639614982) (lf 98966515908636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044231) (lf 123158724870216) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 8560262102494514708488) (lf 16040911015) (lf 16040911015)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 15637717129) (lf 9371864809538799108124) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906121) (lf 15033172046) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 8781623033578455236620) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 1144000075715338268) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 9371954882630858309662) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109332) (lf 1130504671069667342) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507124990184) (lf 101166076067876) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1008901980485697582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1130512369261789222) (lf 1728715) (lf 1728715)) (lf 8389566573)) (node (node (lf 34636696838159) (lf 1135024762163740739) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 116560447045686) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 138548935098396) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 139652339056726) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016824881924623630630956) (lf 130851414065166) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758472331) (lf 878297596391964716) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 7084369473998944649260) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 828747553519894548) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 972868784883269670) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 30238650327059) (lf 1135012667535679552) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 819754093462863924) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 1130512370469748792) (lf 8389369885) (lf 8389369885)) (lf 1148555360443678910)) (node (node (lf 15101075613) (lf 17047249022) (lf 15101075613) (lf 15101075613)) (node (lf 4362575929) (lf 9371864829330008408128) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 8707529810309797806088) (lf 7315693637) (lf 7315693637)) (lf 3178801))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 98966650126366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 129752305074196) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 810743601377476654) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 9371900847131911159852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1130504671606538262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041811574325428) (lf 8781623057767711047736) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1543675913) (lf 963882476215304259) (lf 1543675913) (lf 1543675913)) (node (lf 2056347) (lf 9298077846437966217268) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 138003205521476) (lf 6510338079) (lf 6510338079)) (lf 1729450434148171840)) (node (node (lf 11611185285) (lf 6715398554930970476572) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 9371909865326282195008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 9127362568) (lf 7047274535) (lf 7047274535)) (lf 3473723))) (node (node (node (lf 13355835527) (lf 810737553593761820) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 109961766567966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 698140415009931276) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788374758) (lf 972859988790247446) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 819750794927980590) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374647496) (lf 90170355908644) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280365782) (lf 129755660517446) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 237595) (lf 1597518) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 1130538759688732742) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195149)) (node (node (lf 15503581351) (lf 100066027552796) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1008918473160114252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 82472767504396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 127554490237064) (lf 7896161312436369653788) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044953874296258696) (lf 17046683726) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726091) (lf 82472901722126) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 900806791725080606) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 138549069316126) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 10403037198) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175169768) (lf 108862657576996) (lf 16175169768) (lf 16175169768))) (node (node (lf 810733704834072708) (lf 1144014371850010678) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 116559910174766) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1130522264866586662) (lf 1663131) (lf 1663131)) (lf 139104664527069)) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 9371909859828724056118) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1108013062084804712) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 7084324430306089467934) (lf 7315234853) (lf 7315234853)) (node (lf 129757137707210) (lf 139653010145376) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127639757) (lf 90169885884436) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11611119757) (lf 918841537910636588) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447573) (lf 7822284272944942678060) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653084887) (lf 891797948303196180) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576213) (lf 127554489745446) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 918844288233209928) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 7822284277342989189172) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1130522266074546232) (lf 15101304989) (lf 15101304989)) (lf 8523849841)) (node (node (lf 319523) (lf 7084261378811794538524) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 1080969471202017344) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 82472499068936) (lf 6778560549) (lf 6778560549)) (lf 3195187))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 4228243495) (lf 8855256897381701435422) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 137997836648456) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574799) (lf 6789140491931134230550) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11745222795) (lf 900827139535339566) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 123156845821996) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 10403102742) (lf 5973401685) (lf 5973401685)) (node (lf 69826975162455) (lf 972886377069330500) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5972877321) (lf 13690830915) (lf 5972877321) (lf 5972877321)) (node (lf 4362575901) (lf 7896161325630509187124) (lf 4362575901) (lf 4362575901)) (node (lf 8523604047) (lf 134150821412932) (lf 8523604047) (lf 8523604047)) (lf 3219847)) (node (node (lf 15369281669) (lf 95667980976156) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 9372026958916594040896) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 7969885227341442498568) (lf 7986798631) (lf 7986798631)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 918841536836894748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362461229) (lf 963857187447881758) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400632852) (lf 85221546950668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788341934) (lf 118757322850326) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 8855256906177794457646) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 11007123492) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 8560262136579375169606) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269907) (lf 1080980466318344259) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 7896071254737473241142) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 15838961772) (lf 843877) (lf 843877)) (lf 3244303)) (node (node (lf 100617059360903) (lf 8265006121918684200988) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 117661435084876) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 7969732107153134878732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 9298113862040845713436) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 9372026969911710318676) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 101164599672846) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 954870333990141982) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864357) (lf 8264925065921484406828) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 1071941932995690510) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 954870336271843392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 117659421818926) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 1071947981182058534) (lf 6510321741) (lf 6510321741)) (lf 1139548161054572732)) (node (node (lf 8191210140077751713934) (lf 16107724912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (node (lf 1597603) (lf 1130538762373087342) (lf 1597603) (lf 1597603)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 137998641618964) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823917) (lf 7305739396888977145876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835717) (lf 1080971124496269356) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 9298023798844391161900) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1130531059751780372) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 12348588088) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 963880284506996808) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 105565196386356) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 1130534360702631992) (lf 16980353229) (lf 16980353229)) (lf 8523751489)) (node (node (lf 1400995) (lf 8855148809891132719132) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 8855392024062220468288) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413)) (lf 3506485))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 864777995108745246) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 16845438984) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 91269531746326) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783713206178758790) (lf 11678277678) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 972859991139221526) (lf 6510288981) (lf 6510288981)) (node (lf 13798700558169410289718) (lf 15838576708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5973155861) (lf 1144026463994478659) (lf 5973155861) (lf 5973155861)) (node (lf 8389107765) (lf 9371900851529957670964) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 13288562758) (lf 17114603743) (lf 17114603743)) (lf 3482023)) (node (node (lf 1368103) (lf 7527082315773431414812) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 112163608428616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 129751499767816) (lf 15638257863) (lf 15638257863)) (lf 3162439))) (node (node (node (lf 1122439) (lf 954870333855924252) (lf 1122439) (lf 1122439)) (node (lf 167130062766124) (lf 8855392005370522796062) (lf 167130062766124) (lf 167130062766124)) (node (lf 134704738771155) (lf 1044920335097200652) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211053) (lf 134150485868566) (lf 7584211053) (lf 7584211053))) (node (node (lf 3557007381) (lf 1144013269854871604) (lf 3557007381) (lf 3557007381)) (node (lf 105015642742935) (lf 7822284274044454305838) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 1071946881670430756) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 134154915053656) (lf 1040507) (lf 1040507))) (node (node (lf 10478164980977407000588) (lf 14228676692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 9298023804341949300790) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 16375832692) (lf 843843) (lf 843843)) (lf 3424537)) (node (node (lf 12416508069) (lf 9371810766343270563868) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 131955086458956) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 8707691942095406694412) (lf 132506789404873) (lf 132506789404873)) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3539287) (lf 155659) (lf 155659)) (node (lf 15637733513) (lf 8265060165114212745244) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 1008923970718318670) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 129751768203276) (lf 15638241481) (lf 15638241481))) (node (node (lf 1646729) (lf 10469531676) (lf 1646729) (lf 1646729)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716114) (lf 747682759824424974) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 925801) (lf 91270471270436) (lf 925801) (lf 925801))) (node (node (lf 99516339626131) (lf 107214598160438) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 91269867536422) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 130857722298476) (lf 2056435) (lf 2056435))) (node (node (lf 103914386137229) (lf 14362632278) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 1008906378532208694) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1071975468972752984) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 123155772080156) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 9298239994716249522262) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 7969885230639977381902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121270128132100) (lf 1134993975838007326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593222676) (lf 8264952087519248678956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511405016791359471638) (lf 738675560972320788) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056519836713138) (lf 7969822193439333613606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 12886237248) (lf 3691241495) (lf 3691241495)) (node (lf 1007677) (lf 9298239972726016966702) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 101165472186424) (lf 6241820701) (lf 6241820701)) (lf 115457101795695841518534718)) (node (node (lf 1843359) (lf 16913031292) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3342711) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 810734799580200990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423038629232654) (lf 698139315229851656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127590573) (lf 108861583835156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863536651) (lf 1135014320024813612) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 747682760361295894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 129754720993336) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870385950048390) (lf 13423370312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 7822338320538517733428) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 2056260) (lf 6510338135) (lf 6510338135)) (lf 7584096321)) (node (node (lf 10773348927598900822020) (lf 8264916049926136627228) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 8855401031261475225664) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 7969822176946659196936) (lf 7449944167) (lf 7449944167)) (lf 3277113))) (node (node (node (lf 13355786375) (lf 878288799225069596) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 105563719991326) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 1107970729612066824) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735727) (lf 7969822184643240591382) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9530605704) (lf 1144009971319988270) (lf 9530605704) (lf 9530605704)) (node (lf 93696104730989123407757334) (lf 98967723868206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509769) (lf 1098963531296833558) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 1098997064119550020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261056277933637640) (lf 131948912164931) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953559213) (lf 9371954894725486215220) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621446814) (lf 1071965573368102982) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293449)) (node (node (lf 88859811120685952352403462) (lf 9371756723147742019612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 131954818023496) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 5534689831825006821388) (lf 16577781959) (lf 16577781959)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 1008892084881047580) (lf 15637880969) (lf 15637880969)) (node (lf 127557845983430) (lf 1144037459110920270) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449976939) (lf 81373390077966) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 1144021518205829148) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 131951999451166) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 137998239301646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507124990184) (lf 7969822192339821985828) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 11677581358) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 11141341222) (lf 2056403) (lf 2056403)) (lf 8389566557)) (node (node (lf 10551816850382935736334) (lf 1144031961552699459) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 8265105215404137693238) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1071984265065775208) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 3020251173) (lf 139648446742556) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285601153036) (lf 9372081014206750490710) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 6789077440436839301140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 810742501865848876) (lf 10537246853) (lf 10537246853)) (node (lf 134702322573477) (lf 7822239236948668891180) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 828743703551475732) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936101522781667380) (lf 108862791794726) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 47832447049751) (lf 1135014321366990912) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 8264961099116549947444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 12349300792) (lf 15101305045) (lf 15101305045)) (lf 1148555360443547838)) (node (node (lf 1843393) (lf 1144052852273938499) (lf 1843393) (lf 1843393)) (node (lf 532541) (lf 954868679756595264) (lf 532541) (lf 532541)) (node (lf 7315693605) (lf 6124994647185017716744) (lf 7315693605) (lf 7315693605)) (lf 3211569))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 135249863294996) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105863866925062) (lf 878300895061114926) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1499191) (lf 8855401020266358947884) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 85222218039318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 9002983986652628320312) (lf 2023543) (lf 2023543))) (node (node (lf 3825393685) (lf 1080976068271767619) (lf 3825393685) (lf 3825393685)) (node (lf 9224227824150015983770) (lf 954862082686828596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 138004279394372) (lf 6376054863) (lf 6376054863)) (lf 3162371)) (node (node (lf 15369347237) (lf 7084333436405832597532) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 123158187999296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 972852292208853000) (lf 7449927751) (lf 7449927751)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 864776894858919964) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 7896125284738862252062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017710) (lf 108861718052886) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161191059) (lf 954862087988478004) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 7822239238048180518958) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687688) (lf 891802896575283236) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365750) (lf 130855172161606) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 253979) (lf 138546787237955) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 9372080995515052818484) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 14496784472) (lf 15101321433) (lf 15101321433)) (lf 3293453)) (node (node (lf 12282290311) (lf 864776895597117468) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575395639430) (lf 13690847308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 7969669056758351577100) (lf 1908841) (lf 1908841)) (lf 3539277)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 127555698213000) (lf 8265096193911231774748) (lf 127555698213000) (lf 127555698213000)) (node (lf 127557845983368) (lf 117661971955796) (lf 127557845983368) (lf 127557845983368)) (node (lf 15906726059) (lf 8781325797102559870990) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 86866653634590) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 139648580960286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 16845488142) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 118758262374436) (lf 1990771) (lf 1990771))) (node (node (lf 954848892909928580) (lf 918841539252813888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543157) (lf 9298113871936450363438) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 1044926383417786406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139104664527037)) (node (node (lf 10671546511) (lf 1135030259721961539) (lf 10671546511) (lf 10671546511)) (node (lf 17114341567) (lf 123157516910646) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1130538761970434152) (lf 1925283) (lf 1925283)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 4094009357) (lf 7822194193255813709854) (lf 4094009357) (lf 4094009357)) (node (lf 120960038027404) (lf 138554572243056) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104127639725) (lf 6789149498030877360148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758603405) (lf 954857684640227372) (lf 13758603405) (lf 13758603405)) (node (lf 134702859493557) (lf 7896071249239915102252) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881943) (lf 10403086356) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 129753513033766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 109956397858883) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 7896071253637961613364) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1130531062167699512) (lf 14832804045) (lf 14832804045)) (lf 8523849825)) (node (node (lf 417827) (lf 711654508266242076) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 12885540928) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 7969669054559328321544) (lf 15906709733) (lf 15906709733)) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 3154436111) (lf 100066161770526) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 891797947497889800) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 90170020102166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671480967) (lf 954858784151855150) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508519) (lf 131952938975276) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 16845553686) (lf 6510288983) (lf 6510288983)) (node (lf 69826975162423) (lf 1044943972181000260) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5973155863) (lf 13691805772) (lf 5973155863) (lf 5973155863)) (node (lf 8389140541) (lf 8265096207105371308084) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 138005084799044) (lf 6375989279) (lf 6375989279)) (lf 3293443)) (node (node (lf 99517413499013) (lf 9371729701549977747484) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 138551351017536) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 8560181037701221892104) (lf 6912794663) (lf 6912794663)) (lf 3195205))) (node (node (node (lf 1122313) (lf 107212853329948) (lf 1122313) (lf 1122313)) (node (lf 7583686701) (lf 1008893184392675358) (lf 7583686701) (lf 7583686701)) (node (lf 102762974708232082422267924) (lf 891797947766325260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1144045712696983726) (lf 127553416003606) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 11006861348) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 127557845188696) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 1080980471888609364) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 8265006136212335362102) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 16846258284) (lf 942181) (lf 942181)) (lf 3277079)) (node (node (lf 127005875364007) (lf 8855301932278463594524) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 6789149493632830849036) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539279)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 9371900838335818137628) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 138552693194836) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 7969822180245194080270) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 963877533244899358) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 134151425392676) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519248516) (lf 963875879145463872) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526455) (lf 9298122879135705120814) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (lf 1139548160517701820)) (node (node (lf 1302685) (lf 1135039060579942512) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 139650191573046) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 76974940848136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 6715398556030482104350) (lf 130304812884133) (lf 130304812884133)) (node (lf 129757137707148) (lf 90170356359204) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091597) (lf 101165002326036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 11544059948) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 9371810775139363586092) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1071941933398343700) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 972878680487919672) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145159) (lf 1080973869248479299) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 9298023803242437673012) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 1130538758749208632) (lf 14832738461) (lf 14832738461)) (lf 8523620417)) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 116561118134336) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 7305658325498614562824) (lf 15906676901) (lf 15906676901)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3211649) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 7822284265248361283614) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 1130522262853320712) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 7969741119849947774998) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9597722761) (lf 11677491246) (lf 9597722761) (lf 9597722761)) (node (lf 65424633159703) (lf 6715425586424339398702) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 1044920335768289302) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421719) (lf 15972810820) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5973155849) (lf 116553870327875) (lf 5973155849) (lf 5973155849)) (node (lf 4094009373) (lf 8265105214304626065460) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 16845946950) (lf 15101321375) (lf 15101321375)) (lf 3514795)) (node (node (lf 10846928735012479320070) (lf 810733700068573212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 13422411848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 130851011411976) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 13490004103) (lf 963856087936163868) (lf 13490004103) (lf 13490004103)) (node (lf 167133283991596) (lf 116558836432926) (lf 167133283991596) (lf 167133283991596)) (node (lf 119311307530389) (lf 1071941932861472780) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211049) (lf 8781623039076013375510) (lf 7584211049) (lf 7584211049))) (node (node (lf 5704491029) (lf 864791194952532022) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322663) (lf 8265006131814288850990) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 1098968479434702884) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 129757942218856) (lf 1007731) (lf 1007731))) (node (node (lf 10478164998020038606868) (lf 1135023662652096579) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 109963377180726) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 16846323828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 11208532105) (lf 900805692616146972) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745221) (lf 138552156323916) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 9395798028) (lf 16175145191) (lf 16175145191)) (lf 3539285))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 112160655638556) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 1080981565829988430) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175145161) (lf 130851279847436) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 9371909846634584522782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990910679573217428) (lf 1130494775464869902) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107241) (lf 828752495953510436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670547) (lf 963870381587324982) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 9371846805035894243374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 137999849914406) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 134156257230956) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 14362001475) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 12214452278) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1130534362850115672) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 9371954881531346681884) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 9372026971011221946454) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 118756785979406) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10537246859) (lf 1144001175226966046) (lf 10537246859) (lf 10537246859)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 747682760227078164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 9002839861568947552294) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 12885450816) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 138550143057966) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 138001057873976) (lf 8389369933) (lf 8389369933)) (lf 140204310388927)) (node (node (lf 1581213) (lf 17046986878) (lf 1581213) (lf 1581213)) (node (lf 4362592313) (lf 112163071557696) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 81372987424776) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 8264952079822667284510) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879339945998) (lf 738675560167014408) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127393965) (lf 118757188632596) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863536647) (lf 1144008874291871788) (lf 43433863536647) (lf 43433863536647)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1130494776001740822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 130854232637496) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963870386419851398) (lf 1144024264971190339) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 8265060178308352278580) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 118757658394692) (lf 6510338127) (lf 6510338127)) (lf 1729451534465237056)) (node (node (lf 88255274414894044026257412) (lf 94568469331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336097181701) (lf 117660629778496) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986815079) (lf 9002839845076273135624) (lf 7986815079) (lf 7986815079)) (lf 3359035))) (node (node (node (lf 10134610055) (lf 774708756574732316) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 9298023791147809767454) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1130538755527983112) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773485231) (lf 9002839852772854530070) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 1144021519413788718) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 1130538756467507222) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310192311) (lf 118760544075846) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261056277933621256) (lf 1335374) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559197) (lf 131953475846196) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 12282355879) (lf 7084369465202851627036) (lf 12282355879) (lf 12282355879)) (node (lf 963880284776317062) (lf 138551887888456) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 666609715228344332) (lf 16577781927) (lf 16577781927)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 101166211170440) (lf 1080949679992717340) (lf 101166211170440) (lf 101166211170440)) (node (lf 118760746303624) (lf 16107044942) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315742795) (lf 6124994650483552600078) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 783713201077731358) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 9298239963929923944478) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854716052) (lf 891797947900542990) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16175186156) (lf 8707691955289546227748) (lf 16175186156) (lf 16175186156))) (node (node (lf 117110136348821) (lf 13087719478) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 8265096203806836424750) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 16845684774) (lf 1728667) (lf 1728667)) (lf 8389501021)) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 8855401025763917086774) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130534363923857512) (lf 1892515) (lf 1892515)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 3020251149) (lf 9372080982320913285148) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939107644646129676) (lf 131956428636256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 82473304375316) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11610988677) (lf 864785690951942188) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 100067101294636) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 85222083821588) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 8560181054193896308774) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546408279781031942) (lf 1144019866924638272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 16845832248) (lf 15101305037) (lf 15101305037)) (lf 1148555359906676926)) (node (node (lf 123158188507292) (lf 1144052856904466556) (lf 123158188507292) (lf 123158188507292)) (node (lf 532537) (lf 963875879145553984) (lf 532537) (lf 532537)) (node (lf 7852564549) (lf 6789077433839769534472) (lf 7852564549) (lf 7852564549)) (lf 3244337))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 3154468903) (lf 7527091324072197799966) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1130504670667014152) (lf 5704933395) (lf 5704933395)) (node (lf 9298226494919463764140) (lf 8781623037976501747732) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598982) (lf 819750800632234030) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424767508531) (lf 117659287601196) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777753) (lf 137998776172566) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 9003083065844430651448) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972877333) (lf 1080976073842098252) (lf 5972877333) (lf 5972877333)) (node (lf 4362575925) (lf 1008905279020580916) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 130852286480452) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 12148056197) (lf 7895990175650529263644) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943859833552900) (lf 131954281152576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1044909887320522760) (lf 7449927719) (lf 7449927719)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 878307490923020316) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 8265060166213724373022) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 747682759690207244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796782) (lf 7969885235038023893014) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 963869282075697204) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866671304) (lf 1130512369127571492) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050111280234678) (lf 134153707094086) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1286299) (lf 139646433083459) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 864791189248278582) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 15570526312) (lf 15101305049) (lf 15101305049)) (lf 3162383)) (node (node (lf 15503646887) (lf 7822284264148849655836) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 6789140486433576091660) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 127555698196616) (lf 8855392004271011168284) (lf 127555698196616) (lf 127555698196616)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 90169483231246) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 107212987547678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 972862741193359374) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 127554355527716) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248530) (lf 107215269249088) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1405158271937331252) (lf 9371900848231422787630) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 1130531060959739942) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 12819095703) (lf 16107462768) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 9371954895824997842998) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1130537662727225452) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 7895981169550786134046) (lf 7315234829) (lf 7315234829)) (node (lf 129756131049612) (lf 139654083887216) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104396091621) (lf 91269397528596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758734477) (lf 963864884029186092) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 8855301941074556616748) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 16845537300) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 130853024677926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488007) (lf 954873077803057219) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 8265006135112823734324) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 1062950675384467512) (lf 16980353237) (lf 16980353237)) (lf 8523849793)) (node (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1144019866924728384) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 8707538817509052563464) (lf 16443580645) (lf 16443580645)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 7449468967) (lf 9371765731446508404766) (lf 7449468967) (lf 7449468967)) (node (lf 16309199059) (lf 1130512367248523272) (lf 16309199059) (lf 16309199059)) (node (lf 62129856700463) (lf 7969732112650693017622) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11745222791) (lf 963865983540813870) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 9372026947921477763116) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 972859988789911574) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 14496235588) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825377289) (lf 1135019264605519939) (lf 3825377289) (lf 3825377289)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 138005219033156) (lf 8523603999) (lf 8523603999)) (lf 3318163)) (node (node (lf 125906229502117) (lf 7084360458003596869660) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990151) (lf 139650862661696) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 118756383326216) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 4899020805) (lf 954852741669879836) (lf 4899020805) (lf 4899020805)) (node (lf 7583834159) (lf 10603839518) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726246480931749908) (lf 10403020812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 129752439291926) (lf 1974385) (lf 1974385))) (node (node (lf 1946329107) (lf 1135006070465912884) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418983) (lf 9371765740242601426990) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 16845668388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 129756868477016) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 14228414548) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 8855301946572114755638) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827459) (lf 15973179502) (lf 827459) (lf 827459)) (lf 3375385)) (node (node (lf 127005338427527) (lf 105563585773596) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 9298167931624653324364) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551800392) (lf 101164465455116) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 8855401011470265925660) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 139652204838996) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 9002839848374808018958) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143932933) (lf 10940039198) (lf 42333143932933) (lf 42333143932933)) (node (lf 93089501971846011145191444) (lf 7084360466799689891884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 1130538755930636302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 135250937036836) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 9371909855430677545006) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 1098969578946330662) (lf 6510321693) (lf 6510321693)) (lf 9335178535360133824700)) (node (node (lf 12953313437) (lf 1144046257687216240) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 78074452492296) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3162487) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 130852286586990) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 7969822183543728963604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 11543273516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 109962706092076) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 1130534358286712852) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705544077493) (lf 108863999754296) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 819742003734659206) (lf 1080973874818842696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 9371810779537410097204) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 108862053597252) (lf 16980353181) (lf 16980353181)) (lf 8389533793)) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 9298113881832055013440) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3244417) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 7896071241543333707806) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 8781397859094644441110) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171597) (lf 13087653934) (lf 1171597) (lf 1171597)) (node (lf 93694038668630720082395158) (lf 7084360467899201519662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 1130531059885998102) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 16375513156) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261038683465875464) (lf 116561319460942) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1130522267014070342) (lf 17114587351) (lf 17114587351)) (lf 3178761)) (node (node (lf 10847144912193109418018) (lf 7896017197248293535772) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 116561655005256) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 134149546344456) (lf 16577847527) (lf 16577847527)) (lf 3227975))) (node (node (node (lf 1122437) (lf 1080949679992627228) (lf 1122437) (lf 1122437)) (node (lf 167133284139054) (lf 9371900839435329765406) (lf 167133284139054) (lf 167133284139054)) (node (lf 134705007239381) (lf 698139315632504846) (lf 134705007239381) (lf 134705007239381)) (node (lf 925807) (lf 9002983967960930648086) (lf 925807) (lf 925807))) (node (node (lf 3556941829) (lf 864791188510081078) (lf 3556941829) (lf 3556941829)) (node (lf 135801968320663) (lf 105564793733166) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 1007723) (lf 130857453863016) (lf 1007723) (lf 1007723))) (node (node (lf 10478164998020038606860) (lf 1144030862041055299) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 7896125297933001785398) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 16510050422) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 15637733541) (lf 7822320292945868685340) (lf 15637733541) (lf 15637733541)) (node (lf 48933166948361) (lf 139651667968076) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 108861046964236) (lf 15638257865) (lf 15638257865)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p34470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9442587cf102620843f187a707b6078c0f084910da209340a1857d0c16183474d85d70cea0e842b1872c85b317540d9805320fa395483a876505b2204c16687a703c50b662ec85d503660ee467a8cf10ec21d9c3b2907110961f3c4098677104220e43f188610f4e3fec1ed906f03c60784248849b0d2a1a6c16c82db04aa093c12b86f30afa3a74390860f088e1fcc38588370d561d1c3e5834f065941f62ea81b300a60ee425d907d05e6050c0a280e701d238cc01580791fbe1d843b2884b10261d443d3800703c203140ca8e16a0ff078c83bd0770f3d41f60ed8075041d41ee12a81e0a0f3079c338506f877206cc2ea81e307b60b3424886f0a0db3a5474c906d20de054c72a506f9d263a548378e8520f20bcc2ea805300ea41ec4a0894502b238cc0748f690312065470b80e5206a010c0438024a0f71764029860720ea41c62ea81b307721d843b3876510961f3c40988210fc61e9c1ed81e10922093483886f0a0f33a4c74a80531d3e124c3ed907790921d7c83ad05500f141ce3f0906103c141c62c886950cde15f43068e9aa0df080c836ce9502ba3a2a835c18320d3010c7e244938772174424983daa087410c3d450679e9e1f72832c009002a120c831c2bb0231418640987a6a0bf1414219505d8bbe1bd482dc5910ce9416625a84af0a29415e2fa8ff91faa209a82ac02f1d21414e12b81e0a0a31644360504f8cfe09fa826c3b70b5e11a41e644cb8dda199c2ce44c98992140c265504b80e23db2824c455098d411e23583cca08b0b7481350438f9e20c42f8504187de17d481fc5a51d2140f601680291be140ee2e8849d07b50aa6021801b011a0aa41a64199833240627c6c5c70dae1ccc39b85f71f1a0c5a81cc8130ec90c262f2806507d50c1e18383390611409e0d99026a06f06cc16a81e31fc617da81ac1b304aa0784819c0cb20631e8c817c8430ee540b625c83eaa0570034004813ea05300240a050278b96016c0f15025877e0f92811c06b07d10b2e0e78111058f0b2c19882c6907f12dc1f2414789fe13e41cd872c8287051c00a81428bdf171c2d186970bde209c424883f0db1408607481128d971aa450c46c58d96160c362501f8b9217d280ec2ff05e6084280dc397060140660748140a02f1f3c41850158b92172c756501381d20462808c6110c9d403e283834ca01b1a6c36346ef8dde162c379500b837240262f381f88f83211c3e0500788ae1a92802c84b10710aa61548112a00706ec10f80249fbf014c7ef500185aa078a7ffc24d0cdd3ff600b859c9ff717547fcc3b907b13fde1dc805f07b53fd63cd883b906a20ea7f9c28906993fc60dc85e30b393fbe339875e9fdb03c425784609fd701e43cbc7971fd3212c3b04fe790561ebe42187ae9fcb17cc0f08fe38ce6209a7f0c8490f553f7e1dc83d91fbb01e43ed88490ebd3f6e10e82668ff7211c3fd4fd98b3a1c143508514838f06c47a481c69faf0edc1e54fd590921f6a7e9c5010a2610d20e1c1b103853f46133866e9f9f175c3044fcb8e0a3f2a7e6c66f043a0d327e5c69d0a293f262d283fd0be93f1e35e871a9f8b03a408a4fc38832146c2154fc18ac60e843974fbf8a6a10d27dec7030abe1b9c3964fbb9e820bc41374fb982da0e1409281909f6f05b41c480c903253ed635c86b30b391c7638183950ab61cb42ef83690a621c74308811c9f67156c7d8c703072a1cba7d7c4a31f5b1d643c64fab8e6630ca7d4c53b0e390476380871b0e3a1a6c2dd859c822f045c006811c8ea7001c3a987509f4f185c21043ed80de0fb23bdc8470ef50fb61df84c10bca0fb27d2c39f0e613e8e33e85c50bed3e862d381c29f3f0e6c7a04f9d890613a27cdc29106993e6629a84389f2f0a241814f9589720fb27c9c01b02813e461b7837303b13e3e07481448e631c0c3984f8d905a3e2e41a87c4993b115428a483d843a09023abc7571079326e64e8c9b0a293e2640987d69f0f212c3cb4f858d361bc27c1c5db1ef53e060748f7f808e0afc08c409782ea025a7bec3bf07cd3dee1df83e89ef317842f482689edb0efc7b64f6787220ed23c4cf670f113dde2228f758eb61e3a7b9c7030e5d3dc6308866a9edf1c0c0fc85e30bce1cc27b6c5e907d13dae0dc81f89ed303a409f4f6790b220527b2c10d020e00927b1c21d04d93d8629a84869ebf0efc1f64f5d877e17a41f64f5b837217a40fc47ef90b21fba419c84310653d6634d86c09eaf14bc21a4f558a623d4e1b78f518e021c727a7c84b0fa93d3640a87ff90b21ffa7a5c77f102d1d6e3ad87f29007181c20a47598eb2200a7a4c7d710261e727a3c53b08753d161b28f2c9e871ee442387809e831c0c3954f3f8faa212c4144f3d843a09a279dc5d90c113ce62c585910cd53cde2bf85810cd53cd63ae88529e6718747964f318bbe1bb2797c1bb037a0d32796c21d048d3cae20e85149e530ccc134477f90a21dfa793c1c91e4b0dac12047b790a21eda791c3c107861452790c44d09453c7e1538f189e3b01bc1f44f1b85123c6610e836b06993c5e0b5852b02f9207e3ca867390921e7a338c6710b1219ca3a7c74f103e15f278ac0e900493c4e22a8488909f21444274f1190b21e223c8c81d0f21215e42c88569e1f0dac1214f0d8a8e152c53b475d8eba1e12703ce050cf6381a785c41b0865) (ReplayFast.packedGroup 6 0x7e43cf88490f5600c41f78e970bb2182483a8e1704aa0b6a3e3c7c7006141d60188e9107ea03846dd50719d2e00c41028dbb0f8f0fd4748449790b21f1c19640319d2e00c424b806b1c2e01946dd806f1caa01c4742804b003241c40a98e94a0e310142ed90750eca204c3d3907b0ba620fc74f449780623a5c24b820d20e1422601a907781c637c2838ce9700623a4c8388e850baa36ec83b9088a1170dac164507780ce385c025907720f706cc83d50899b76395482a90711d263a1402580790baa0ee43b387650f9e204c3f187a707b604a424d50878d361baa117c5b7045e3a42838c203092f01ec7458e931b7641c4745804b0012421c0368e8502ae38cc2ea81b320aa0ee403c84970ec21d9474f884b102612ec3ea87a70f96126c7e284e9059a06840a15087a1223a2a83fc5b50c221a1c32647cb8eae1f2a83ec5cd08823fe2837c5910cdd07e6169849a806307e46dd8e97006241861df85db08120fa2247c1b301c603846f88e170112095402b81e520620332245c48b09f6123a817c365048100c60fc8dbb1d2e083474982051d0a3a2c81780311ca940be2ea805f07720b4c24d87a901c603843e78df11c2e1f8c0449035024e0f6a3efc0cd205e1f7a018c0e300611d462c0866e806337c482785d500be06cc1dc82550112078481a87a10f52062442587cf0ea21f8c1ed84912032050471980e70062001a827c0e11c2d40b60f0827f1fc33f843cf500d8666099a800c2d303c51d5e2418756907312ec17981428cb306cc32c480f8576045a397c5db077e1cba3f9c56f090213ba397c40520591cae2c6858f004916ae1dc82dd2076126c2bcd0610fc108be2368e9c83f33a5c0fc822e892f014416a907e83f315e42b985ab03f2125c84481f88aef1a7c1a644979d0a014424b42fb85ee0bf41a641f98af215cc749805303f217742eb8e851d36415403c876510261e9c82941f99d261cbc02985ab20aa01e40fc87f31d0907e67488e9f00a615dc82a80790ece1f3c3f1903b1caa080c74581b90ae60f6c248876510261ec42d5859f19ee33cc2d78e9d05f607e412682db075e413c13d8e9b04561844335826304ba192c38a834d0e5a03bc2b1814885f73a7c029857720aa01e43b387cf0fc640ec72a82031d1615cc1ed84910eca204c3d88fdf0b5633dc0f382fb101e1a1c30382db1d361cac32d8be8901f080c74583cb1d36110470b81571c66065480c472f8e5e3a4a3f9c5790ae61d9440987a703c2093412b8e9b0faf1a1c1e5472f80a615dc2b9905500f21d9c3b287cf10261f8c3d383db09221cbc742906f0d361d5a397d0870e5e1d5e74e85af1d211cbe34d90930de116ae74c85ab1d211c4e03c815d02a60564013903d1d163954719818305764082259c7570fad0b6600d80be845f3a5c16c822f09663a7c83e8e8b04063a140d980510ba6125e83a876510261e9c0f08497049a176c12b83cb1d351b460d980510cb3174c80044cb8c221932259c8611d2a4224742805120ea1d8442587d502ba3a2c8068e90859f0edc01783cc845f0b6474b822f059e3a1224bc68704ae3a6a1e5c6110cdd0b3e74990550baa06cc02983b900f23f7c3b087670eca212c3e7881310421f8c3d383db0936078412682cf1d3e1b442be860b0cb23a6c168c6870bae19ba167c5d50366078412683b9211d08d63438f70845f3a5c84390711d2e17740dc82d91d26014c1dc85b50c3a33d4678905500f21d843b3876510961f3c40987d510721f8c3d887f3059a07e412682db1d220f341e58463084614842598e9f0ba20b3c1688fdf07b610642a6849709ee203c403881d10b21f343f2842d045e0ebc13d422f846a08bc19644b3849a0b3467b8cf309963a7438986f10dda12cc1cf872f075e184413d822b0c991c4e2c886950c9a1924115870904f60c3c35544cb8d36132c37886c107860f0425987130a290b6e33b82da8fe73a4c029905500f21d9c3e787e30ec2212c3ea83b90fe641542ee81b90b6a33dc84981f9121e3a441e684cb1d3a11b4719815121163952265c69b0de21bb426584b3073e1cba849c2ff2123054472a508f8bb241bc2c886950afa196474d908d8d0e19ba845c4bb1f1d0b6674b8e9905b2218474a90891d0a014483e8e8b20ea1d8442587d521163a441db802f079a0f2c826846b201a118c2138e9d1c663a7c6f882bb05ba010c8098e54a01b0edc806508b80a206cc3b087651096204c3ea87a703c615ec2e98e9f1d22403601783cd209a11ac8068e9d057638ca844d07d210f080c74550858efe1e2a841c22506993fa67f487d4a103061408d507d90c241c60ae8e94a0db00bc826500d805e0f3482684631d3a16dc80648618bb60efc20283e885b33a6474b8e9305b241b224dc1b30baa078a16cc05320aa01e43b387cf0fc60ee416c8e8509361fce74f85d120760f6c72a849104063a2c029905500f21d8442587d50772055c71990190f96069427447cb88c6183e1e68e9089370b64742805320aa01e43b288130f62183c72a849b05e20544745474789ee2024379c851102e15aa24dc5dd037207e4101824d09363a2a307c5dd0372080c17f8e8b03f2093424dc68305b70ebc13f42d980a6415403c876510261e9c3b387cf0fc60ee40d985d505b23a7c81d81e31caa0b3474f85d503660ee467b87610ece)) (q (ReplayFast.packedGroup 6 0x121e6c3cd209a118c8318e9c89330aa402d8003000a172c17a8e9f05ba409c3d487cf10620aa481f80050be219f424c8e9a8e1b17a415485ef80ca3dea184c3091d2a17bc74546db807240222f7c1551ca90c261548003000a40fc17a8e9f0b8e126474d83091fca3a1224cc407092701941ecc5e11ef50c2620380651ed90bd620383bf096e0c22117c6110c91000e0028e93207a0aa481f80030366001474985c920ca407a0d0c3971e35000e823800281ff1e14196881d0f99000e74280ff045e38cc7498e8b00063a540aa8e5501d2124c3f08813105e3c7400240039d1638cc81f82a900c6001474985c9077233dc6798cf519e2407c4148827105620b44258849108620d43ea87db10be1f141ed83d9092215340018e9f0bce1b6c3078e55093204a409385ef0ace15b42b783af0e960c5c3a4835b0e421bac34d86a11d3a1454386841709ee201c42c877d02fa0bd435486cb034229f22f7c2a909d20bd63e590891d21000e0028e930b920ee481f901f104e21243ed83db092220b441a87c51052212c3ea8821055200fc0318cf719e640ec72a80e9203205141cc82cd05ea1a141d78317052e408408c84830f963a4474e8003006a1a5c2f7857d1be21c84391860b030a3a6c1a685e304ba19d2307c0e920e503fe74280ff045f080415440ff85523a4c0028e8b029a056c72a8e95207e03fc25a82ff097609340a1901f031206544138e171092038c3b7822f1be103fe7458e9f02b63a5481f80051d2617241dc901f20ee20a4413882b0ace212c42488430faa1f6c42f83af0d0a0f6c3a587491f1a040407f860ea0ef001474985c90772407c4148827109621243ea87db07b6124427484631d2200e41e650758f9e1ea278ec5c91e39124e1548063000a0fdc2e483b907b6124c2488e9f20e70bfc0a2507185ce0d3281fd03f0009419641388490f3e078412a904e9fcb06cc12b867d1fc9414e01c8fc91e7e4022823c0051d2640f61f98e909fc719647f185f4a02f0384154483f8bca20fa3fcc8510ff140261db85a5208d40060d9825b03c13f761db83cc83c706cc0f14dbb8366172c8004713836641f412d9072896b01b40dc82ff20110aa67ee8dbb096a405c24887131d260efc00284030bda33dc6798213037201c40a98e5509820bbc74f85c702b238cc0748f69032e065470b804d20a601e4013903d004a060c15482b32041414e00290530ecd1c4e00284030772172402983db0fc21f6c4098849105e1d7c74b87131d3941563d490538f9e20c4820cfc91d21405e0028dbb096a17b47ee8213202e0564719501782a6395403682ef1f1d3f7600285ed042d3f3e0d990529f2b172c83d4f5d80d63d7a79bc5a50b8a19f42f944b5896a3a52379c6f30ff13c7634285f69d2f168c80f46db8d0a001225ac0050bda084c36d8e5500da12d41df85e91f2912d600285ed042e1b6c72a82131b763a4c20884b48ee708ec1a644b580a600141fd85c907720bbc03681b91d2e12441ed87db10921d7c78e8e3301d212d40298cf719e61fcc82c8f230ee6009c81e808f00493c76029800507f600ac03c4e9789da06940a146db800a17b41098dbb009e1b6c03885e91ef60fbc7488757096e3a7c2e39041005e1f1e417876590261d9403c475780e23d7236dcdbb029638cc02780050bda104474986db20aa001474985c907720fec3ab4773800a17241dc83fb0db61d5e2488fdd07b51b6e00283fb077213ac23187571d2200bc1e68f3f203d0f963b390170be500c634085f2800b3a5c00285db077e00c41f783e51f9e36ea1f2ce97000a176c1df803107de1b6c1f2877300620b743e38e9e8e5f01bc3974e9988fa1452422c5db0eeb0efc79b43e59d2e00142ed83bf00620fbc1f28e9502a61b6e78e8e5487cb1dcc0d9805120e23a7c2e981e30f521f3c422803107de3a5c00285db1d320efc3ba806f1caa052c71990651d3a1a5c1f286daa0e31f1c018502d877e01bc26083ea87cb12441f247739d2e00142ed83bf00620fbc3b98e849d33001474b85db00620fbc1df8e991f9f01941f44f3787de0fa274cce8b1b7600143ba806f21211f1e74b8e9107fe3a5400285db077e0fbc41f4775800a00c41f78f831d2d1dce03883e8800b00143b9807b1b751dce3e38e9285b716bc23686ae800b3a4c16d8004891f21243b742db9d2e08343e38dba845f022406541f99fc209f2067c1b32059001674990711d0a175402f81b31d160ee474b87c71b76001406785850b0e15fc2c085b51d223a6483a8e1704aa07843d0879f0f46212c42488430faa1eac3b982db03f208bc71980e9007e00940439035019a06242208f691d363cdc337839b0446099a117ce910b3e08bc01c83ce83f3109c83b412f832a0502067d0710f8e36ec7428e8b0baa017c0d9803107de3a5c83a8e1704aa07843cf87a31092210c3d5877305b618242eb8e9b088203340449076800b41c43e38dbb1d0a3a2c2ea805f00623a5c72a82d303f21e843d187a51096210c41a876b0ee61dd47e785b51d223a640708e1704aa123c81a80cf000a0f4c097448f81c6123c6f880c3006a08dc21380a49f9f41c4742805f1d1639540fc879f10921eac3d487cf0fc61f1c6dd85d5077200c41f78e97211e3a7c24e83dd01c2385c12a844105b63f3c74d508fa0e23a1402f8e8b1caa) (ReplayFast.packedGroup 6 0x436e36f86e521b318ec318859ca18b14c41b9855b07363d4438c8f730c6a4312864c3732191435605790d4a1af072416050d581520092869c1c9041d434614482c48873141421c50cf8a621c5a866c4190851432e3e0878ca19314c485b50c78cca0e7c134806904d943162ef811ca187035c13350c18f0e1ff285fc1c9058542f635382c4a177106422350b980d2009285bc63f1ea142d632080b7048d42ce15d86c4a16301bc7b44f759eea111a857c5df0dd542b62f29024a1573f2c36350a981f605f2853c2c90682090a852c33b0485428e23d851483030d5c29080a102060602850c0d904d9427e3f387829cb3108428a4dbd8efe1de26d8c1e704cd36b60378f7c80bb39646d8805f00ba36b26d8ce591b7a016c6d84e59809e01440298e5890a316cc80344098812214284ec66f0b02182278ac0671e29426e2ea81e0a1333fac8035097a07a0d3284ac0691f6d424e2418f7ea12300b47f59040a11f013c03c50898742158c38c50878ab61c62840c06b07b141f615b81169be311b46f84cf789220b3467b47658eca1e9a83bc5910d8d41be2c5906e88d700ac1ff846aa0e712e47af50678f4e0fbc3b250658f2e0712831c69f052941860219080a0af200424f5055805e01e481c882f20a71a14416504fa07220bc823c6850bed41062d390068e93023c3a44fc780f240e47e3503f8f5e09f21f2c5c907f600b42d383e4a07b1864114503b8b22160436345f38b4e171433e85f3200d40de014804d00f10f961f28078896312c42558514a06b0adc08950319fba3f5c290844d085a1f9c3e54fcf8b9e3f3a811c29b204540b60378f82a04f16cc7eb50238b6207123ecc41b0c351d9e3ec876700f1405e03c90099fde0782803c0330462070a7fdc05b05a6078a7f6c4b910b11f363fd87cc9fcf09f47f385f69fcb13e42634fe386d63cb27e4c0b7086d17ce7c388290be53f1e41785f69f83017c2ea8fce88d711ac7ee4fbd8b66070c7a48fdc9f770cec123443d80ca418221bc43709fa10f27dbc2651d33178c7b543cd81d20f3480c448189023a6211dc189035d023611d861501193ece1c783b49f531ecc40b47df80b21ea412c87de9f4f0a241604fa185221e127cac2250b393e4679f85f69f1b419c3d44f6f8b92169482b4f6d8b1219227adc619011b023411448258bbe209279cc4d518453c760c48f1b8ace06ba74fc485023115762ae85709d3b14bc2b84e9b87360d3274ac53108c13a4e2f08f5e9b77016c6dd4e918f921df2745c52d090d3a160c181169cab14bc2194e33821203ca70bc5a30be937c62d78fdc99ef078c2bc83da99eb02244094cf3865e0c2a066c255019933c6281857099df1764843485f890e17e628584348bef17e42b985f690b301947be485180ca2072425c563033521262ad8570908f33b4677851490870d0418548378eaa1e9a41ac0571f2920c62e581e0905b16942f947e3875e033a3b7c7e30edd20ae2d185f8814f029c01248259e721baa411c5d71ee10336066903103c11f8e3f1907503c120862f483ea903b176c1f5481380ae40d2408c5cb206d20361cd8fba9017172c7f240318b4200c2389c5cd0e2520260dc8f6e8c1f01b43074807809a3e523f5c05120f516ae02f85aa8fa306c47d047cf8e023f1a38ec71d1f6505f60b5817c831b05b40c6419382da064a388c6f90e2107060d881c0838b06c40e2417f82d605fa0c0c16b030105e60b5817882f705ac0bd43cf876e0f3a0c8c16d0321063e0b6818e83cb06cc0f241dd836607721edc3b907b507860d981e083bf06cc0ef47258df61c921eec3b907b91b6e1fe86da8f271f443c947878fa21e1a3b3c7cf0ecd1d5640987548fc3204c3f0476d90261db23f3c8370fd51ee642387b88f6721443d9474d90a21d323edc8510fcd1f2642c87c88f7b21643de428790960a1a3b5c84b0ed5001e42480068afb20942be47d5904615f227bc81109ed1f3640584f68f97203427b47c9900e13da3d9c80909ed0cb63e6832c8e9b1f2419642878f660a1a003c74d000d1d563aa80068f8b178481247a980b241f224dc05f09351e7e1df90228f0b1c14803477587863fb23b7c05f1ff51d261e08fa68e5b1c047d447298aaa3eda38fc1b71f2103ce0b980f28d4b1c143524229837608a238dc7030e511c66381872c88430f04210418782de061a0ecc1b703b1186e383861a8e2f1c0438d470d8e021c62230c7010e2d0fae1df83ea852b06f414a43e9878611820cdc17103350f9e380871e86131794816425b87363ef2125c7031f8103760388f5a80070d0419d830280030004749800300b21d22002c2650ce100061548001010a1c32000c0050552096c74884071d2a0fbc74285cb0366414c7e48e331052209c42588490faa1e7c1258e8b0612000401a81e11be2095406e8e16849700141548e910b4a0fbc2e5824b07da3a7c7f18057209d096e74283bf0552092c03083e707d212e42f08e951d36096c3a4d0171c2d096e00285cb0366015c12d905503c112661fe9052879b03440124309849603a4154803f000a16941db83cc84970aa424c80631caa092c02e8e930bd23dec04282a884971d24154849900c6000c18485e90ee90916122833304951d26154820109333954742800500b6126474a85cb0366405c70b825503c21ea43e788312082))) (q (q (ReplayFast.packedGroup 6 0x33362208fde998b012403a8ca780d6039216dc4b305b5325e0b981750b2616540124c8f8bbe19ba2bdc81f0385123e0b98175037201c4012412b8b6600ec7f581c2800f06cc247867303c20774065857b0256001a640c0d7009131de2ab819298d335dc455cfcf1a191f8e28487df867a3dca395c2570fc507e612b81f91f9d144e21287c8819b05cc0b7802b0fbe40d463440498092033428982051add144e02480cd0372350c2d28c77227a1cac30885130a0210d41a38173066a05d40fe82410002401c7c3882900fe00941df85851ab219341f985c90cee20b2395c5130092033428081b9086a1cac19a834703fa090489e807f115531be8208c49a07e1e62455c17302ea00942c285930d221932395c049040a0332168c231000109fe30882d084cb0d1c19e8c48819b01240b98175019a35641df8265036e010401242659a1a31dc0248347066a0cf41208001046203841338c9304aa01fc45540cd9a1a01241328c77009244f42ea805f02ea05c406d8c9304aa022483d80cd0f421e8c2208f870f5e35dc308827f0cde175c3958d6f00822116820800084ff19dc13e827f04620ebc00082071a5909961a3833d01c2099a024c347067a05d40b8826518de31644228d5900a6311463b80490002320484c85b31a85012602481ff1add0996647913d0c2201244228d6f0d0e175c3378c591ab2014c6228347067a099413391551a19099689e8611009235bc34385d70cde09940724c8f908a356462c8c8187ea350a637d15b01c921160248d6f108a080c6374c739ada0ffc6a14c6f9f06101419a833d076a1404284857102de05c40d74c6d875e2e9a631ccb902ba32aa422c84518b1313603c8fef1f9d211663b8c4d108a313489e85b5077e144c1a38173066a14040ba843518c61844343864d048206dc0e5802498c700a46318c6580a201e43af86731f9e35da631cc5102ea05cc1df81b7004a011c62acca702960564662872f1a213146686802900a201e43b0875f1f0e19cc7e78cfb10a2353a626c0491add1b6e6378d1b1a121b6c6424c4984d24512622c029005e31ca423c5b50c9a162430447df805a00a463645f3808e449a024c0490a1f31642008d42809331dc62c80490d0a1f7a024c50f18b201242f9480fa2c233322f9cc451ad9143e62c8049108e143c00090410be631243ce9039101e35da423c05321220002287c5ed0a261424280850f108e42442f98051009a013c6b28d09191e33447db82ef042d0f9669f83e519d51f7e6a180291ab2172402987de989342442f98051009a36146889153192d311e2c8864e988b0efc622814b22c2334a622c17302ea06dc01280471969203e014903700f201440279161198a454c64047df8f8e20b21f2c05307c91b6e04484410fbd01260248c5118e6411c0148829105e3e1c81c904100f233ac0ae80511a4a07ec682411b80a60f6a024d04f023631540248f4f22cd012601785a50db63f7482684631a5a01e4024805102de347c4078ca6809301e4029815302e605d40dc81fb188a32cc0249164988b05bc0b890e5022e0aec6724c43808e045208dcc551886313408d85c30b8e172c6328c4905e23dac0fd824d188e08c43428fe6823700d42d2817302de17d424c8829188a3d3c7c38fdd209a21442318c63188e0aec023811a98ab16940b9816f18aa17d424c88291e9e3e1c0ae8c43188a00d44288fdd209a311c2318c63008e0afc08d4c5598aa459e414904698ab172c2e4817302ea3d3c7c386db02ba310c62a8c49188a21440dc8c47008e45961df8024a2c718447f8516182e605c425c8140a2bf171c2fa515d83aa0902395c17302ea1caa8adc26901b545662c4864ea2af2da439b8b6a8cf319e42f8513d9ae644f463b51558baa405a89ec237066a0d1c12385130a0210ec89e8ac0a2a705d40b8826501b5454603a80e4a29f3e1c3d6514d85de40aa674ccb302ae34a2661c17302e2055c0a58ce919860bbc09f514b84ae173c028827d1fc207828a4d13d1ae5451e8a3825904aa346a8a3c5130a1214042878c8504ae326a8a2c17502e2036a8a1c0852283181c208501782ea05c406d824d202d44fe0428212a27b31dc2138d42915705cc0ba88ab1152009289dc127031d1f3e29b836f0f9d44e6050817ea26f18bc31c859ca26b146c050817f213e4482899c7072263185c28a512f8a3e42a2896c1330272009288bc63d0a7611542719117090a3c2c7da512b8a921bec0b5851f0f6544a622a84e3090d449e15f910aa24b088c1365123878210ca890c51b21bd447e31b862d0b39447635a86bb0b39446e2c5857f0d8d446620a840f0bb63d7a88bc5fb07be103288aced91bb20fd4774511383ce09aa888c6130841443e1ba8716a21b11342698472865714fc19550c386660cbc0f490c2a21716fc0ec510983d2083a137c55f0e3109ae137833b04d5441e30e8f50a20b18f42195103889a1f22880c1e7060d43fe33290f6a1fb1b3438c50fb8b72076287cc55b21ef0e7c7b950f58fce1e3a879c5311ea143c622e80f2a1df0da47a850ed89f6131a875c55f1f6142f607a90bca0ef16ec83b864ca1d31a841f450e7845a0a7a872c2ef00da3da23dfc74d0f7e0b7a871c1e704d143862df85bd07cd0cae1ba8f5085430cac11682a0a1bf106421644cb8b76132a86ec1f32035) (ReplayFast.packedGroup 6 0xcc43e8c1c90485022e134826d011642e23d4c52b02fd1dbe034900a8ec7191c396474f873e19947a047138aaa1c6438d83790ca23dd40c946ff8742212a11fc045047e0762172c5c90b4a407c0178829104e3d3c7ea8fdd09a6046a171c2e5064e0b8a37ec5551eee063a0c2c043030a0b6483040eb81d6418a36dc0511061169e0308f8e8ae7049c0948a5482d305cc0ba81688a1f0a740e2448f80ce036a1f2c05f0df90d0e02f87128553175402f86731ffe0782132c20b048102ee01d85b30385009e01380bb0092038c62c40bb804e01ec62c40278176009c1f240cd88823562013c075004e329c024402781be35cc1df8027091e03341a3833d04ce143c05d83ef019a40b41df8027091e451c19e834704ce02ec1f78509068634346398d77107e1cc41858cd31afe0b743918af6817702ec6ac826501be0efc013848f055201440268c8485530cf41df8027091e0d1c1338573192e03346b985db211a0aa22b9c0cd1ae60efc013848f068e0cf4025806b04ce0aa4287c5db0fad0aa66a18c69005e1d92132c0750092329c05d80491fa6012c00b80191ae603342da807518ea00a403c875f0ce603940348d091f9e359430886870bae19ac13286488177311415480bb00a6037c03c875f1faa324c3d48d76855303342eb8d730d0e184405d8053004e01d41a3816f067a05d403c87611e9e19bc06f82670a1e02fc0ff84231a86409c154450f9ae602ec115823f00ea0aa4029812b1a8506c600c8ffc817735cc06680490032005c05d86110d0e175c28781b084cb18447db41b1809235cc06680bb036201a42da85d70c221a1c02980790ec61ebc3af8673068e0cd4325822b048219bc126827b213608241d78d008363175c3088687068e0cf47e885d70d0e184468880488177014c03c875f1faa19cc06681b1017609942b985cd18fa42640ff8c8284cb3f7c6bb8441192506c602980790ebe19cc02480691156014c03c875f009201a40d880670ce6346c63e8ce11ff634e41048c50836317342ea8d1a81770f4436d91472135009e00480490086009c06681b104ca02ec1f285a7040633a43a78157001201240218027197a1bfc63f474f9a72322437fc5cd1999169e004846b81be012205dc0cd04ca177400480491ae616d430886870175099623581b1001201246b980cd0b6a169c0048d051a120fd40138d1b04ca17346668c8488d706c400480491ae603342da83e508d6169e30886870bae02ee2d380ba8dfb17543b745a78c22003c008850f866a14046b6866a88d7009c63243e59a860fd46ac41b18012012406683e510c201442ed80450086009c0048d7318e606c42358ca500f204ac3b0875f04563d3c33990271f9e108c83f8cbc88d731cc0288045004e35cc03c87610ebe3d3c3398fcf0a1e11ac7eb8cf91b0a108c095822b20fd143e0228d730ae616cc0f08cfb049a003c00885b5066a140430886870cda35b405dc6490176192a0d8c1b1195d0f9606683e50a1e169c101815902ae34c22d3c0cd001201241f280430a1e32e40ae82031955143e004886087cb03340048049008631520d8c1590362351a066c075019a143c6b741b18296203a0b4c1b7008a0092066cd6f188a350c0b480cd07ca012c03581b11a190f960668d0d00a2172c80b81b199261d9440340cd819a05a41df848f008632d40b483bf091e033402180450b4a06c46b986fd0ec23d3c7c385a71be21bfc30880011af61f442dd822b0c9a19dc1f246fd877e123c02180450b4a06c403880790dfa454c37fcf371aed1bf60268c92836300240b88829105e3d3c7c390391fba01e402781b1194245348b08c62836306c466143e5905a171c79b8f870b4a3f741df8d731be206c467d8cff19fa184434d85bb1fe105a6066880b188a0f9404c8d7302de05d46ac805300f21d847a785a7017e08fc0b48d428b4f108c68f8d4287cb35cc30880af01620114021809902e20f943b0807900a601440278cb31a1233440ab914d1a510f966b98f870dfa32bc1f28ceb0cee169c0e2864d053a16ec6a946fd9f0e3d3c2d28fdd02d232cc67681b1820207120b4c5a5076e05a402985c900f23f7c3af8fd507b631ac37e86ff187a06c43a7480b819a05cc0b781711016311461f8d651a7e3cdc2d28829105e3d3c81c8fdd00f2118c025804f19a204fc1778d2902ae41a46594c3f813205a402985c91fbe01e43b0875f20723d3c7ea882f07b6313461f8d4f18d715342d28fd7083240c2626cf371a8531160178d42901734346bb8051101616946a140cd809245440348d0d0092454403480cd198a33946268c450092012c03c875f0ce620c412b80490096172c03c875f0ce6078c1668fd5067a019c2848d6519c216ac1ed8d9909223dcc3774c4d8092012c63d8d151b1a00a462640cd819a35cc308804922a2019c0348cc519ca32046358d611a2a33742d58c8f1b2531ae6628ce50092012c63587a72072311403c4c6b998a45440668ce5190235cc308804900ce01a46478c6b1a1233448228d6898d701248a8806700d2343466985ab1afd0336024915100ce00247e3802918d605440668c709f8f33146ac8d6f0cee012402583fb1f8d3ede19a85011adb0474284833d0e3134962d2901e9a3f16947eb47eb8baa1faa688c1e90cdd33966ac83fb1add320e64187a919f5)) (q (ReplayFast.packedGroup 6 0xc4417051658c6a45928fcc535091946fe1ac80fb237e31ea8f1cbcd23c62e528fbc291060547d60f383971e7947ce22f80f2a36f46dc5ca51f18e0a0a4c1a651ef8a9e154c602519b8a9e466a8f6c61d0d4e1c4250ac10114291d8e1b98762a3d706dc0dc8210a3d3040c8dc51e78ce631aa8f2c63d08c1478e1878b62a3a70ee48e951e1824e058a8efc6070d25440610891010429477618a8bcca3b70da438b51d9871e475e18e83b4a3ab176c2ce5175873245d28e9c05f106e31aa8e8c38d0aae0e440f3831d23a21e4442d83b506620ccc181903104d1474618e838d0aae31dc0c880c1023e46368c6880aa39f0e143de8f1105be06340ed80c104cd46361a08c3e84bf46343c0409184be02428e6c77d0f02125c3dc90e6a2030104885400383ce000c88081951015472e116832ca3930a3c1a651c7a10a31da8e2c61d0d25470e2dc8244a3830d64292810302f932be1c28caea37f1e043dc829ea19704b42a882e1219606428dec7b90f1946ee10c8496a3733d0c15150e58a560d8487287a8a36f1b5c61046b1a07e1ab68428c4c8aeb1ac42ba86ac99cb199c67251b58c0e085a8d9c1370dfd46c60048114a35f155c1c68190a35b0dbc35e853707cd31de1c68c76a3570fbc6385069a0d22f8a6d8cdb1179946a610582c6950304a40928a80a34f16442c486f0a34b138c22a8f60a34716ec32545e78bce1bc28d0c1bb037209a286ec1f321ba019c135519f8b7a192a8cec1eb04d5466e36b8724a1071c1c84151998a6a12128cbc1370262009281ec3631ecd34e63828d3899db33b45e64c9d8a6a3272048c091207946268c48c30a32b3cbc8c9c53f02de0cac8b286110495464629d872d0c6645928c4d18918653fae22e851482170db40858fea999333243a6518f8f1a46363bd8162a3170b042df82c4a3131cdc5e64cc38512330a425c55109a6212a8c3c5270c421c428c2c85b0e49460e108821700c63daa8c0c03f022945fe3038214a2fb019c09f517b8ac2066a8bcd16d179941ee144907aa2ef1e043bd8160a2eb158409d819aa2e70e0c1c58b96a1cb1e1c8725171872a0ed207fc21b01fd45be28684ff090d45b681b8c32a2d7158c79150a98bae42a26decdbd02cd459e2929166a2d314941a9916781fa05f28b2c7012112092c2b185df1ff9429685283b48ee71c041b5853f18aa0cac15d82ab0ee6061a8b0c0fd2219456e2c685930cd500f61b581d50079455600880230229454e3de82dea29b178c336514786d61aec322870ca28b18fc3455127a24e1e3278bc3611e2d44f62ee821690971134425513b8abe43da89cc3f31ba144d618f83b4a24f1dec0b2510f878a3b5a879cf11207d439642a8710a17f018409f50b98bfa1672854c5d90e61426e1a08240a1331ef43be509180c2051201ec03d0481402e10b821100c6402a74cc0631d31423607a82c89ad30e7c6b44f2189a63c8283dc13b060941b609282e0817b02f4813506989ba305a674c53919d140fe2ab8fb89feb03d481f4ced99da30c2357cff50d5d01a62b183a100d1418e14580e9058141861a082c8a09f30fc08f8190a08f0dbc7f3503f813205e281bc73b185d40d631f87d6a0631b343288724a04f07241224d698cd2199c6b450178c8209127ffc63f06553ff6791811c9fd7073c1604d93813205fa034c0691b2633aa7f3c63d0e593f4e0de8d6c9fa307d479e4fc7884e3aea7dec61d1fc53ede19c82c09f5f1c1c110834c9f2b05cc1458f189edf134c60b4f378d820b12794c1050216009278fc6c1058d37c62aa8fb89b630c4c5ca4d998a6a10ca51fc37d06fe28fa25ac611048501a625a880900d21bfa3a8c57f0ea1364e84a880900da066a6a9c34106660d1c6a94d8d86820ccc1614d85971a049c5284d7f8a461c426bdc28d0d490b6e16d8c649adf149c2958a049adb0a2c0124d6986d63c64797828d0b393596427871099c31b946704d6186da05bc1448d59873e1c0c37286df1aa73cbc7ca834c9a9f0dfc1bd8a509a8f181c3454d3f8392084a69cc28d069934c6096818c8b831afc2e04d298b0615fc3784d1b869a3cbc110859c99f70dac67d4d1583ae0912688c01b0289343640f81c49a131a842ce4d05882a10340328f5e9a0308741b580271e3e090267fc091045133ee1218cf9854e0d32676c741185d33ae2b183a10e6133a6087818699cb19a42ce4ce18dbe167266ec4570909334e353848a99a30dfc0c94ccd824a0632662c6670fb1330e1cc834c997307243eb82c099671e4c4034caf825a15440c84cab8a1610ca653c1d1042d3296111880a994308747874c89843a090a642c65f0cc61672407c391101d0b961f982e499070d7489a42a186ae0a82640c3f31edd31fe2d1915e8a1f16c42874c7d8aa244ea63dc359215131d61b590be825f019c0974c7380763ef2143c05720f506d60da8286989b0d7462647a986c21ea2638c03b204d31ae02f909a98d30ffc8364c65807237c241fc06120310abe1df883e847f16f411f40eb855e03aa631c36921e5315629f910e904301c44104c51873e19a40f58f3c989b14a489c4c458a4603f41b0817c987f079c80d4c3d8ab60e6c38c48ab83d6198c79e48618cca092a425cfaf032120c619d832f048520b62a881270321203e79483b490170e5c6d848078832148427b47d78682) (q (ReplayFast.packedGroup 6 0x13046ca468d841607f410386f5077e00c43398d351a2e1c1c1a485110696141c19f84ff036e32ec1348d8f0b9e095c0ef868d05aa3f646ca468d9b1e35346c184ff0a1a16f42df8d8b1b221214234867b0d1a2c4224ac7070e06016c7fd82d31f9e170c0ee84951b1d1bd60188673040e1c1c38186f5190e172c66a805b1ff641140f08fcf1a7634f412688108deb1bd42e58c868deb00c433987050e0620ac643883503c60b346458c910bca130626086f499233f543398fcf03c60b3441a85110e0a141c27f87030a1a324437a85df01c2326a648c49107b603846484c8b840e327c0708c8a993f00c4339865901c2327a643c1fd1a1d20ae4158c87010a0c22643c0310ce6321c0708d96990f07f4685805901c2321a6cbc83500be3242415c0e1105532ee0429080905720ac0fe8207006219cc6878835193e0b546454ae98bc219d2415c08503fa081c1a2833f06062df2018c20b03fa081c41380311ae120462ef86748fc3082c6b84495849a19d21efcd1705aa0d2419f85e104d2363c12b8ae907be101c5778d83092a056c66f85a7197500c63f083bf0e0e1c140db80310b3a170c2f090531f463542018c5bd0b7e00c42e58d191a421a0441540318062385c6cb47e1a56e4af495d824d257e4ae43f090531a811f86382870300be31ac3d387e11fee12448298685102242bc6ab52bfa57a414c69352bd8b92172c68552bb8e0617dc33b8670a573342c80f8d06a56f3e8c6bc43e584ae0f922d1c5a50b46355240fc5d5050e207c05d41c38466070a95ac013084137ce1198df2a567453c14047ed8fda1e1c626501f8b4a0fcc80f45e38bae178c10945f58b9617d22fcc5350bf21232958c55707161ca432d879123094abe07e825f22cd4ab6320868e9ad31c0c6b452ab824a3ee4188918e838f16cc0e352a986d63c647d7866ea54b1e549528142a54f02d421b52a5859a19cc24d52a380a201e27fbc5d51fed4a8675f83f11d753d2601d8f48a53f1544945529d8a5a33c424241c7838e0f3a8d8c015236142961b290a4a5330e5494c529b834e045294cc36307693d267a483cea52f05ec94acf4b0ad54a4e1b1926707694a46297905f0ae14a3e1b4870c8de714642a286f322194a3629981869e2714b42708f12a5173c5c8428190a51331ec842882ca50f0da47f35285873e3d02941c5db20491f6631987d8a50303247ba51ef86b205f28c9c375232540de39e903695770d4c55d4d31870a34c26b7c54923dd33161128cc48a1f14746b74037806e143a897c359225d46861a380270c3a0cd4123408b805a000202ad1a10115001e02a8006879b019c1e651f182e647c293fc4b924d949ee93d80bea4fb1354567527b8036045293cc35d02fd2aee1ae8abaa4ef004c00480bea4eb15242a58545150d49ce3bf8c44a4e30dfc416526f80da4062936c06f07d5378e2f4859c9ba7137c5f44227844e186a6e6ced31b9a374c6f1526b86ba05f2934c36f07cd499e19c832f058503b60768114a4c306dc9304abb86c22aea932c0dd042933a61b68ce89c67116471950a3851a428a931c4011dad330e0b88cc2a4bb18fc8d64ef384ae4972771c35302fd3b4e7698ee307ea3bca930c1bb0485374e1f98dd29da70fec2008ed2a4bf18740134e05846608c470250518b764144327525d8b9e033a5dfc51d0a322efa92dc6d7178d496607e8162a4af147c28d851914052bde1c48af6a4ab30ac2688c1ea4a70dbc88e83e6988f160c623524b836e492a928c0b1004938ce1458e32a49f161c2ca864ea2b315fc8ac4a098a3a147c28d8a08a1471adc3c2447f88fe428a68dc36b1a35286e28e851f0a32286a7e3cfc71d8949365d38ab9189a27da925c1b9041d429e1b590a6a4930ce419782c8a48f0e6c36f91f693930d4c1a88355139133e63c4819085630ac467c4e9b8e060a2474d524586820ccc164523ba4762f1a921c58b07d1490626d84df17bd2ea628e851b175135b67978d6d069948fe26d8a7ca47b136c5de523b89a22ef279bc2c50d36462c79b523989aa136c60a449f8a8a127a91bc4d5178d34460098d10a0c7072483152358b2e16343785233a10a32ba918c5970b0a1b1a8c8c3a123212a2e1c0837f151547360b58103239a4702917c1a713c103be0b880ef0335132e62a84cb065548b62dd864ca45714dc7da8716a4530a141ac80fb207e46f414f52278efa31ea912c34d05ce099a911c16f2445475e1b391d69b0b2a046c252238a7e3ff2908c385242148862df86c28d9316fc364521d8b7a0762077c0ef0699425e00d828f212d46561d0816f0e060dd48ca42f385e60c82077c2f901dd34267918d090a2946460b887031e5e4642077c0ef2439487e5aa84d316b948763518294a1970a141c290caa43705ac0b689b8a39f04948e7519b870e466a50ac0fb142948662b09048a3d30a148f451dda3ba2d8a151c34f054548263c580f52411485e22d851483d707ac8805215849e0b7a7ecc5e51fb1484e080910ca4231e343e0906c972f0e141c68b96a41f086c1ab874ca0db0a14188906ca41b01d40b2520b8afe16f48c1505b8b16416a904c7b70545481e18882a2a40b0dcc1a65203839a091285cc6032171480612086110b7a19228f4c35923d247028ffc093084147f631a864519c145961d0870302e23cbc8b28f50a3f7) (ReplayFast.packedGroup 6 0xf3a168c0e305a23802175c2eb20e115f6308861504d914462bf85890c9914362d882311892401a24ccf51065614c40d743df80763f721a5cbe90e6a2f9a19fc177035d0b5602882d485cb1c1438086c0859f02cc08b41df9e9a15aa0e9c4191f51046e0d991d280db06cc34b82dd0afa41d40f2400383be01b41f7904b00063572036c0031aba077c0ff81fb0be206dc03685bd0b7e35142f4807103a6074408d8d2f02a2335208dcd711afa35d408d8681196e17dc79f8c64823713fc28680e920e63a7a036c7070e0a0efc6f14031875e2e82001c03118b6077c0ff8d7107f6172402981df03f6000c82a8d268007000c1fd85c900a61bdc036802f05ca0b3c620815702350b3e19f82bf05ca00bc1fd85c900a61bdc0ab8c3b0237407c6408829104e3d3c7ea82cf1a3e046c290844d08e610642a687cc867f1c14380922080db000c6aa815d02ae05446a58cb1199e120c7c0400387f6172402981df03f60cfc70b88271faa046c7fc84911a4e1c1c381815702a232c4667860f00da03a480c8145025e000c0f78c8d0cea11046a8433f87f6014c01787c71d2d077e01881df067e0f7c6258d0708020d2c6858d2510523d3c1ef833f0062312c683840103be196469082cf08c620bc81c85f4869710041a58d130cb2348424c8d2318fe20a44178f4f20720b3c23185f489331c1438185a286970efc20087070a220d2c28384ff036e12646918fd90b7a16fc68c8d210d023e4463444998802169401787050e02171c8af8499105232a47a782b7059e413423186c91a4117d60178c651952011c15b811901d2423c66343df87be17c60188c5a8b47179425b86ea859f169420082ce87bf0f7c3d39039067e168c2008d448b470f946a245a18cfa17c21efc051067e0f7c1f783fb106a3f3c6bc8d5d210232521efc1df0e0a1c042d0833f0b4620bc81c83e500a20cfc4179039104e3f547e788350b96078c16686db049a354464685f5208a333c03383df1a823fdc2488f8f00f200ac65845f59aa21c1c38188111aad168e2d185f48cb31c1438085a1857248821f2c02f25450cfe0ef82091ae10b5633d81f883bf00c410a83e50062077c2fe85d90bfe0b5419f449596fa0c4c5d0433f8e021c0c5f38be90e662f9216ac1b70b7217b41a2833f06060cdc4808949076a2ba20efc1b70b7217b42d083e503be00c43838705067e0d142ce82d51a82342c0178659092a19e418189031ad519e6382870311a5196638287030cb21bac25d815d1abd196668580511ad61d9436842d585aa0fd432c870313561c044d2873313350b5638287031a0e175416a8d570dd61bb424884bb059a125424d857902350b5616a8d068b4316841f281df006206dc62f85b90cf2312c1a4833f068a17642eb830318ce09a43468c608cf317b462b8c4b0e0e1c14381859d0cf2319c41b849511a712ec37548378baa017c38287030dd633dc376467998960b5619f83450d9a0b54181890e8bdb1c1c38283bf23a916ae2ed821487cb349c01882150062313c2d58d2b07ea340c1a4833f0e0606dc2dc85ed0bfa17fc2eb82691a76095c1f28b070ca62c0a2f6cd030e0e0d24382833f0e0616742f682691a76095c1f288e711a6194c30388d88bdb17b432cc607128917b6381915a8b571c1c38281b7077e168469a85b923a9168601885ed04290b5e2d0867883bf0d1419f830100620d24283850d042a077c2d585fd0bae176c13484cd05ae34f46918ce71b360b4c32c42d7867e0d14180883705ae0d2419f82691a161a346b342d786920cfc134870315de331c68e82d7093a2bd45c98655171d2bbe16a8aef0cb2338a577c2d5093a2e4241bc349067e09a41a283011a06332c6958d3b05ba127441b4ae985aa1c04381893b96f22e6c3f0c737173916ae0db8345067e0c0401882150b72077c38387050b3a0efc1a2833f060216ac3f08901127625266338d6b07ea355a49dc90f05aa0b7466549019896342c1fa8d068b570efc1a2833f06020cdc1f785ab076a24ec6638d23075e0b5c480493b9b02240e16a890e8b57340c6658d2b0b5634f23f0c5070a1a0efc2668345067e0c0438189031276252436b8d3d1a460b4c6734495892a31746af83f51a95125624a8c5307f2350224ac3f107fe315a0efc7050e06176437640318fc200c40ef8494906f095c57741df83be1f8410381fd00ca0efc02083490a2206dc07180e1012e00940738d45076e33546878d2f18f2325402d8dbb036600d4044883689830c4c5e741df80620fbc26081df105712e46d641df80620fbc260830900c21f8410381fd15d219dc4158d130b960f640ef4ae987de2bcc1fe83d915d12bce1a2833f06060fbc6898d331b120b545cc867d0926361a574c349067e09a41a283031aae341c6938d5105aa19f412b8af290570ff46a241df9a2634cc6c48d871a960b5412b85a52086077a37acad5164609cc5e7468d85aa196612b8af489831f8401884959aba0fcc6a243df8e0e1c0c5744031840e07f4105833f068a00c433986f51a6a345c24a8cdf0cb2358c26082f5080e365418183df24fd196637a820b006219cc0fe8d171faa1c0c02f85d518d6126c7fb8fcf050e09341668c8b092241746c744c18dea082c0188673040e34d40fe8d17092a337c38287030d1a326412a8057050e077432c85c3059a))))) (q (q (q (ReplayFast.packedGroup 6 0x30404c80e4990f347c1b2821d22b60e7c2c98585077e348464384111a4602dc06f8267040607fc50d86491911348e1b2824104120ed2643c0e106ca08746434d2186ca08741cf858d0b0a18244a2859b01c2321e0718c8704cd347e2c9858d0cdd345e4cd915b111a15bc2fa8683004d332e29885f4998f243c4c94c918e7e2692643c0e503fa090262bc55b0e0600640248c5698cb000c1214c578ade3c8a1e1c3c10786120423f8c6482ff0d7411b817e94370da41da49898c4a320a4b1c53b0c95243e4948745133524260ab8e3091bf147c687489d86a64aba448c89d1212049c448489ba52a470243dc51f0a3221ea2cdc3bf0b3644541f9886987f6372a0e9c44d03a5166e1df8ed10dee3ba22cbd16701fa36f2262c4d50f1249c213dc4c50b36165c434919318c2157c451837518aa14fc195863f0c3a3f9c13d8187013225544b58989224243d4938427b999e159c2f98f9d04f623044a282d1199521a662b84c490cb0e7c643467da20e320a2cbc4c518ae13141d28567035e05c466385170a6e25ac443897b0a8e0d4c26d856b1e96459a262c8690ace131432c84ee898b21a42c28597125213148b883690d82068c0d3915512c6096c6678ed71c8e3bec236897a898b24a40d388690046006450d81a311be19f418e813f098a39cc092890e8cfb4554432889b247e19f246fc9290346225c0d3928710e621a42b384cf09d215ac2af881521fe3c444b588a30e52237a50dc92910d2069c50d8c91099e068c44b856b102e2694443927312f53246494831d0346258e49488690b1a008c00c801f1a2e04fc33284c501b63dac7138eb104aa237a434c929034e1c0c2b385850046006400885970786007c4348963022612342438c910d864a1c05f80491e46157c32c84ec92c724a40d180230032007c6738d17027e199406d88a312d6243c46f80c9024a384a434c929034e068c27c85170a6e43fc3b28868920b0c7c8b848cd9f72243a434c8970b0a008c008859702261b0c24584cf0ad6205440b8f110efe228c4348fb907121ca4482882d04b6258a434c869225e2332496c75b103615aa48ac51d0a3624b462089149a3b0ccc8b84d19a112407437f480f8cca079c4074d17872a3ec47a0855f246913161df83c3099e48e42af84c4912f151c2a588969a2704049554d0f8ad63d2c89747898f1215aa685c3892511341e3208fc89a0704a49574cf7850a46fa673c3192531338e07d8162888f1064064844699bf1ca420c928090e7147c28d887299ab3edc1da4ccf89aa2622665c3bf081d331e381916a997718f41954cb382261232658c3730c7e1c32654c373216d310629d8c4088e747048608472993f49c4093918e993702d421a4c99816a33a2648c5850b2e1b0c3638c8d8a6e322e31f90ee990f19941364c818c7e322263fc55502da1134659927098f314f405a818698d30dd40c34c6786323eca632c5370919191e1e08647016e3d1a630c70102de14fc79147d78fae31d262fc0c1031d31763148c8298af1d0c4d24c5381fa4a5a2d6c1a90b5a06b449445ad911a16b42ad89030ae214b487f88df134a25ac443897b06aa459c3be8f110e52069445145ad911a312c29890c9188216b42b885430ab2221c0b589ab0df625ac4c488c112aa25ec2268c4d189f1e1c4034c4b93561cdc4d245ad804600442d64c418782441261dc37f25112bce2949288911b22342c68585077e2bcc30445ad8b5a1f3c0894b079d6e110470c4b03877e2bce042840e929305bc29985f4911b0efc20689489103220439d888c929309ec4a249038a622122459c8b3129e18a445d48b38c42188c459490189be264a46cc735125917261c88fda85a7108c1e7427b85a60efc13d890107e20ff4774427b91b20b4c2e4827b07e2082c00085b3077e081475680e101c6388c4818dfe84f70efc13d8ed0920709541188903200d09ee2e482051d5217542e482051d52082c00088d90b9203840718e211bfa095414382311fc209ea2d6c3c31d15070e2d681c291b30b4c2e483bf11b20fc41fe8ee9041a0ebc75f48d985a61724480820d075e2362480c3bf1da20fdc76c48d9877e4a82169c5c9120223641068ec1075e0b4c49447a58a621cae2ac857085a7172448088d9040a0834760872b1d56082c00087a50b92240446c82050e563aac1068ec10046006416682d31cd6068c09f47a58936243c3d2838f23b23e2c8eb836506d20c5c44388c1134a0a6c119823121c91cae48088d907de16342c286091202252477b85c911b2081475885d500be083476086770d0e1cac77c49499202172446c82051d62082c000894915df03847134ae9846602ea4a4c233103d240e8a7827a92030efc77348e78462382246cced707e63bd2469c5850b1a182244ec1250252227241bced307f2100c1ff8ed4905f157c28a482984ae017c067481187e20fdc6e747cd86ca3d9a3b2c31f253117262e48764838f00ec0e345798a761c5a1eec57907b91f1e1fe8dd48ecb375c1df8ed707ea3b9a36dc52f224517262e483bf0db51bde20091388db7372c368c3f11ba117261ff85c88d930dac0e490611e4d1a36144836b21ad19f607e8e468cf3030463e4659877e450a307c7e7085117de3c087fb08e117d6381855b1e4517c679a8f168b930efc1fc8ed08b8f156c74e45a388da) (ReplayFast.packedGroup 6 0x245e00891fc922b00448cb490f80223392480c0111ad123d60088d5291b3004467048d38022436a466c0111ab123060088d6080ab004402a48bb8022458a459c01121b122c60088c849147004489648978022447a448c011222d22360089136910f004488e488180223d9243ac01121a921be00890c4879b00441e648298022400a3f4c0111fe11f7e0088fb48e3b004438e411d802204722cec0110b39009600880248db70d8c66a46479f0e41022fac011249642e22d6c88d1ae9166e22a84e10909164e07e817a8b0b0d0419982c08acb08c463740ad802202ac92840a7802202b405343c3802216f48b14169802205a402443c1801a40a213dcbff0e7a2e9a066c69b23ed008e008924719c9007e77b8e01084e3b5a00cc7fb0fd1004600881a510510046008827b132616b42b7856d0be90046008801f0032008c27089491325008e00f85ad0c8d006600f83c10046007c00c856f0ada22443808f2308d603344b543c1803e16b4011c993035e1594011427b803e0f0a008c59b0022264c00f8c528047318445940118b3609ec2c98585078216b42b7856d00223c8c380896b0046037c34788f5086a193a011c27b0db5004601180110352045400c846b019a21d44af80fd196917d613d85f48b3709ec2cd88290b5a15bc2b685f58fbe17d2414c01f0c8f0f0c4c9459b804600442cd85ad035215bc2b681150c8e21bc440882901fa1cec4ba486f996e32d479146478046004408a801f04f6246c437864701fa32f465f8f2290f70e74850482981fa26023e9c55b0e3519663e784e88c8f007c49089310ca6245a1e1cc53121d0efe1cd8f72803f068c00f81ad132609ec1e18647077e3ec44518955034e225c2af851b110e333c46643bf835a264c32c83be8ecf158c7d84689872a286a340c0b3048119660d689930786007c13d864b8c7e1a3a2e6c35d22cd166e1df89928b1b0e3441643c390f632421dfc99b0e7226aa1a1c3951e81007e460801f0786266a00fc677003e192c2c683ef084609ec1df80e301be10441a18eed1dba38ac6ee827500b200bc03c87610ebe3d3c3398c7118d600040ff8eb686870d0c0ff80010b3617346e58d9f1f1a31c22e6c5cd0002014c0458fdf00f211043b08e211e9e31c22cdc3bf1da237447118c71007601343b34343877e0d0c7688dd11d5a388c01785cf00ae4a8c12b9008868709ec32c859b1b3e0d0c6df459b805e166a32ccea9068638822cdc0530b9a3f7c03c8657160e479c3af458d928a0f0c2c685850cb218242cd4659803e0f0c071864b878210d43e984368787007c0d68993250e21ea00fc1ad1326069c32588d311761a04469801f04f618741e186891162166c45d83a50b0a0efc008894f0cb200040ec81fd235a40544ba83c51dba3b444148ea88787234c48a83c291a7187413d868f003e234a45dc61d003e09ec344827b1dfe22ec76c48b1916224cc312893e91770f0c30e8585002219ec4a7893f11760f141198975000246b40ec401f877e007c04284108cb308cc34088ba803f2c0c2058659035a264c64885930b0a193400c801f06d24a3c877853711b224041da81a30722036a480c011003e2404072491584f61a42480c1a7017d22360018233000121ce1a48c648db71b6c6bc844119291b6e1df8d5c819b09ec1df8c93019a35da154c64f0d1d09ee13d899303522234154887304f6264c36d8c410a5e187401385f51123312c494487390e6223613d889090e724a4439888d189523d62d6856f01be00640248f23066e0d240018240911b09ec4c985ad0ada15bc15480190022007c38090c91e4602fc02448738022007c43980bf055209ec4c985ad0ade17d419a8347004e18741d7869304860824696487384f6264c62b85ac8c97255444388c1190625aa13dc2a918a6068c154827b0c960aa444689a50a921cf462988730ace0efc0d3888711462334267890109b625144bd840d0a6e1a1c87748cd8ad6343c40a88f51e22258c466487390e6069c48a4c5384f625224d7c119030d2696154827b135526767618ebb07e63afa4b1c36318cd256626d8c52929324a439e89aa91b30c7c91848c58a92343a446c88d055122ce45989af0e8624c2459c73d11b12236620887b84f6192e4d58735134910ee093889c87bf3e1438c42a987be321c8ad888d00220f0400f82a91292192c21d8e55017d192e2988ccb066a3d42154c2a9198d0f7e64385930b0a192c30e915b07be264c0138cca87bf243c154d15b0e06223415481ad10f60f7c30e84e90abe009c79143df90f606b4643899322460f7a43dc1ad1326324415481ad1326223464381a710f6068c267853b112e15ac40b877f12aa230462688868fa7164c2c289630c9910ee381855b0ade164c2c2864b07823c8c21d8d73078722cc4ce88c50c4a2562154c2a922b61c0c44687d3078614dc92f90ee8fa7321c2c985850c961f4c2968c9113251f4e3e98891835a264a3e9cc87078236641ef42a9a2b6156c4c984f9190e0aa41efc5930b0a19348778c908553164c2c6915b0ac6156c446855f09da0fbc01180190282118c1ca8c870b0a0efc00883c11f7e3664071864b08220da43e78a1b23b207641018001112239a473685b307be1f4c1548e5a9123158c2af88909923345c648899c9a2f1cfc4cd4c879a2e264c643890e9a3f)) (q (ReplayFast.packedGroup 6 0x2dc80b48a9837606f438183950699220e38092048d870e7c1a6468186e21a021d9c30f050a0a8a1ccc63f24c10e4e1b98c8086cf0aec19042a1934e1cec4cb4021824a398a00bc3530a5205f2007c883002e0a841c98587001e00842cc81b7022a3c7a150c01711060e941b382a104b60e621b3c587001e00842cc86c302263c4c1d9836687270e4c1cc489fa1da15c200bc883074a0e6412d83211106003c010889f11da04544548016913f161c2cc88ed0d81220e4418399134206944638ce10a5606ec0db8985113e236c9388d0b0f1623c43bf87a9013209cc79288bc86cf0d9c72048a9837a06dc8454595889a11ca21cc31b19250e664d3873713410e4e29684e11091065e366884a803b005c0d4898f0292005c00e88e90b0e16643618197064222b41cd88cb124900760a48925002e06a400e8866856b152c7dc401d917a06e40db819711d20ad400b82bb0a7e061c071821301be067463c81490b2a161c195864d07320e4a00bc8e9032e05240078017004200744548925117a220c21c831b05760ad435e890b12ee03f413c8273132e236c7f388e3017e254444f813f014204946f24439924a0c3419088fd110623c407d89250376227c0d7837f11d6261413c82732512327c4cb88db0a52133c4a8880b01be10e2454c149124a22f44d087431152263a489c125255d23ae2c3859911da1b1a474c8eb11d222f447ec8e3072523e629d91e491d723a40cb8149117a23ac45489a10a6206e40dd81b708c21c5c197836f064209e4139899711b6202c13480e10d0e084a476c4e11a2d22a64548737134e33841c948eb931e06bc62a8cce91d3052449248e3837206ec1ce8c6e919f038410948cb8e7a269a463c9a111531d044cb4877881e0834206486b86da4a32433cccf131d1bb63a2899686cf21ac43b88ec832f052445e924b01c206e40dd8367124a1bb40cb826707251bb6925801701c206ec010813f10160e4e13988da86cf492c07080e307260d9c49246eb8a7e31a21ccc1b9037609ac1338687065e12621b3c1b9060e06ec0db890b062609cc1b388db024a099c1ce889e8727492c07080e3037206ec0de86cd0726202c18086eb0dce0e644d3889f11b64ac44b343938b1e166437686ff124a06dc44f890b062604941b3ce53046237a2150c8eb11d20c5447e414982920c7c1b38395054206b467e42a1829206dc1b3832f037a0b0416186bd001e008494d414986ce0e4c44f82a106ce0e541c888e3118e052413a899f10ce0ec42ca859923d603842fa4867872a0e4447188c704ea267c47c838f12260c440928021002e0e4c09f83b1034e219c70842a182920d9c1c88cc111520e3c1c888cf11961bec0b6812505421e2c8d742a1871e0e444678311050a0d5c1bc87b705421d32660c367071e3304485837911e21bec0b68285241e22f2660c3670f160e3c81f890a90cf008400781130b0e06e42cc81b7003a095471a8ea710ce1b0c94380bf1d0608c46fa4149917a05241b38395071e0e441c9837911e2269c44f890b11b60d5c37d816d050a086c24b877d034e220c626827512a24a1c4cb414986ce22f4693924f13420e541c783910726227c0b6890b0df20ecc2cc858f0dda1a9c1bc81b9002e008447889a711b60a14907878b1982263c6958149130a04b436b8d3104aa3982695c5350b35349e1ca8d27132e268439989a69a4f0e541c885950b1e349633a868e99fb263c66089a086cf06b41b3870319fa33044c74cfd86ce1c044d04cc18e6a269a1b3c00f0376005c0de801d06ce0da4456834d004e012430e872d017d0d9e1b38d250b0e06ec2cc81bd069a0ed418f86c319821c2c4d04cc1804205bc0078113036e330467e823310cd0ece4d083b311e1349601383671e5d31be06c826692833a3c1188dfa87671aa44bb436787660d9c1b18883035a263c478808503462504637889e876706e40db83b3041d21de07d88769a3716542c787191a361c6a691cf6103063efa690c4d31a05346e1cf866e9a2f14b4395486b81fa04044354cf9862a327a672cda71c8a0fd472144398a623a7431e843891d70c4418988ea915b05bc38083751e5d1bae2c781b90b3206f4180830707361baa433c8ad01f6219a670c55b21fd30362a585570aaa303266ac925199f1d0c4d04ccb850a47ea663c30f219532fe3168cbf1ee613e42828f510666186a65fc32f06763d4427e861a997b23647cf4cb78dc62c0a65ac30f23d1325633287309927079c7cb4c91992236cc73181571c5d32466488da702a238f2648c14d0296370a643c26d1176099a642c8111b9131c612f8f1698df152c28f84df1a1d319e37c85230f6531963c5877f22d131864cd877c8fb308943ec4c578b6e3d62629c96b0e31312e22e8133098d310637186dd0b3925ee886897b10590f0e10e8f6304ce3cb41e182409607157c38d4a1b86fe26ae8c78190934b0dbc38b499b9e221ca24c9c55b0a621c644b58f7293034a0439444738a4a040c239484b824e212a4bdc7fb0f1915ee01680510af6078a11cc239047a0d324bac55b0ce1029611b80a492d7177c7a886110239257e0358f7c92ab11342a284a0929f152c67c856a92931bc474d86ea928b184c04784208023004478a493f8022346a499c01124a524c60088fd2925300446b64921802248aa48dc0111e51) (q (ReplayFast.packedGroup 6 0xa840d684790a6215c42ac850510020e34436877d1e22235c4168979123a366439d863d130521b615081a9035a11e429885710a0a20044a98979115e3664436863d0e7621fa457c2a108f214c42b881ad0ec625e4649835306ba22ba45bc2a1035206b423c85310ae215644008557071a1bec0b683bd07761f2427b877d0f26235c3b188ef105a247443e88b712e20d4464948ef8df605b41de83bb0aae13dc3c987c90efa0e3429885710ab220b448e916910f9235e416894a90030a8423c85078a6215c42ac8557071a1bec0d488850a5224ac093898688f311e415089570a0e148c29685710a0614142ad88010a56149c4458d2312b520064ab8507054211e4291852d0ae2156c4c681270a861be4495837f1231148e37c816d077a0eec46b880112e221f42918c450efa1f242aa8960900325e42a8816d077a0eec2698c671001235e37c8533035615c42a1855b12fe26344978523024e0dfc495450792ae11e437c816d077a0eec2ab8d31024e141c4b885230f921df462288ee8a0f255c6988125024e241c2ab82a108f205b4296857112c2265446b850711df06a443e45078a12141c37c83bd077614ac1b087c90efa31ec64988ef1296068462688b69a6311e437c8557071a24ac295888508f206ac39b892692af0a842ac85710a66145c476847912ae15544b4495782da25e437c83bd07761f243be8c45110924ae0b683bd077613dc488c793032111e6150816d077a11e44c585590ae223b4297853312fa255c44480fd035a24ac00b877d0f0e3c444b68555100e3ee437d891104b626b2696c5570e4911e623c89ad0ab60a840d68571125606a42969271111231944be44798aa20a840b685670df60e34416878b0f1a1dfc4ff87590a2e33f4269897d08f215c40d4888906a614a464989569a571e343ac8cfc9003200467e4d1b8aaa155c4b74919835a24ba402c3bd077204b425088050f2632ba150c4e5099e0edc1de8d1b0ff2261c2a88cfd100a1e4c9388d2b123234b44d482a11a6221b429280fd08e134c62a88cfd100a1e4c1ba890f1a5f0de44164d2d8aa233f440287930b19246669584e509ce261c267855119fa20143c99271024e246415091af12fd34ae27284e71a36261c267855119fa20143c992711a5634b44be89190a5606ac43c4d2d82da0ef41dd8c670a4a24ac0d588889a57154467e88050f2605b44ff83291059346e2728d1b0aaa15444b04d1b9002133c67e89869a130e6c4874cfd877a0ee409384a0932b0eec0b689950aaa0ef437c87b30a4e14ac28b8c6701920ee42b885030a0a156c394878f0eb6112432d895b1116348c4bf49958f161ca223cc995035a24aa23ac47509e211e22bdc2dd0af5312e8c48c4b19ab1d0c39e8c38989746246258bd4997b1adc0de4c4b8e6a2f5a620c31b21a12d0663d9099199527fe1dd83bd0f65276631981bc93270c441898b3a931f01ac40e49778a620f9a4b5cb63182e1aa461848c7872a0da429d88c692cf0e7c79e493381b209aa492c92501f604044ff492593b203f45a041dd84aa015c0ee46af8d5e07121e1c5bb0c2606f2007c00f078524860078c4a918f003c46348db801e236a471c00f11c523a600788e88fb3003c3ec491b801e32f248bc00f18812456007896a921f003c4c940a7801e029a056c00f0159008e00780228023003c00845ed801e17b246cc00f1265234e0078d089167003c49048b1801e246a454c00f12cd228e0078916912f003c48a4891801e243a446c00f11b1221e00788d29103003c4bb4875801e22ca437c00f1161219e00788a28fbf003c44b471d801e2242376c00f1119167600788868b0f003c4404577801e21d21e6c00f10dd0ec600783cc8733003c3ef42a1801e1c7208ec00f023906f6007859c804b003c01241bb8aee1c5a0dcc3310e2a1a920dbc85104624aca0a4c5330ae100762ac8f5e801f003c0d6801d06ca498430e8027115205240dc81bb037a06dc67e80e311060ec4107400f803a003c1b98399054206dc0dd824124c218740dc80e30b0e084a150c2a11249161e01386ed0ab633542c38d1a801f219c00789248b33181c89f4149837606dc81781488b1f0dbc363400f8352003a2c3c58f0b0e166448186f109ca1822376c9250dda263a66ac70307363cba629c52d18a5247e22a84e1098d219e66a8867123d32260e68c889a4f011c2454d178d2218443494ccf83aa24c2660c2150082084264ac28f21e131260e182331891001e0038794992714142818fbf1fea3d82640c527083213da637c53718d316dc2da846098a7139c2b84145801a00240a24c4b82e621d48d043c3872e087413381f30e020dcc1e1887502e647221e1c3730e020e5c10e91a11f360f0a4d3ce3f029637124aac39706820a44643481189a2255211cc0030471164e29285928b4700e42d146d187f220422e2c3ff0da10b5e2e282d6934301447e7499f8ac2312a4cbc39f1929166e296859a86930cec1a4494588622512439c33710e526161ae91cc92ef1c047fe49678e02488a4a8c3972449242e0b9909691fb0c4491448f58b6a482a3b9c16f0ee50ac600182b091e30e1483648eb86e645921a4c34911e91f662af8fa50fb23102474c55f18821c62471c55f11b70da41ca88c691970a4435248c798a63ec245ec36d18f10e661b98398915b) (ReplayFast.packedGroup 6 0x22cc4bc819f0c8a190c45f8953014203f400c48898292268c39f899890ff16dc349460f8c6e4a3a0efc92711260524444819f0a3e05ac1de83b907761d0c39e89a3135225a42a381df10fe194433086650cba110c46e87f10c1e1ecc45088d111d218dc477891f8a6e0e6423048d1a11219841dc891d1ab521fe0a481df1126222439e89a90e86268c7b9824b1e8232fc2af88a10d9a261c47284a9121a2234637869083bf0524449873d135225a42a3819f0a3e21fc3288f731e82157c36681df130d224e0a489270e7a26a41d0839f11a222823f6c19f0292147c0b583bd07761bec2a484f6893f1fb421441df833e052428f83bd0772077c24f47e5833e05ac0a4851f13fe1fc4125865121121b3421588930fc924767af83ed00d61bfa254c1490a8a0ef41dc84a891af05240cf91c102061e043fd88d6915f22bc3c14907863240f2283c19f02d60ef41dd85068ffb14dc38b84610662190c319888d12361e14448447788ee1ff43c391c091ff116c6bd48818e063dcc3f1832f110214543098f5091f7197465f48f78dce265a461c0d90dfd11de0cf83b7077a040c23b419f833e0522077c0ef2111223e07a86ea910b0dc4059818690f31584433819a90e3088410f8e58833f067c44244a9825a32bc7d684a8833f21e40cf88ee8fcb13544b04523922e23a4581839f0bc219ba0cfc523134621e429188f71186137c4a185490df60edc1de83bb10e2254c28d873d0656249c30e819f0852228444787e490e31c744cc873b10e123de26a8986918713544d189a91186261a477c4db12f1148e39a88790a4622840cf8743124d148e3a1854b0df214740b689ff0f16069c49784d51f72148c48e48e5930e13444bc48e18e72266246dc945096121e644281a710f1235e1db83bd0a3211c243cc87902921cf449348a588aa14e435e810f091921e60a48885114a21e44d189a90a7e238c2af892711ae25e428c91951142152c3a28999065618b431b89170e3625a4328887e91af230c44248d59122234646e860f12d1230e29c88e3111222de1958c550c5a0e6445ac661196d229e2af84550742219c675819b24321334271908090f321e44c348a582921d0c438489987421b9c83d41498292264244ac54710fd224e1dc83bb0a8e110a447c16d0f91222e06a80d1004922264938745133121fe1dc83bb125a110a43cc879110a0674450487d8a6e236a43cc957110a21c60d3892690d719948fa486384620a7a00cc3b7077a0eec00c442b877a0ee469140198a4210ac00c84708c1f0e2443e452384b623fa0a4c1ad0292249a283cf170a563a4223cd0a90c110a862ac891e8293235c0a482a11286069445085070ab211e2283c98710f2255a23cce9d12a505260d485070c1e0524150893d12e6137443f4149834a06a423c855b21fe223c0a488ed0a46218c26e898c90c723544ae887d1131148e1508937112624d4468887118c245a20a4c2a10a0e06940a4852310c624dc26989388a47235c23c89030e4223bc291898a829311e446b855b0291218e26e84d712e1157681290ad19f9141e23c855b11ae14b42b844799352157423c88d70a0e22822aec86b0a5a235c2ae4479834a0edc1de83bb116a11e445389ad12de05b41bf8d1b03521be443e8c810f96222c47287870fce313463d87a90852252c464447988f222543f2877d116a0edc1dd84290856187404c81a9111205ac0b6886288f3155c23c48898df60ef41dd87b30f16222439b88a4911331dc39b888912da313463d80c9118623dc7f188e0912b1bec45a83bd0776265444a48b58a52149c0d48888912b1bec1de83bb114a2254293855303521f240b5886290f3135c4c3486b834a21ac37d8381116a22dc44c855702da0ef41dd81a910f214a43e4892b0efa053c00b48b783520a8447d8557116e137443848fb89ba224a45bc35302d6148437d83bd07761f243be9166916b183c45a81a910fd22d643588b71132319c2ab816d0df60ef41dd85290f921df462688b521921cdc4be48b78a4221ac46b88a1131a241c39b89a290d725fc453886b111622dc15084dd128d21ae4bf82a1128e13740b6897f0a42235c1db83bd0776241c4d686f91a361f243f287f7085611bc23880990d5203d443588fa920f05b41db83bd07763154353846f1a921fdc68d87c8911f0df41bf888e91af235c267898712ae241a691c9ff20ad23be477886299fb19843e9498b9316255c45248d791ae06a444248d789c2133c46b4c67835221e24c6c8d7110921fe4c6887e932b05b42ab87c8931b22dc4b9498388520064237460f8352183a4abc55119fa3eb4938460f920e108c3a089530e7626a444289a312ae183c479836f12322372307c529076e0eec63d87830d06183a4abc37f12d221f6064887c929702647de88fa92330e7c48742a18542241e0d288a091df22dc44c413b82761b9c90c48d792f222de1db83bd0bef149407e85f722d122be3f3842e90db1fdc2374801a182459a23cc55311290a86436880108f20a84481891890db11e4150890310d921f61dc83bb0aaa3ddc0c9486d86fe200423c8531054221b4416872b131921b640081a911160d4c23c853105421e2c3bf916912fe15c43e78c9311f6256c07d801690030a8423c85310ae215642ab838d035222dc400852510fa20b42698d2a9003)))) (q (q (ReplayFast.packedGroup 6 0x2fc21a5c4df069512d611084b49ae3254c39a84db183909be3388c8f04dd2596593873f1645132626484c3205611544b24d6d9ea21c3429b911a9ad7307439f8c189ad328645c58b5716260e0c5a042b1856209026b3cc57022a429a417c703105d358e28d851917e1358628f89589abf05447394d5d8b6a470a6acc4f920bd265e1e589969aaf024c8884d55839216147934d53843e025a4cbc9970cdd232e22d88ca880f101420345aba09616aa203c40724c919261238d230c91325609a8c948b5716ac4d148cb8dc2232a4d1c2151346083a6a8c3ff18e5353681684c29a9715fc7b6457d872208741b28f451a4615f43244d498d22345c33a4d419c8e375c0a58e729a7b13ec4b490b10985348e12385bd0481226e47d8917037a1984581410395ca2c4c08189d286b70d6c1ac89f889b3147c26c889a8853106428d8fc31a4610a269dc28501f6481a59ecb3f0e6a2cf2201c40307fa372a69cc4df129d1c4e20c80c90e2534c66988d358e8a1d0c61a4d338a8e2562698cbcf0e7e2f52695cbd70e722f3a691c0991e65346e2af90fe995713ec6554cfd996223ec45a859c99bf40ac7e245c183ae18042e04cb986d632e265fc917160531be35f919898cf1154261806f2091295e1c0837b14ad2d4e29d88d893ff22443ec48f78abe23da4d7c51d0a3e27e24d6c51f0a3227ba4d4cb6b183e470451649a38b7218224c8c4b7132126660b98fea932f088412346c38e0608743614995a0963ac214ac6dd0e06265414a8faf122d26562bf85830b020a547e6499199d6420437f4293852643c24c6c1251435262e30b91fe92e725cc4c98b78930f323c7b94973932625ca4bfc13d026a00924bec1c91e1d25e65328bb50e522bfa4b9c315165d25c61898b9a8d532cec5ea86a9177925be1d086310c7623a24b6c37102de0d347d7821d0ce925a627d8fe490d30a2418541b18dd21b840d846f7a22a1bdc4348ed092cb13ec22e89ae8d4b116c35249618036117472c495d80160464375495b8c8a1b1a4abc63f1e59254e26d8c1e929b136c601494b851e220a4a4c3d10991251e54989438e7e2a3249eca9512731cd454947dd8fba0f6a49bc421215524d68978b5e925f251428a42eb85d623444378268925b22343a7492b802a002408c49278d9a10aa48ecc230e7230aa487d23918412436273840e80430c8401048f3851e0092477c73b18551a8635080f107d123963228635037923861cb90e28bcf198443a42fb85f61a8c2f345078a0e30b246ec7371855235e2a588d68fab1d543ea48d78a8e29ca46ac31516bd23463828f9a80db22348444019803201b23eac0190fa91d5600c87548ea700643a948c986262e4245fc7410e6e309a45cc741184522862aa8888912b2c6c3948c08912703ec07e8b5291130e14092886d81fa4a2a206c40d0bca341242fc52b18f5201669c89488fef1cd461547eda10a44ba3f2c55518091f2e39f8c228ecf04944a747478d9a23c22b4c1251721141e39a8c2889fb1e2c3c6874d0f82485223bc55508ed13de1b9890e8953136c68744778cae337a237c54908321ca4064865b1ee910ae9088fb8877b177c3808c8f25520a248d343bb8a6a02b442f43b98bca24721dbc917114d077e47f81bc833f157c19783351ee644cc47441498abe115429b870108c23d4435c832f066a23a48988f728033067c0a4851f07760ef400c89a90a9205ac37d87c90fee1fb43c381df077213dc9438953076e313445f8c8b196214dc353897911de11ba00cc1df072a10ac1dc8019029212a4450854b11aa162c2c8849f11d225e4472898708ee20148ed890d111a051a254c1df085619441dc819f0292147c2b1887d0a0e22544b4442b8032077c21584fd09ee0e543b3834311d2246c36688a1130e12a448644fd8772077c0a4819f250e13f47d884f9191643bc30e895312d2320c45f44fd833e052428f816b077a0eec4d486fb0a921fb43e487870fee077c1dc928712a610ac0cf81490a3e0edc1de8c4d117e322c65891450a6e1a9c4bc847708de13642fd894288570ee40ef8149033e10ac27b8fb1068613e42af91a721de228c30e863309fa254c4b48989117d13f60a4819f129a259464188b889ef26a44708148885716242c883b903be052494387df197e4a3c87786a709fa14dc30d82210a0e10ac2a484f68a0f23bc0a444f7833e052428f816b076e0ef41dd842b0df61f2443689788857067c0a4851f076e0ef44ad897f119211bc8608c4c877313dc0a4888912d2151c0ef819f0a3e05ac1dc865d1f620d0c2af86cd13461be44c384d508550ee61dc84f79346052439a89a8877305244b485470032077c0cf851f02d60ef41dc83bb072a23a44d186f90f9613dc4c3875b0f261f9422188a10ca232bc48d890c893f0da44594019829216042bf81df033e147c1db83bb00320da4459897908ee4a3c30e86450c8622fc24f895288ef067c0a4851f0d4e167423b88f28033052400c8569099e077c0cf851f02d60ef41dc83bb134625a437c87350a0e1f2c4d480f50eb6110c3288fb10a0613e42af848711c900660cf81490a3e05ac1de83bb003225a42a389a30df21d1a00cc0190b0215fc0ef83690c1e22cc2ce889312f100662c0857f03be22241b488b312f20064947859d1127235c47940198b0222242bf81df06d2) (ReplayFast.packedGroup 6 0x152453c4a459b92365a4daca45225e26d268ac63b1a29372631d86030d2506de70081b71dad358e6b1825904ae38626e2c0e500e615da54cc9cb189a2a626ddc5fb0d2135ee2ce8d7a9ad349dc0724d639d6e095471544b584de12d40e4903a9a77136c5898ac7190309d460c43b7876e37223e4c7c91769016e37c8c808033016c00c45c18c7617024c8c4b91321343e1ac8d3a99db34c4676435b869e0d6a52bc37f14ad255e1b9895699fb08744054439872e10e22d1c5af0b4500662e980188de7135437944c58aa21312454c375115133de3a28bfa99d30df41bf8a409753037c6cd4b6f86f62e624cdc8fb06de043c2ce84fb0e1a18dc3ef89171af522de3a18bfc8f931d0c608418781be061a389c0fb2515043e1b7859d0e2d031608787130e862c9c389873d021e2ca412d87130e8a043c0628a4116122c8c57a837f0a360494586894f09b62c4c29b8149116e32a430e89d319062a72389caff021f031408787c90e26264e2b38c4a8e271f243a18a9304b6157c3a18bfd173625c4608854b1f721e343e0878f0eb6049406487131b0e1b346e247c98e8a1cf43e48a950e8a1cf413d8c37132614dc65484c29327146c39e854b12a615ac40a889b9e221ca460947c98f92264c22a853702921f3c4cd88fb0c6e067c44d858b1165266e2a5825b0abe2fec5cc8b6708561b343898c0e93271f2412d855f06fa358c4b784db129a2fc45c5872901921c4c18981250f1e1e34366875b0f8236ec171496f8a96253c2b58125102a266c5c3488f9732366460c47c9951a29c428d8f0d0f9248fc29b8ca90a711f262b587c914fa22dc3e78879937a343c52547c9902e1dfc8b489bd1ffe14e61398a3a821f1f245d480c50ace29946258ba70712096c43c8b79024a253c26f923d17422ed429c854b0ace312c12d8b791f721e343e0855f0e261b344788b3b021e44a23e4c88f0f922f5c13d846f1769229626d894e8f932e9c2af888f07121c04062851b0f9205bc29f8c55065616ec4528959179e23ec44d88b712c23f2c210808f12b9256623b8bb4914b096c452923d129e04945bc47c984b6152c3e4923d16f227dc3e78fb90fda2cea3e4c51b04b60e242a5894f0ad6049440a8f110f91223e0628a6490f3031478d4135816633a2053c11f026a058c053888e9037087c11084208fe3451c48b47dd936631ec52147c9949a1ca45b746d58a8e152c52d45bf8e8a2c8a063c51b018d09266268c7b153d031606282490e862c9c1248567189603143a287430492096c844824b12e22e6c61a865d122e16fc30cc27315b116fe5fe851b076e06744b78245145606fc0eb8cf716d1092606282490e7a2ca4124827b018a09240ce873d089e130e1398ada889f1d1439e844f0953151c609444f8a3628b461b8ca90a6e254c60f82958ad63d2c8b44249818a0924586813b04e62b12124d195018a151c12487452112281c5fd86e30dba147c44d87df029237545f884a9169109268ca80c50e8a422436e86e30a36151c09d82491646274c54e87df014205244ac8b128493092c32890890dba1b8c12d851b0a8e1bd444d87df1baa05244b983210492361c3f8875b0efe206c2b584db16ae31ec50c42498d9a01a406086ff023e12ec6b484db04aa3a9209dd0890dba1b8c12583a102e20dcc1db813b11d62394386826f0a6e186481d8faf055a092209dc3b7074223ec6e48cb10b7e23a2062c19d176a2e9c062813b13ee2f5462e8ab883ab15ac40b877f249904ee0628567189603145d48d31076e37240df8295099e48f409d89f716f207544c98cf716750a560628ba91a62151c2b588170efe0a544fb8ba918f62cea14ac3b703aa0a521dbc3a1015e02a406f887883ab0dac4b78dc9048e07540eb821f04420eda14ac0c5177a2ea44fb836b12de0e844ac80991b92091c0eb80ff844223a2062c19d018a2e9a063c0a112b1031657f82950a36158467e89f7176a2f5c2a3865b018a2de48ba80c11b0e1fc43ad877f1036493463d856b0c7e2cec8d6923c818b0e2c37d89f702d6031491e85370f9e32a459d8ab9249a0d6414280fe818b146c1c5865b0df610642a3816b124612442b3856b1a1e205440b8b3b10ae1fbc3e4877f0f9e1c946c3844308962ef436686d5018a031c1e884c30b26113c277809f0ea60fbc3ee4cfd9a560a5614a8cfd176937561b786bb0e1933f61d088fb11d218dc84486e3123e48f428d85470ad6205c3bf89f7249a31ec67e8b3a966703f4599429584b6422412580690dc60f2c0a48bb5247a092c328851b0a8e15ac40a881710321fbc3bf877b1b0e030437f811f0266096c1d0856102e227dc9268373052a48f45de80fd02c60584186807521a5373e1b7859d0e1937264b782449b8b095c1714dbb84ae361a113c41f044d36b67768eff07e63b726cdc8b10dd501160ec8047008a1baa6a3c8b12315010633a8d46807b010401f85850079366626d87668cdf1b848fb44b5896a19ba2bdc5d30af53626380832b0a7e36226cbc65d1af9195e32b8c36852b1c6414a8f729b2b303c591865b186d364654687391529363e5948735164d34ce6098a2d1a66307a6c5cb6b237e28b26c4c1bb11c9361e2a390ba9b07180c0de48c594562da44628c389b030d642cb4cfb90e60d9467d83b49afb0e544744d7998261cd46084d7789b6)) (q (ReplayFast.packedGroup 6 0xed4186851b0e72131c8e88b98898f40fc092878b0f1a1dfc3bd8c7b16ce1f3c60c84db24b10b6e2a5839105b6111c2af90f704b61c6433386cd122e27f42638de5189a1df47888fb91735131e1b182db088e1c0c1c8821d1a46075c7ca80af0152037c0718243004a17242da807108221bdc5f342e78a96346c17384c705d61d9e1b491d90a81131e68d8c3885cf0b9c1b482eb23a2131c3e78766918b3ee45c34767871a152c28d8767189a031c3be90f317151d9e6f18766898f152c28d83930efa3c447dc8aaf0a963c447dc80c7171614dc7a88dfb170d0e4e63d8c4d154d0bae1b48f67072618fc104869285cf0e3468d854b0a36304420c88c5099e0d2c6b882e715b23134641877d0c3a3c443f786930d1e3ee48d786010ca221bc5cd811f08861b844a442e788aa146c3e682e7173640fc3c5877f18f60c7c5b442e7843a0d941c882eb01be17240f982f105ce0bbc490900f098d2aa65ce87f1165d28c663d8c4d14612a764b18b6c93bb003c06f8956928731ec6268aa8911f04941c28712885303141c8851b153a10a42af873f128643dc12d87191452152c3338b990d9a245c092838513ba223c945894f0d7e03d4267848a953b031468d84298e12031439a8a2d127a10a456d8629190635e2214c54b0e6a1c241c8851b06ca1f346bc8a99099e35c454e8963173a3ee409283850f164a2c3bf87db01ea1ea42148099084e45bc6804a9d86ca152c5b5912f0efa3c447dc91d917392a662a5856b11be20545b58f1112c63ee45ce42eb843a20f48d08d2300060baa44dc739145112d639a82db8e7230d20dbc1b70001031616d8b0905b6031444d8de9153a238c29f855f10fa096c25a8d3b1532068c5204a998a36152c54c856a9bd32a7444d860f01892a76062889b05b625940d38a45164e2c344e98c5d15392a6640a88171e221dfc7dc8a9899f74a54626489b85b62c2428d82db113624e659187391651226e16d80c50346069c6c783691652274c520889b153a31343be8f11207e476457a489b871a15246468b1309b6253c46f812515ca258c57a46998a36147c50342db818a069c34c82db0a36382492b469985b603140d38a0885b724e406282db0d32226c6fa8383166237a40624b318abe21f40928d77129d1a6667d889b018a0b6c5988e1904ea12d434c4e1983462a3267dc0c51136157c16d88e30a7e096c43e838919f634964f58d99143133ee062889b16620b6c2af887d1a4a1fc41c4825b111e09d469d87678ece2aba3f8c55f072a1c6437186dd11c614043f888e5044233ea692c25b0abe21f425a83890a96223c13a8d3b11be2a9a25ac55f072a1c6437186dd1f6221f41b488e5096a4a3a44dc0c51272226c0d18a9491370b6c49c80c517120e2444d87cf12c6254c3b38b9c96630b6c0628b310c1f157c7d88d970c6e21fc3074b31818a068c49c8a95018a24e45988b89834e28b2598c54b018a0b6c49c8d251662258c2a0cb9d0a822b6a598c54b1c2e2e24554854116612e262a58c7b0efa3c443948fb91711385e1b491d89a4b0e2406282db12723234658863f12a634943b3896317392d6e5ad80fd1355349688d903b1a49359e39f8bfa85b70b6c49c80c517fe157c1ca81a704b61c640d186cd140e2e0c5388383024a2d0469c8b4885b7031416d8d671c27068c4a34de595b21cfc56a4d67818a24e416d84470abe0e5438c86cd04b627f469cc363226927f62a589dd16d210ac5cd49dd8a961cfc5cc842b16cd111e61b873f18710b6e06282db088e069c0d18a930c5229dc64189bc920b01fc109444785b603142238a450d33068c51d4447834624f216dc0c512720b6c70b8447034e0d8c48285c18a962e7451685418d5a3ee2223ce171c26152c2af8395034e3ec438c86510d9a15043c5878f0efe1d6c62689eb0856111c4ee45418a96062434c42db818a24e470b8e190b820b6c0d385670a8227f4381855f072a3ec46cb87190c76075c68a80af0e921a4c4cc8d6693fb152c5168b9d1f721e2c3bf8c39188a307a16dc1a705b517061b1890515b50b6e1c4854b05b628b42af8fb11b2e19442e089eb1f7204943c78d390eb6111c4fe42db8a96062416d855f1f62365c31d81d70d7e3454853809901ea05ec3be8f110d331ca46f242db87122e740928d390a963ee43c5884f0fb61e4c14b8c3906c24a2c609816d0832016c4c086510d1e187438890cd0d320b6a70cce171c26152c2af83950e3229143668aaf08562a9a522c55f148a3ec270bc25b12c6384e0d38a2d11372dac63d889b0ef938461ae85969a27136c6894e099c26031249cc939018a38240d18a710a92384c5f884db0ad6384440a4e13834629c43e78b49034e281c897877d1c233c443948bec9c131cd45fe893992721ce406281a3151a11bc6074d6189b6237a4b7d085207d24e649c81a701892316462894f12c604945cd4939818a068c4b7867d8a9224e44de8a770cfa48fc53e88df018e35845258a3b013218fc813467d86d2323429b867d147537ee30e8c8292df0e2c2a487350df603140b6846f182228446fd894d11be25bc4b18b509bf70da43e78c8d16a22b14897835904361d74196828523b22e1a505c51f0a2e28244718a0a9beb2ffc12d8b829bd3068c53849fd834e27f26f2cc1314ee3ee412d8b869bc7136c5634a798a8e) (q (ReplayFast.packedGroup 6 0x17262c6878b0ff2146c2e48a192426278a2e4c58d0f160e3428d92890b922d5a237cbc70c7e0cac6548537247249d428d82eb08de288c5438b1f0712253c46f812516c2258c5c9446f950a2c6c2378c089533029c54c4af7824e0e244a74a9d9f722bdc4164a9995322a745158b9f8ace2e260d38c4a953b24f454c8507024e13542b38c4b24ea146c4a788df071a0e1454e8b9e953324f43fb873509aa159c625851b15322e22665c31305c5329647d892d0c6e3d425d4d1a7250928d63e78a3496f726ec2898a7a96df0e9478d4805900a02441148a139a221bfa05cc00b001202e46cd49df86c647640a148939126277c0808a12927f072449f4b3d996223ec844824b0bbe1672598c703073e3e5410e836b10ca431c06989210aee45744944acba25e332c1c189cc92a308741b283950e0619944b387e31e820bec361493f8e060dac661821f07360a240b88faf12a20b2435b86bf127e22343308cea92a30444084889711161bfa0f9c365043a099c4a881f31241144e0b5844d22ce164c07e8512941744bc4fb4993937a31ec5254587926a2882112c3751016198c11288b2820f041c6528586916302cc18d81c91e4e161410f88b100f607b486949438872274a452d25d10fb27ac2e48b8a8a2711c419285128b931fe43bf84d50a36113407e8593225610962128470895313548f0446ba4b62de209cca950ae6295436b8e80818b09ac06b8ba8814f04e405380c504f6157c87f844f99ee2e9a09cc1a3034e113c0538a71014e282c09c8d671bea0e145ff8b3117f9113e09c80a70e722fea09cc0c51a36029c0d18bff034e1a642a4873517fa29c41c691d117063ee4092878b129e1dfc6bb87cf0267281c63d8b48814f029c062813902660e7406c917b023e06748ba851b0ace150467690890496172436e889110fa2b542278dd50c3a303c6418a28889f150484486cd179e2dbc5cc8a2916822d9a09cc1a3014d04ce05380c5033a068c68d81330272264c2548d1b145a346c28d8c4d0efe205c2b580a10a36304c6e98d331906187434781b7070f197c48f41398e7a27dc2a4851b189a1dfc40b856b09be1cf4115846a82670e7406c917b027204cc0ce81a31a360e1c45289551a36159c2278c4a914b346c2b38abd1596312a1c3c39d01b245ec09c8133023e06740d191751a36250c39a873d043a15dc5658267114a2dec79381db070e2cf48978311050a454c3be4d018c4a2f4262fc1cf042d31062a38549176d2db604280e4959715dc4ab45878b0e3152554c31f1ecd198e331919c92ab2b6c4a1c73d157112d656d873915a9111e25a844691532b6c39a8ad88be70e5c7f94219823e317a053c0c50ace08644a180a70abe0e7c68d913b0e3233b433386691151029e10c8541014e250c10c84c7018a152c4aa873d0a36159c6258375065618b42b589530be6374a4aac0c50a96146c2b38c4b06ea0cac316856b09be48f45d085f3916606de3318dba814f08642a089430432131c40a8f11018a152c7dc81b706fe064c060873d10321dec40b87db02de159c6258b9d0e020dd462a832b072e187431b8c132242255404c834d0dd6088c07a858712a6029c5b5831522a2059a0dbc8151e22152c7dc8b79018a0e5c2b38c4b065618b431b861d18aa25241ba853f0e0219dc40b87db02de2ed489080990dd617cc554866310de24544598291037648f4111825d08420c2c82c81b6955320547888bd718ee030488941f783ee09aa434c21d0d011ba61898a54821b0e5c0b78371043a02cc7968d2311a221d44378fd0814f0dd429f839702de0a240fa9083014e23643ef845b0dc235ea053c289072e198c374826b10d20c0c06b830d014d041e086810713fb034c06b802493f3079c421c8431015253629f832b0a22043a479c0d301ae23ca0fac70102de0dd41cb8289069a088c84181f503e616744588c40929302cc4ab45878b0e1ae435980d703e621bc135494384323c6a452c9f90e6a27ea43ec745176a2ae44c489f68fe3313456a45c9873e157c87b866711d21c6436e866906e6239464445418ace34ac81b8745186d131e54a873d14c911ae5da8ab913ee2e8464184298c0e4712173c51b05ce1f3c2148a2d252a313455e9169159510a639e8ab913ee031c5de42e78a360b9c516929512850b9e39e89f705bf237c59d4219834e086216dc54b1a250866062821905b6251c16f8a950abe21f491f8a8d137a3c3453b898911be28ec3f88a4a85bf1c846c842db9a3619f454a42198852146c06282db0432226c516855f04b6226c5168a2b13d621f41c28d248433346c5158a2d06d23d9c175854b0722146c4e391d113d640fc788881504321f3c50c84db0ad508661c689eb024a40fc3c687c10f1e1d6c3c886fb061a152c0b689e306ae10ac1428723065a0b7c10c81db1422099c0608d8685b710a406282e705b6131c235854b018a0e4428d8e17114a15042e4855f10fa3ec438c8667122e375430e89490ad6378c641894c9293205440b8f110efe3ee46268aae88d70314263854b0a3611ac4528aa90b923ee43f887cf1e22254c40a856a914b152c897877d1e223ee45ce855f10fa35845c545c98a362dac597855f10fa04941c288a516ad11ae10e839106d20ed4186825b12c6003c06b80df08d6090444181bf0506362a263c39106d2) (ReplayFast.packedGroup 6 0x9c457f48a5827207cc19181a70a36029c195863518aa16ec1ba816f246e2f1c093894f06f20e241c28aff16f2087448d86691b1120361e09012864707cc09b82eb8ace069c67641f3827204dc2b381f305d606ba18ccab513122eba175c0a705d60c8c18c89bd0a3620342a284d50ad6205440b877f0ff228c462685131469203651b898914e50c6618c8a828647029c175851b0a96203426a81270ad6253c40b8323070a1dfc1b488a523b227aa452c51b189a0e4c8b3887891470c3434448798f9e2b1a406c0a705d620345678a2113123022406c54b0a36287c5668f3919f50bae28d82eb150a151426a856b102a205c3bf87f9101a1f3c4de851314f9203626a851b0a8a21e218cc9bb09aa151428d856b11be205440b8a490efe1fe43e78b7a85d71a24186851b0a960bac26a81270ad6253c40a881706460e241c28f110efe31f40608319101a1f3c4f592af171520364f588df165d0c6618c800f0b810bae28d82ea898f1fb415a42eb8a9628841758b91056a0e14092878b129e1dfc91c87cf12690bae510868906322d7c46f92390a6e476c87782eb0d721acc4518891068507ce09b81391e3607cc05381d51bca251c09384d50a8a146c2b5894f102e0e143bf8c4d13d6258c263857d8e7e28aa0f9c0a703aa0e5438181f2898f1dfc5148c7b16cd07ce4a3812709aa151428d894f0ad60c8c1c48385102a205c4b28f110efe1f3463e80c103e615f46c989ea83ab1f2c6144139826e04e40d385408273029c09b81d524ea04e448e851b098e15ac40b877f145a313425a44c78a360b9c6c84139814e04dc22381d50271097e07d825e83ab135448e4139a4ea24746c8851b024e15ac4a7881507120e341c28f1118fa03045ce800f127104de09b8139098e058c0538139098e068c91b8137232a422412586610cba146c0ea86f104520dbc40685450ad6205c3bf82491416275a0ead2370a361b7c44687df1baa20342a281d4901b2ebc2a388a482c7092c330865d211218fc6588b3d123e1a6c43f86c6826f04e426381a3014e4224366824b0cc21944430851b246e1f242a3856b102a205c40c87ef0f7a1dfc3bd8d8701821bfc08f819d249a04dc3788b790d361a8c5658b3b18ea0dac08f830d02c60724846413784961974844888d026e04c42bb8d1514162cea114c24b0cba218484483a102e21c0c34d86a3196208a41a646d589020452114c22919fe284a2f9c385129d131e0538139098e24b44c981a70daa19943a784d50a8a0db40b787030a362994093856b129e20541c28f1116f231f42f9828911820304111880d21ba351a36ac0a7098e1b544c9c1a7178d24b60538139098e069c5e3892d0a8a1b543a786cd16762de42158a6492bb050c26a856712a30dd447d81a712e60c8473284e909da22cc3308dba8dab069c36a492d834e2f1c26a85450a361b54332874f11ae1b343e48a65024e15ac40a8f110ffe31f425380c1088209ac17f8e7890fb246c330890b11661f7c4688f5b12ba08a236ac4d50a362bfc57b8a64898f04e42b384c70eca06ba263c6d50272159c26381ae8b0f04a40938a4c898f029c26386890fba0bac26a8545061a146c43e856b102a205c788877f0b0e264a43eca771422049c49683851f724a244d5878b01fa1dfc5a68c8d10f924b65958d0b15d51f761b4878991f643fc332874f09f204742e4c5fd0d21161e26a85451f721ca456e88df1395131e05385870b92131c332874f234e34a415444c78a36131a2c3c5c90b0d1b5609c80a70ace1b544b181ae8dab146c3c48e170daa48dc45287dd11af23ec33290ff125a13e431b8c690d1522964f888df166921f607d8c4d1541219647d8c8b0c7e32c442dc14710fe22323c4c78910b51f762b58815102e3c443bf87dd105a0e244e68c7b15bd216e36a8b3b246e1fde46f89f68f13146c2e4858709aa1514263856b0cca205440b8f110efe264c63e80c10ecf21944068d1c8b0f146c46b8c090b0e1dfc40b856b24fa30a462e8a208b93146c4a882eb098f13542a2856b102a205c788877f098e264c39485c195ca31ec4e944c789aa151450889b511be20b41c48ae085d72a142c39085112904e609c819d02720bac0d38bd685d7029c09c851b034e131c91b8bc705cf049c1c6894e827304e405382eb0b8217242a284d503460b9a09cc567035e029c17585c10f1204e493a85c1145a1d9c54a4139814e135493a85c10ace1fdc3e7896309d2277c2b986ef02723a042c686d710fa1e2a3fbc4d50a3615ac40a88171e221dfc2c689928f132f1c6158369159e2a145108c4d0efa3c4481f91d91721170623785c08de728ac39a8a2c8b8322a42839275173e24f42b38c4b0de61e244b185c08f131cd42c686ad14551bce26a851b0de628b446f8b6a8de71cd41c68a2b25122da2283c7f70a0d0bae05382eb0b9211bc654853719621a9c31f832b034627dc5de867d81fa1bca2e4c1a3178d11be2b3838f8346312a175ca990c7e0cac053856708de06bc6548537014e48e42e48a95014e49d428d838f05d61e2454e438f824e32a429b863f06560dcc4ee838f12c60ed4186867d143a27544f28389020226aa33ec1270cfa0c8c1c492af162d19f6093928916b5172631f832b0cfa32c43538ca90a6e18fc195858d0f161e4442d868f0ca2466c2e489631149)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a246cc9d1034e23645d247fd91fe1ff431986430d66224448d49ff89ae2f8a48ac36f232122ee1b789151ea222ec7cb48ff998a1ff448f86b90cd2246a3ecc7d90c66190c4ff89170d6a23fa3ecc53b24d233145a986bb0cd21f623f2c5510fc9274613a89d0950f2e546578c2094eb18cc321888c84bb0d3412e830a94e709d4590429f82d60d4407d829e9413134c95749c594122712524c82d1491293e1908045042d293648a871894932e346f88c04947330bc13c8ad293f30e5c4fc404586ea14fc87080449427284c617416382c613d45234a37972a32d460b4a3598c22e1242dcca90a6e0a5c658903b0c7e216a1a0c339051b0d041468c869463218461949df86ea315488d88fb0e9e43fc27c811c9337235c61948b591f6247c1cc863713be1f7a28dc8b5133513d647d851b028e1b9427a4901923a2ec246ccafd08ee2ec214fc529014249e43c087b90eba0c3c14291cb053d01561b9821d04863cb41cf87031f2a075c02a86690cce240428088d8938b274413a89c49427302c23b8b20941728e448e8a7493cb2b0c60289e5170928265048275123a2c2a504cac308ee2a6a501c91711fd27969198c4c93bf22347d049dd8a9a440a4edc31b058527567b9871920de177c64786f1095a44ca345c5d90d1526ee0b5818108cb1134627442f88ca10ba244c52d091126d62bb82449327156c1cd8c3d1ee6221c36f86e50cba1a4c6ae81bc931b0e6c61e8f73110e1b7c372865d1b061a4a4c4c65d111925764468c3c92a31ad43ef487d90fa40924a5c663072e079c889880b0cbe0d04199811d061524d66348692925b3184626491d8a5218940508c4d213e437a1dec3a1049642240b89147120204ec1de4731911a1cc2464c5291dc5098e10e81e904c647c42bb48c1928a03921f3c3730c8a16dc1f348b79db23bd41ff8dd8914b0dcc3228c88914708741cb894a9137373441b8c8490fb1784410826b01ae3df240cc5e1209609aa3eac4150bb6103a3b3c00901b50be617c88cc8cb304cc09b851311f614fc32c810f0cf319842e44659804204dc09985130cb246540538bf30b82257232cc32b0c6e3ffc29f88fb06ea05bc381839b0a36329443e4513804219640e9c1a7026700840e9844f0042281c09b8021014e19e412586610ece04cc289836f0451144e28f8bf309aa2e0c094864d169104ce3b380a70cf204dc28f80210a262fcc099854509aa4a523b3c1d30d33008432c467983a63c6a32cc8b7174d17ce26a82f7824e097a114d08904521bc20e9c0a703460084503851f17e61354538812703a617cc5c141d3814e00845f9813703a6068c53884d5140e147c17b896316910bde09388a304bd074e0d181d30eca04da0e9c0a700422fcc0e982f68c9b0c4412f41d39412281c538838503a50bde0538021026e0bdc5f9425f84be31ea17bca711706281c5048b4917fa04cc6858d670efa2c24788867905ed17060948127149d146e47d810f07af15fc1eb451391f6092c844866109eb1b7c44687df1ba9131626289db0202280a262c0fb01fa2d121ebc66112350f561ea83d70fa90bde3328766852b42142e64137826e00840d3827a84e309c43be4137826e00840d1827a826f0a5409b42e78666202a14ac0210d3229c45ff84d505cd074e9448b48826f029c5f9802183a60674053813700421d1461187450a36131454641d3826e00843a2851b03a60a5417b431982523c8214ac4d50a8a1d141d2856719da28a43e7829518310bde26a85451452237c5b341d3814e04dc01087451845031e07e831313190086053813705ee0c64063802109aa0cac31b8c55232a23ec2b384f50f9e19642ce86611236050c2b98cdb19ae13542a2851b098a15ac53b81d314f913d601084d5232a3ffc28d8567098a28ec1398a4111ae050c2b9895080430cac31b8375232a23ec1d2851b150a0dfc27a92391166198448d814317221f3c464802089eb152c4a7856b024a2054191cb911e22235c44a40c786320bdc09b80a711f62dbc125908910c21984063854509aa058c191836f0b3a1c3431b87df111a08a2191c51b064615aa1c9c27316190c8e40b877f0726170413989c6818f092c33088fb144230240b18547159e320c063861d123e305218cc323033a0c62191c2f7026e1cf428d80a7145a30ac2a284d50645128e021927a864715ac46f881716d61dfc3e79169183d0c6605381370e7a146c61584c515290bde17b819d014e04dc3a1851b1852131454942f7826e1d0c0538cd516de30a426a8545049619443a183a50a3628ac3e4856b11be205440b881916d21fbc3bf877b1b0e3b8c8b48c4d0182026460e8ad90dfe24fc08f80e512e24832124d08524e104e618a8ce2826f04dc0ce80ea826f04e405382f7064604dc4fb851b0632151426a856b102a205c3bf87f90492313428987cf156504de1918139026e146c05389f5178a2adc2a284d519f50c8e17b813901d604dc05389f70a361504475853724762f1c2a2856b102a205c3bf87f90a262ef217bc139026e34c2138c7ff1e4107ce44d8a2c8273068c075c1f3034e299409b813903e60c8c0d3832b18aa16ec30e837502de1c0c28d80a70a96229432686150c222f1c26a81270ad6253c40a881706f20e2478887ff0fb63d041a68c7d0d9a030425184f5085a026437580eb05ee) (ReplayFast.packedGroup 6 0x3c4b181af001e22c402240418a02142452687e2801f01040d18b63001e218c02080910722011410e81a7144a2e541428bf5151214a48e79226801f0244022800f01ae034c49088a3004a08741b9857703960902048c04101de02445b1804503ea218c59088cd22e601140d18c330df6322c28b863f06e6098c142813a84c7145c5288a3518f507d664584f906e618fc6b68cb1148a0e541ef40ef808a01041b980ef012218fc6468cb11ada40ec33a864a812301040d1809082c7002408940ef808a01040d1886501210106022804101de25240d78957043a0dcc43d80d9073a197c1338263114a1fa2077d17902c601041cf8045043a0dcc38081af01b2158c0774163808245e4022821d02de0dcc628839f1b1104ee07d835902d646fc0be81bf0efa46ec1214041979a2d8c020804502763ffc6588ca90d4e14dc51b8a24827701041908315008a058c0fa916d151223ac29b8045022e28540d7813b09d238fc17dcf6f121d08a6042821483eb08ec0b1c19d012307d45444041812208a40b18b6316421c84022863f06e632c46548d6d144a14dc07d811720760104605867509de41a432d8e4e82c70bec04880450632058c5b24319812230cc42d804485f7024411d82299ffe0112048c091179907d65098bf4812330bc13b8b20808b0bec022836f1fce0244569411d981a3ee2048c04501221f3c0d18963034e07d4544811d172907d602282fb03ea146c61941f5808a02440d3896303461f3c5448a2512024214543409181222f32062c4f504510246062804505f60d443e781f5012236c460b819d144a240407e877d0f0209cc3ff877b164203641ce831922f6047c957815f099e41a403a880286332e548db8c210a9e0c62048c1f5018a01141b782fb0e0206746618bf5144a31341c3917501b233fc048862d0d1d0e1e3c380450f9e305c0b586fb1842153c2268807181507d602280c505f607d4619822986de092c28d8661045107d602282fb09ea30ca0f5c68f0d6a21ba062cbcd008a0bec06281eb03ea2e543e78386823b047451241f59a9e1f3c5448c330a3628945249085120107ae139804505f62c8462a86bb0d6a21bc19585c90fbd03160d78273008a0bec62a86bb0d6a2c841cb81f510de07ac06243b38c7a23ec7f3891f065e19843458f40853f14dc230868f0d721acc43741eb81a64492022c04515a504764b78900820f42148d74045853e0bec022928706d2068c08381a7023a14dc38b86a7076607ac4f08a47168e1ac45b241eb83d6289468787b50f763c443ae903f189a29ba0f5ca2703d63d0c68743b38a6e43bc31683690e2e19e41cc411d834e4a1c0d1811d18660e1e51289010efa3c4481f8a88823b069c08b81a324364a1c34487dd061a183c5128a8102860d74480811d0eba0a145908a1504360e0c651832c853f041c5ca404595a601145b1411d96aa2d7490f8d02808b2f341c38045020e0bec19083b3172a0dec21780d9144a1d3437d829f17ea18f4331811c8e9b28c4217c27316410ece18a8117142a32b45ca837b050a28944c28c16870f01140d742a586ae1edc873874c83d7289c6268bf8808b2b4c5b182fb020e0c840ce8045054a315419586b90d6618b40de85fd03d50a964ef8c550d4e30cc5e68a89182e2e54080903f237a0eca022c045166e09cc571404585f6041c190804518aa0cac35c86b30c5a06f42fe8a4f22023a64348404585f601140838db106423154195911b2306181c343906909de3a3476582311bf2060c06f8e3f1c3a040412c8b0e820f385c083422591f60f5c45a4107820e2f320c3c38d0549041e08382fb11b2079c11286fb030e03644998663101645d432f83331ade2b4c7f388b316c628946058bf5184226ec60b42a59e22215c63b91af0182047c889903113f108964cd88d8830f041c0d7411d870e1a3a083c8d923ba0bec46b819d1516266c0838cbb15a62d8c1a886fb06ea14fc1cb81e71512302c5fa8c1702da155c20c81010a423154195894b0d4e40ec88d861d0f161f7c08e87b70fb61ecc148830b054a047c118842f1355041e1ba853f020e061c112499b93360bea4a5c1930322030408f894a937302b421b48ff8c5a22ca47ec099086d23665e68b2104e62b4a17dc2fb185d218e1888b9485f70bec0d1886285f72b4c544886311b223fc17d81a7172a289481f878b0efe17343e78c1685f70bec61948d991fe218c17d8c3316c6069c1ab8b95144a40fc47e80fb0f161dfc46c49018b9a31345f748ff90c60bec53991d118652366118817885f70bec431831f0d110bee17d8a3911b22d8c5e68a890a76476c35388e3034e28945ca8a870f161edc68748d991b2385c19f48d990c623360d38a2490c728e45e642fb95a628e417d88ff11b223341ca89011372218c1888b8090c703ec1ae89b917d62e042aa82851f721e2c3bf87b710c605e24dcc529123a27945c2855f070a049487e8b409203282c53748ff968e24745a748d99472385c466c90117490bee51c88cd11b20bec47f89f3140a27a41ca89c5141a155421586cd06861c6433384f921de48b48ed48ff9472233417d88d9034e2dd42658bb104ea155457e842b0d9a4a1246cd22f166d233653081a713710bee51c88d9144a096c1cd870102de0dd4265832b18aa4a1428885bb20ee1acc466834905f6)) (q (ReplayFast.packedGroup 6 0x6f407285fb01b601ac20841d38712146426d408d818a09bc25a85c90d161f3c2ce808d026e09bc26a84b5034e125a046c4910ace1f3c27481430d16074c38083630a761cb43b191db0c660e5426a812719b20e24416878d0ef60d8c8b8830d055605941a68075011a0d2a345c7bf0d164a1c3b28d908d170084538461584aa39722e4c5c904de12d4062868b0ace06bc30a865909aa22f407a83af193d1a2e35a868b0cb11ad630a83890cb2411c26a8127177e253a30ac7bb0cb1172669885c90ec61ae22e4cd310a8203142b381af06de09bc25a80c502de14fc2838c5506561aec35a85c907363a6c04686150dd6246c15d88ba8b9312443e78c5506de050c1c485c90d73008422745c998f202d407a82bf0922159c27492390a8a049c4d58ded1cae0ebc1188ab88a0f2a343a28a64869733fc072426f869609bc2e4859d0eca141a1a5c5c904de0d2c39a86b90e6a1cfc61440eb884603aa39ac1a70ec604ca1a5c0c5096a17241378a8506961ae439f827515a11ae63e58c2486971f3c0d3834b159e147c2b3890f04ea1f6c603434b943e09d44e1426f8b921ae40d384b504de258c3b2834a8d032e7439a8b9a8697029c94386810fba1bcc45487e90a3e0d743c5877f02fa03d48d2834b0fb635e23eec0a7250e1bcc45487e90f161dfc2e684db983a1cd460f426f896a029c0d3836304de20143ee84db12a61ce460c4805892e1f763e78446892f152c22381f3092e147c64092950b9909be05381a7072a157c463825b21d61c6413786e3083618443f4878b0efe1f742bec57d14511f7628f87dd1ad63e6404c80b724f237923f4c54b0e5223123eec5cd0b26379404c89968d73172406280a70d724a1c3dfc76512791ae64a380a70a76238c6c845c98b92008435c85c917e51ae605385c98d7217243df8743208e30a23dfcbc70d731efc2e484b50fba411c2b38c4b0fd2183c82387c90a961ca43c58f110efe205435c47e986d642d405b8d1501fd1ae682389f7135e2aec0be80f50d7246945d084df0ad5146628c8d988fbb411c6838c990f92183c8238bbf247a1f6e3948f11102a152c2b5468186d6190434047bf8b9203143ddd0470f6f29943a18a928f6b147428f89be8d17159c34546e58cea175c34946b18e521e2c3bf817e8d1732640d745c9896a03142e48c230cfb1d145e345c98b92029c2b38ced0c7f1d8c37a45c98ace33b43a28a650b92256422745c98ec609d455c44e3816e409a25ac4e315c90ca6226812709b614642a5816d0ad6253c40a881706523c443ff87b3096a31f22ced28703a5138e06284e30b3a258c0d38133250e29042a589d30a3e2c9c57a8361024a0ad41c2928b0f1603d407e877f109e2c4c3d485bf813210dc8f685f88b3b259449c87cf034e274c099853b11c6476c3538b130cfa2c6a271c4e30b7e2bfa271c659208e10be3588afe84a31cfc5b440c5834603141288b3a870f2dac39c8b66857b2dac39a8b6885670844660921c818b10bc128819d02660314345819d0263341c09940c5833a04cc0d1856705660af431f819d0266031409880ad070d03160ce80c50346172491b89ad0f6e1f22159c19d0266068c2b382b3057b245467642b380d2067409981a30ac61c0c0b880c50f92092c844865d0cc21eec29a84e30dca34a437888d30d36167415e82b3021204443da9091041d1eee0d1923d033a068c4fb851f0f6f151c94a86b88b3b142c8fc44e38ac60e843818171193a167420e841b09c626443db800d001202c408889b90bf218e435b83c3122e42a433085ea8f6f219c3da427184e2459a3dac6ff0ecf38cc44546e58bbe0e840b888048d732ef45ea8c4513ed12d621f8810885f11bc1b781a3085e04da24bc36f0ec63f9c25a425184a21ae43a1849700422d2a35cc6b904a21b943a28b670e9b422429d88f9076618f434d89350d8d1b9612884f48d73094439e8b6a8c7f03548d9425184a2067409942518c7e1ae437289150e8a0942372c6b9018a1ac235cc73d16511ac63a18b268d1702dc1b590890496177c4cb4689839222b2340d2ad216a1a4c11085d70ce918fe0ce81330c7e0e94331c36f085d195e3a08a288c7f18fc69a464b874a33b231fc60f1a0e144a307c7430c31178e31c8692826304c471945c9863622622cec5630e0605c464e841d083611546378917114e319c4cf81110775142632b8c1289eb1d0c5b444978266465409b442fa3223f9c2a044038a3e146450c43df8e8628aa128c743164902f632080bc831b05b409284fd031a095412887be877b155c37d838904360d5c626877d1e22215c24b91af18ee0a0c08f83050d9a0964392439d90c2312a1c3d08906cf1b9436f83198dda10da152c34904d1098e14286fb207e0a943c541f583d6375a0f8c33119e507ae20188b68277019c7c9848e80fb002c3b34045810201f4012400f808a1d8c007409193fe3082007c0910346011400781c9012205c41b9914703d618fc6589035204e20c435a8faf027606f20f5c00f008a02441de9178827717f407185e30d2102460078091008a0dcc0e4831f076a4a4c852833b0d6a3c9c47280e3227a434a082d1470c7e07ac65840ff867603fa077c3530b2d02e62ef81bc812301140078091035e072405986eb01720cac62a81050d0218d41b3859d105201ec0f890d28123) (ReplayFast.packedGroup 6 0x151426884fd089e14ec60c85950d4e118438b864314ea3e7c38c88910a0606e2098ca5b123a28ca046c13105be385c04642eb8a8a135446f408d8262023406280410afa2594128851f1a16384a16fc08d018a010416f84b504a204cc3b18b6704ea2a9a128c25116cd0b7e09880c50082068c16f851f051a29546858af485bf0b7c4e981330ec628a413a89c685bf1ad42be828d8a3e0a32098c04102621d144fb808d0a8a135416f413182620314173c63f0d710a3626a82ea8303116489941319a62031602080c502624a1c099413182620314020818106ca087485a8132830304c4062804109aa0604379851f03ee0af463d80fb05d61df43c086811e221dec0d1893d18fa12a4060830d05ce3d9a0c0c13310c21d3c33286cd0d221a3c0fb85d90dda1b7c0c089e3149607dc59784f90569060626a8545030210ac46f89ea8263010409880c5011a0104099928703460e242df804109aa151414688df13a50a36062804102664a1c14684d51a161f6c50845bf8082031426a81a3137a151446f456b810a181c208875704290e264f184b514960e2441684f98f16213c3bf851f154e2da41ae926b0b9a49e407a85bf16ad060626a87b5137a0bac52a40c5808213e406290470265031627c80c50082060439e856b0a6e32a44aa81330c7a09cc14f8b288ad7060402080c50e7a28b428f85450922495494a89a8830313e406280410a8a13544fb827b030114fe27a8b3284f714dc654895509fa09ec29b863d0a3e32a44aa856b102e1dfc47e927889fb147c67d446b88d62f5a0c0c4f9008212440c0853b0c7a1184353923b177a27dc22684fc830313e40628041092248ec5de844d13ee06044aa8cb10d4e13f62398b3a8303010406289f7177a124491d827b135a151459d9295030113e62b380c5189513d607d810113dd04b6657812d02da0d3c187828509f90ee627a8b3a86af1bb434740c5818a010478e40c5808203142b381330e9a06ba062c0410a8a0f7c26a87b710c2237c06242eb8252193212ecb870e522bd2075c3b9211101060d3825d0ace150407591950082023412e832b18aa0dd429f84910ace0bac05a8c790a0e3e7426a812710b60e6c53a87190a0a10d20ccc19906ae4aac54f827516710d5e5cc827515550bae35c825d81d632ec32c40eb85d6159c5c48041034e03ac05a819d085e0234683860f0f6e0e24416878b0ff2049c2488b3b1572086c1ab825d1f7e141427c839b06ce1c6227ccb3b0f6e05b40a18b7912e60c841428cc884bb2cec3548bbf24262ef20ccc4b525562b9a075c1a70d31010624881a7033a20dc27c83750f1203ac3a281990ec631e402085071e7203d467c8b6683331e240d386b881d720dc27c8789065631542dd8375073e1c0c0ce81a702de12442b380eb0ec631e431980410a0e13547ce812710b61ff4446891b0d8e24ac38c869f0332097242dc14312e60c8473240eb8f1206740d380eb089d1e261ba878889f3069c698883721fe13e42828c9b0cb120de0d38567189604dc0d385671976150229ec53d1459152689d866711d10d062a3854918250156381839f06963e5402a89fd0c3a19141a080271e310e761ce8cec87bf0f7c4fb446b892211aa40ac55513010036004800c8e7f1cfc7d548118a4a45823a6d0470e990bee91c82fa83d7133c0f548078b06280a402d24120d115062a091788daf0dfc36b434b815e0d2a3f2c54b0fc90f5e2c483d682e705cc45147e9896a2b8a046c297011909be14b826e8043108c01044fd870613f23eec4f91a790eee0b98960801b00341dd47cb91021c6a357c5b10d5d06ee38281ba8f8f381400047bf8f7e08dc6f947bf91ce3a823ddc385165d0b5e41382d68ee72ef41e28ba08e6b15142a58a5e8dd718a468044d189a2306236bc38d07122c02368cb270e523042361c39b061517962f28f5c8d7708cc762461b8692186a29ec6d713d510fe332868e8317062c21f84a08a3b152c53c44cb8572349a158cabb02f90a3628e851f145507de14681f706d60a5c046821d0ace0aac3b190b519d90aae32c86b8851b07dc14b808d072240f415585130ee604ca111c703073e3e541b580b704464684361422386d6087405b82230696091c691828d00490aae1b5821d072240f405b91a1056107de0208659055614f40209047052e02342b381a7189643fc2828c9a808307dc28981f7052e02341b7813709960a241cf80412106253409944cb83ee04dc0538297011a04cc4a684cb175107de14b808d0ace07dc26d8cec83ef0a5c046836f0e5a14ec319810f04460aac0d380b50a82366c33480d703ed0aae2b382ab052e023426d81ae8d6b2e6439f8b9a8447088c069841d0156025a146c0d705191a2e785866a8cc7188486f45ff9b9a226c41b86d10f8d17ee7bc8f5c8b9301fc62f459d980203f4507446f81c610d2155c2ab0cb20a5c04682ab10c2411c23742ab852e023426d82aa8a3317fc30281bc89b70d8c55442ab8ace0aac6764497a06607921a5c21d06d64572155c19d0cc604ca0e9c9091b6902362e4896304de12d406285c90d160e24416878b0efe049c26a84910286023428987650dde1a040e981a70de6147c71984910ace0aac2768e810fb61b5c60942ab8a3e111c68388a906ba49e40be809901ea3efc21b85f9083a106c31c86b7008a))) (q (q (ReplayFast.packedGroup 6 0x47d401882b506620c0c80d823d19fa08a46ae802301a625fc412422983ce08a211ec2eb23ea00c411e85d71aba182211ec2eb006247d415a8cfd03ce0d2411e88ce86930bac12281cd006247d415a837106ca33f406c81af0362199c4ae43438ada1452117c22f04890d0672183299c920fcc722432785b627da191c737145900c60f3839705d6468410e91f5060221bc4688031047a1a1c10980e119f900c667e80d3006103365f3873717d100c6175824503960e5c8d0821d23ea0c0443788d106ca22ac128886b052225b432f86771e4e33f44c581e70456093434982090c0e082c8fb80cd0cde406c8408897002206bc018856f0ada234a018c48b04fa1eb43d88f4f207200c4672889309ae3bec00f86a90b460ebc75e4031924a00c46d28e3907ca38d2180c63b24050bae06f8cfc85cf195c51542db945a0af639b8a2a845f08bc2da8212856b08749008f2c8557002c004834b01b509b6437834904d90a8e3c8855723090a362da822e84f7299c3998a6284df2f243998bc484a31c1438381bc846f049c504422d873e421a10cc32f1f7507de4a08233046e37ba0fac021001e312a082c10514fd07ae0fa81eb24c622da0f9c021164106fe0108a88836306c40df87410e6e30da0dfcbcf0e662f5a0d8cc3518721cec5ea419980422f320c9c02116c505c639b8c1e82931d0439b8a90826f188c3108ab082670e647d041058e7629ea062c10101f6287205ac9cf04e6270a053d08510bd011635390e4808301840a04021808200840fb80b5008a09441c381a70266231c2af8b5e808b02d40108045088e04dc1b481a70a7647640f9871702e20d6489780fb0d4e0a1418891b8808b0084062804511c614ec0534045804203140d1836923b2069c0228105098e0522062c021072a069c05a80c5032615f42af86b5225e1c643be86cd0f7a23c470940b5804207dc05a81b1016a00840fb81bf033102d601080b504324a1c09b4219816a00840d386f3225e1df4788822d00420e440d1851d127a0ad434091d9063a079c198833306020864133422d816a00840d386f3225e1df47888d8f034624f43948d7883ab1bec37c8c38816b008405a81bfa1d6029c6cb81b98c06178a05ac021034e0104510912f0efa3c4405a854703722e440d1831d008a203c44a41b99f72068c54241b1857a4a1c053819980822d7a0c9c44704b603120b8cb9d0e722e620a4c041172104160208a20818b01040ea40b580823022022c041150900862b380210a82312c022873d0556411c3b18cbb1fce23e45b58955145a0ccc3538341062a44bc07d877d0f023c443dc8d0f054609cc5ce83271652202c06080d903262a52022c5670042312c2a0828d208e32ec47c8b3b13ee1a9c89787810f72343c05a804516f102d601085670a82312c0208bc7051a310465d89f704f61c7426f8ba0808b00842b3854118960a3465d89f7208e2cec0208bc7188223e4353853b0c7a2ef408b923d2076136464a84731742112c6ac8433086e107405880ad008a25fc1f084cd082218040d840218082159c0108ced016a1d146118105018a05245b340c5816a00843a2856719da04143b18ad506a20104611825b17320dec2af8297050a0c3c0628a2902d6147c19082e7225e46fc1cf875d046608b438c832d033234da062c021016a1d140208c2304b62e6418782850ace33b4082876315aa0d440ce837518aa141c63c86a70a9648247dc40b58ace00846768041018a02d40828b3b02931f6413740b580820084062825b016a0524283854b16f227dc3f68fb8829302d42b3802119da041429d82970082031412d855f02e242241d0832112e606640a48117247a13d471f89d50976230a0ccc6430c66245a05ac1050ace00846768763052e0104062825b0abe06741ba832b016a141c63c86430c66152c07a8523122e23a4264839f099e0662082c0210d71031633e8bc4804301040108743020a031432c90470ec62d7c5538d1b04e612d2062c3b9018a30a2082c0210082041447d865907663f9c47c874d0ec632ec31e8403065e1a9c21b809905b630545428acf144249e465a83230ef9041601080410e8630a468d842f0a26341c30c4021808200840dc81050a362cea082cb3504de218408290470f9e1e2439a8ab5174648ec27e89f0804301040df88fb178e00847f388f90c7a0cbc16dc87f11d106fe14b8041178e346c12d842f16f20a141c1828d05b626bc1ad83df02d625cc8df912f037e1d744568ab904360cb437c8bd485b70a340208bc704b62de468d842f0abe1c0c0b7819d0f6e152c16d842b177a1b3464e8b030f92105c16fc65110290a36020802083730ee45e380c59a3609ba010c0a7004102366309166804300845d140418ace0104062808d037215040f984470722147c1b483b503460c340fb8d910be60e1a0dcc08d018a01040dc828d03460b7c0fb89e314962d4428f84d502660ca40938b57129e1ff43dd42df83ee0942146c28d0e8a06e40fb8b3a851b06e406281f716cd062e1b086f9024e05ac22680fd22ce4a2c3be8f110ffe27740c58c7c83730bac04681b90346031402085450afa26f4508836902660ca439686331432127c3fe866913d6249c1a141b9811a0314020854509aa06e43a287f68373159c67686b90ec628a456a828d17321ff42b38ced073e) (ReplayFast.packedGroup 6 0xc0413b8be70df2156c7b987d30d1e0cec3188f27122e2d0c0968be089f306a404144d9810606b45d084f904ef020c29884d9157e32a427b8be5073e09dc58244d994d60ecc5ed808309b22f9467081a9160a28044968bdc89b3020c373849587662f6c48e8bdc8767020c24a81ad174213643b18903157e13ac1d9827917c9136626c8abf17ce1cd60418273160a33843a08be489b3020c0d68ba109f2341c5f24495810612540d68ba0892b020c2978559074a03340d288ed0ae22fa45358bdf0352133c12d8a0116fa12541a98912819b033439a8b04819b020c39084d9019a43241398abe8f130694041473581061cd40d28a6a8e6b020c39084d9019a432455f83a50f121df439a8bdb189a1b9a39ac735197618f45a18a01053e47045ef47899e22155c0c38fb916f9061e2ab81868edf134c07e917722cd1d9e094831314111cd6823873489f713ec678473f8ab2227a39ec7df1d2914760d2800e870f432400743698a3a0e1c1b446e7835228022a5ce95001d109620c8814883f06942b0822f0dce03420cac1950ecd0d26394834883af18ec0eb86bf214d0c9629487f90efe459c07e84d3089a0c9421287b2869b01ac749422382e230720f4c2e713ed0156598834b0e060e7c7ca89fd043a099c02a822306d6107c0f489210a95025604a834c854b0e7c44882a4814f029c394464b903217ba158c2b11339170632585c116fd19be07d810114310fb63a6873f045d0e4618e81e70e7a241c1c883b50f9a0cc419981a3187e202c87183ed01c2177c10a820f0b7207641e0866f097621bc20789a28e9b003c26f474b8a62003a39ec31d0e791d160d383648e8707a406b87388e7b0e5c1da833103ce0c0a39cc397108519a638086688b9f173c800453f8b66071227ac53f09ea275a2cacb6701f6165239ac0cd1741085e109821705e21dba398c5fd1b050ca675d8ebf07ea370a158c2b10652390c0a68e6886530fcc194814d1cd906ee38b8f510376256a396c4ef100a3b321c3c0fd070d1c7632189d88d1b0c6c3464707833206a44fb46f3985223b460e46d3824e2f1a35cc73b152d1ad63a08bfc8d3f398c6e181531d811a663b181b08d17245c8564681911a0c0a33ec39b036119a638181b08ccf1cec516465f8192273226cc4d917c9196639d8a2e8caf0e6c398464d824e27c2325c5c1024a29b2324c9f70a3e2f1a31fc149151d183e5868653165117ee5468741152517d615787c50fa504ce09981bc8be70d1c438441f843e02a404b841f0c91178e2d189f48b7f319493842218ab60cec10e8221130e421a2d1c521001e192a290c1a914510f2637d92710f1a1d643bd878b0ff2049c2a8844d09a631fc790852108e212840b086d3078a0f247ef459596ce040450b430f861e0a144c2457d8a6226922b3c0f518e115860078677034633b227cc74117cd136639d8be8868b134c1a244858a520e34944442b8aaa10aa1dbc557071a449c0c84345862a040464f42f995aa2b6c3998ad885d71a9c6b242b19cea3b0c0a68e4883a70ac40e9815d02b6368a158cdaf1cca056471642a79ee21a2a114c1270252294a001c34500060b020efc22907ca03243f441d1835a074418884a883a30c348b88363035a064a0b7c4f9061a066418a819305d6003c26f86f902de0dac0e488b11f4e22b41b28c4b01ea135428784d902d6096c0e584190efa10bc4ee8f1124e211cc49f81be82df003c625830d09f2066418a819305d60dc40b781bf2112092c4c4860303a2085c80e80e10dfd05be0cc84f9061a0c540c982eb04760664144816f02160db40fa819b039f09cc0f9419b851219940f38c3f087223dc17c826b0762462a068c0d1211103560e881de81a3092c1d0856101a2066c25f84bb023e068c27c819d001e199432e8069122e0354190860303a20edc1098075010a1a4c2dd81cf090a122c28b80f502be1de43bf82b106c9073e03a811f001e20140b287790efe036626f8365188a11ca06ac65d122e199430188f50d25034607080d521121b74068824b0cba17d206ad0890742158406c80d51012038410a80d181b201a40ca81a301c2034406a83210ace084c15382b7039e43c401245678c06245c32e824a8a970dac1a68929199e02bc2a344d99e2e13622a3c331213515163be8f110a7515062aa819089b3005c26c453b83e61ca40e542eb801e33b211ec23d0e520baa291c4190a420f144c1451f8aa2049c4364021804228fa28ec021142902460108090801f00840074513804225aa283c0211b09140e0108b9689fb00848f144f9804236c226fc021186113660108bf689ab00845fa44d180421d2a264c02115e1131e0108b2c896b00845ba44a980422e5224fc021177111ce0108c16889f0084602444780422f0a217c0211841100e0108a5087cb008452343df804229821dcc02115490e260108b46870f00845aa437b80422d721bac021166d0dc60108ad286d300844f04365804228921a4c02117090bae0108bb0856b008458c423d80422bf2117c021185d08a60108b4e83970084605408380422f8a018c9c124e2288a011ccfd01b208f4042802303ce47d41758031047a020c15a837106ca08747938cfd072e08bc10489fd035e10442fd8c9511da045a041c1cb010608ba011c23d03ce008c0e58083041d008e1cb81e705d6)) (q (ReplayFast.packedGroup 6 0x4ac38b8f510ada004407191a10e021d8c1308241103611fc7e588e50be6432411080e1035a06a404184eb096212b42f580630f5a00fc1a0828b8fd203f44128bbc84c304ac00883730e96003c38b8f510c6a1d8c2b681ad03521c041038261051623b41dd8f7f055601947bd81c922350aae04181c90ff90a2e1458011001e0984041812b06e61d2c2b681ad0352432442c84eb0f661f3c1a0880901f61f6a145c26101060dcc3a5800f025600441038f510c8a18d42b681a5079a1c6c48b868b0f66050c1584261810a00420afc7ff13f504ae0078903002206940d68075035243243a587630ae21564042808302561f3c0af41bb8bc62fec5b387bb0a5236f48f7415f82be178c5fd8bcf186e2a346118b670a520e04944415f8fd2057c39d8c2b17fe2a545b585291875057e5d38bc714ca2f5c2428b3a825704ac3f4815f177a2e9c40c910e82bf0d4c39d8c2b183e2a54093876e82572fec60c869d179e30dc54683c9184504160af810509a604ac373410582ce1ddc3bc8f110ff220440828a5d0b1a2f02082cc9f0209057e0af87790efe2f1c8b4882482bf057c40a8a8481a7178c5fd8c190d3a14a406987b682e703f45de412b904a3062057cd950c1e1954284406f83a6269c0a781531b4901ae3598cdc802301ac00788ed00de02bc0358463002207ac11580f30d3e0824000812b02ba372c0b983ef250617120b9cc73000105760a98d511cd104ae0f58dd71dae39cc027812b07de0fd49418ee681e71ec40ae8d5e815f02bc035800f034a06a41b983c10286408435e82890392276a037c06b0e96004400784fb090d01ae3a5801103d60f9c00781a9219201ac2ed8609015e446403780dba362035e6a08415029e05646d940d38f021fec8868c22815f0044054c74b0e56003a035c3730e961c5c00881eb0e960f9c00790c9081e18242eb8093010606a488d90d305760c7c67287f70d39004600780110e960dcc7a880e50e2e1874013856d0e02251423f85150c8a3f2c3638635037a1dd403580938bd21774253406b9a7e06ec2ed84eb13323712008c01101b6024c03580d71242034c10e87630e960dcc057834b1a463cb431a89370e2d0046008809300d6035c49080d3001e06b410e839d004a05cc079832112e602a40a184e50972087e194808281531d2c1b980df1a461c5c05491f30d8d03ce03580d701a6009406d809312420dcc10e87630e961c04494826101e60eec21084eb0a2a117c0ddc5191a7d03ce035821d06e618d43e8401181b6024c03580d71242034c10e839d0ec6003c0d4874b06e61c0408b82ab1262009400880ed0a2a1084309897701e6090a06dc56d001d02a61b98339051606ea049c06b01ae034c007876321921d2c27084e710fa129c1f386090b1210842b689210e960dcc38080a880d7003c03584e109ce257c3a5800f00d60dcc10f8921034a1c0406d80930ada02a210fc74b094e0f9c007806b09ce432430485890ec60dcc38080130842037c2b691a1015311fc38b406b8e960dcc38b851d068602a406d806b001e432427b8671108601f4353874b0152003c3b181a921920dcc38080df0ada04548d08f510c3a18d421085151f96112c1f484e5010633943fb84cf17f6087c07e8c18843f28642918a0e81531d2c1b981750152087c12088830e2e0ab40dd4343801e1d2c1b9833b067a0d0c05480931a4615b438b8fcb1e4e1b1a1a1c51d108601f400780db00d606b43b1833d094e20dc1a183a2906f1d2c1f3800f06e61c042ad8f510c6a09fc210871b0a2a245c8744343906e0cf41a1800f03520454346469d983203f42f14343801e1d2c25383e70ec61c04363903b0d3a10841a148438036005406d40f38a16108407982bf207520de3a583730e2d20b60d6800e882b391c71781531b4d07ae0f584150105209639d8c1e90331b9c5e3481794ca1cec54a4815824e203e4778bc690171a1476148098fd2178a3dccbfb0bc62d9c29487b904bd1ffe07e8bc08ffb0d0427a83af13391fde33f8ddd1dba0fd477647ed94d22f2c59f8bab0dae2bca3f4c6670e0d1f6e59d87d98e762daa3e6ca63024e2f123e4c14d02aa05446d447bb96ce1ee618a8bce8f6f2fec2f18017179d1ed622c848c8f6715c438b848309d505ee29488af02f51ec66eb81551b651eb6285845d1aa6009224ac32b0929137e2b081ae87db19dc0078ced001e137c1f683951a7215840d38193037e0d940e5885f0aaa223c3be84a91e220e4439481f287a70f4c041478981f60e140928735981a4a2a1f6c67707d91bde07d80fd15451b9e2698bbc8cdf19bc8ab45ff8c721bb4128921689f331ec07d8dbc89df201427786c5022e144c1b48e5089e7165c60f4413882617fc041439d834a003c0d1839c894f104437b8082878b0f1404144a5894e13cc25244d9850a0dfc18a834f03190d9e1b38c3c892b3d4c08b43b381f62d9a16fc6310cba1a3a13bc55b131906ae3208692819b06a4007408383562fa404180cd1741020e0d6808283571e240d58ba104ee13645f341ab85be2afc1d98bdb14d6020c0d58a01189a12543be8be51e223384582872917b9136616f8735157d0b7e04183b317b629ac26c8be519c22c145ee841905be0ecc5ed84f91402020c0d68ba114d613645f28ce1160a2f74394878b0efe232404c899316fa) (q (ReplayFast.packedGroup 6 0xc8437882970afa1a5c357472b8c0618141e285b70afe08bc812859b18310b566eb8eb10466312416a82551df24204713471785ce27d237bca5f024a2dca375c691069a129a373c085236918a65ea8ab90c522e9a361c04d00f1197e4f6865f13651a063a08ba70d022ae235cce45053a3bba350cebb1b861004761469f87ea3bb234ec1270aa20d7413885cd0d9a1df48438f111a5d18fe84291668293052435c863e84f709ec534468b87ea39b2340c9f7123a2ed2338c879154d198e7778ddf07ea3b7a32dc4011bb5025604a85148cab162c2bf851104811916000808b0076372a31ac4f5022e1aa472046239b3a37fc1fa8dfc8a9b3f1c6fb446586262aba09bcbd5026e2adc31186eb17f50dce1a98351138d0ad637b89c685173bdc775927f1ced07360e6852f0a5a1d2c0d6825b056a0a2c180c77304950a2e0e6856f05163b5a15ac28b063607342b783af1d810a2e0e6874b092205fc379828b039a05fc12d852d02e10a2e0e6852d035a130a125c373174d074e7d3832f040a3e5a0e6c25b12c61d2c62540d987ae3e7c36f835680db180c653402180420e740d740218e9a01b41b280d9039a0084295825b0326217c3be8f11037e4a242278729056907361ef837503a6217a036c199047a07cc1398371049601b4180860301be073206cc28b01b208ee0cc81cf839e0dc206cc74d04761be4007836502d6096c0df81cb085e072449f854d115a0364239846509a9186607a868c8c1f0f4c22f84a489af3b0c75d83f31d7d13262948c4d213e135a1a4c349099117ce3628369022e39422f5c1ad045d17a6197900c839b15fc2c081cd1a3219d2036c65d00d9173e7ae84128b8b389c71483f71c45167671483fd1c41163e6fe8e0307fa38022becee11de20fd46f0454792a20f3229bc95d0cba0efa298cab921922f3a291c7c5094d14860088d4a8307060c8d842b18562096412a8e5e8563383c12b8e1484df1484137873b0561148661688bf17950c161cd86c304020c12284c557111113de27287a489bf3bac1f88eda89bb0d841af89c689af0284314842c81731a6c05c44c382fe2ef225fca29179e2d9c61180fb193d121e6498bec87df0fcc76f407987de01e2242c3ef1fb911861f78fd687b70fbc1ed408387de3fe203bc07701050ffe1ff80828803100404143fd87fa020a1e3c3c70105117e26b808287f70fec04143f987f2020a1fbc3f701050fd61fa808287e70fcc04143f187e2020a215c39b0d0103460d280d0882b0dfc94543a38baa0e8a1f6c5270cc50fa6042917e80d714dc03543e780ae173a146c68705190f762c88806821f1d2c0874337897e1a82001c33700050f362be800e879306942b043bd8e9649a21c1c16b077906361c1818c8767094446943a380be0f740f2437397fe1cdc5fe434186820d2e5948737164d0d0e609873718210d0626183298e6e1862170c80f18450ac645f8c2482c700540b142ad87824082155c13d0e850a2e26f822e822b01f4421811484c703cc34f4221a09211546a6417f89ba020a04dcbcf01362c8c0bf827315a905fe5e78263186a0aac04d8b23055a28a437c828b16ce05fc3bf878b0e52303a0bfcc350a5608bc771809904423c9a04dc263186a0ab4514852b179e1be4155828b16ce08bc2ad8703062604941c2824d073e08b460786cd0aaa3ee4444928b0f161e3460c80f501f203dc3bf884f0f821d6477182e119960264141809b23423c6204dcbcf0a563b8c117852d06aa2b540bf809b0e22046c3538f130ae2308c26784a4855b06a4117428b89b20a2c59142ab8362098e5e78263055630dc156801115a90ab681f878b0efe08bc1a887cf1832459c29042ab84c60dbc11789190555098e5b38263186e0a2c155c0110de90a2e117822d0d9a10ac607426396ce2f3c189822f070a05b400881a915aa28a407d826284c32d9c3eb8ab684833d442c78460847b0fb411741d3a10a08f2038cd3f064101be0e9806e803b17a4038801c83a71f240e9412b894e420434841058bae14c4634856d09ce18243438461123e11ec89940d380fe01ec01240818036044a031c4e70906020c42c83408023004403a800f035243243a583730e0206b4071812b099e15b47a887630e2e18d4082808100c61f3c2f183b30375018e007812b0ec61c041b9874b0022038c2b687171ea218d408281ad0352018c1208207010a020c27583bb212601ec0e487fd22363dea031c70106e61d2c00790c90022038c095856d0ec61c5c7a88635020a0204353861d234206b40d4881b04423f2c472806309ca034a031c5f308960874338881b17f6133c04184eb077612c425685eb00c620a401f83410b3a148c5888c1b0cb636b2082d1a10816082c03f807b048220a440d83bb08fe13aa040c12b00220dcc3a5800f0e2e1d8c7a886350ada038c8d081a50e02020427084e708fe120c42c80831036108412080130036081c0a082b08103020400883730e96003c38b8f510c8a038c864810512320884837824103921b1a082c08106e61d2c00787171ea2004407190c91ee219c488d821d1e4d02061b9874b001e04ac38b86a70ec63d44322856d0022038c8d081a5035a01d40d490c90e0209841208547103608842f9847f1f961b1c155808109ca03b4160830d0fd2041400781a905150aae1b9874b001e) (ReplayFast.packedGroup 6 0x1aaa05ec38d0a3d02ce085843f017a051c94c80b30475042e05e80b30c3a009c0a381190512339c08680210666042c0cd823a8233051c08c83f90a0e050c27482fb1cca07440b74147828e0c3405e80b30e9a04641fc8ce7034e0bec283836509ba4abc2394147861a091c08c83f90e9a06fc3f280bd05f6141c0d7836d0332286c0a380f518f21352123c31b0179043674d836d004102f63a680bd034e04641fc87090a261b1427482fb021a0f7c24f844706ea049c0808e7f101a3942086c473037e10bc1a28192817b1d3438481190a2613a412340b387f2043408c85070e9a0bec05981a703a20d94638876506d102ce08c83f9021a141c27482fb028605bc73283210392395c14b874d045619dc12c8365016637b405e84d5006607043cc87af028e0a0212cc3f9067d04363a68709023213a4086802119ce144c123c2fb0be504360868177034e1c1a0a3c6f9037e072c2178c7f08e504361d2802101660434683811909d2135417d82df07ae341400f8d5d0d0e246a086c2df023213a41eb83a5004202cc08683f91a0e201481284d5003e18ec44388751236051c148827f110a104c41f830482331d341fc811907fe0d9468d8259039e0d540598d15048e18743188641122e1354293841f0e221a9c58183dd0bcd107e4268f110a7606fa123c0b31a2a0db4123425984b206621ffc55f07f211cc0df90ff0a8a311212cc76502331c2408c81a70abe0e5438c84ef0c0e021425384b703d5091e07f82468233157c87f83f90e12144c362816f04b60c8439681191c3e07cc12a82591d4e3b3c74c80dd2281046603e8843023245f47208e67029603846e343f9a112068c0ce841f06ca00843a6836102de0fe424f84b51a42111a1fcc42f09521d9c23943e78bae42721e3c43d09be3bda1d4c05120ce26821adc02d00f10c7676d8efd07e63baa167cda51c760fd471c41bb83763b7a130c2991bb909367548edd07ce388206bc2cf1b7d00ee2bf860501ae16e4130820f0bde00042da85b70c0608f40d6803b0f2a1e6433987af063a3b1475a8eeb075e017c635815d049a1d44782431d8d0608cc13e8281049a0ebc3a88ea304ae3b1a130c5b90002035c2da85b70c0618142cf82052096191418e866305f21e643858683046620cc3d78281189218ac1d7824d0c1a1d44763403b80763aec76d8edf0d0608cc1d7829b04c100ee01d80bb0d76408c1198f06863b000432286632046087a16acdb907ea3a22145cf4915d1090e5cd8b790e822e620e3cbbd030b30743a08c1882bb19fc77940d7840608342dc85b50c061814000864501ae0be40e187950ce6090a06bc15d030a083439780d71b96390c0a58e6881af05741e88185099e16d4302857f038e035c145824f8296392a06bc20302ba1cbc0e381850b72083432280010b6e18142cf81c304661e747c480d7079e118c27584b705aa11b412742d59c6e38bc2bd8e4c838f05740c285b9041a00042da85b71bb6377c6d38233053a11b406b81c682bb16e410686450002080c2da85b70c0a167c0ae81bb05aa376c6eb81c308d21e747c4831c85ab057415083ff1dee1a0c16a415d85423b5c76d8dcb1d52070c11987950ce6268476e90811c420a1c2e9817f1dc20c240ae42a185423b5c6e583f91da10a8615083ff07ea3b9a150cdd107e2375a0c2c18505410c7606b83ce854316e4000820d0c8a18142da82f903861e5433982a085f30d6c76d42a18406083430186050487090c30286030b6a16e410686450002080c15082cf9d520fd475642a193420a643a8824d18d63bac3418c4885331a7c76e42439b9637446df813d18d609343a841858c0a1fcc39785b50c0618142bf8185086e4a0c7bd82af047a0a840c141858c0616d414c824303090a66381870110e616b417c42438b7200042da8335068e009c6a182430466035c56041858c0a16042bf8184849f052c73d41bb9bbe0ffc77d4185a5063dec95a84b0827b04f46e88dbf1f82377209ec3f50d3e268475640d78c0a035c2dc8299063e0c6c2db85b5077a06ec1068603027a20c43418ddb06b606c41ff90871dee12dc694413d853206a430283c701ae0a5c2cf85b9000207143cd883b08460c7c2db85b5077a06ec1e283a91e0e1a042ba40d7853216e4000824f037618141e28423041a16d42db859b01ae0d6c33184270c42189418e8577027a06141678ac8830b00440c289768aef2d640088aa2827b1ae414e83f51b4d035e2db824f0b3606ec30283c5040608342da86030afe17ac21386210c4a035c84080df1c0d035e07281ad0352045c1908c95027a035c1358d631d2a2c5209ec13d0aee2b1a06bc5810afe035c25b8739187a19b22f5c3d1041a376c1ff828b0296392c0d481168b0716d42db854a849f16d4302824f041a4a0c1adceeb07ea376a127c6052506093c19081bb084e18941668605040608342dc835a875318943108ad886b7000405d87950ce60c7406f835b07ea126c6df435b9c460774756431d9b3a0fd46ff42998c0608f2127c1bb0c0a0f2418e8143035a13b404885071ce506ee301822f0c0a16dc10683c50e5616d474a8c190b3617ac0d283c70846080c2dc80010cc64a7426781a90e2e05ac294858306362d9c3dc835b01f60a6463d87cd03761d741fa8ead1dd6356c62483a9049e0cb22c1c57f0b06))))) (q (q (q (ReplayFast.packedGroup 6 0x3639e800c86d31a7400643679eaa00321b2c36700190d8e298800c86bf14dc006434989ee003200ec01d00190416082800c86871224006433fa19e0032192c95d0019018e031800c84ef09dc006431f89f60032188c73f00190c16379800c85f717d4006422d845a0032165c7d300190b162ae800c854b3424006427b90920032134cc53001908f6843800c847343e4006422f99c20032110c5c7001908664ba800c83eb240c00641f3a53a00320efd2910019075e74e800c83a330f400641cf98c600320e5cf57001906fe2ac800c835f138400641ad89ce00320d4c4e50019069e296800c834b156c00641a38ae200320cec56f00190666299800c832b14bc00641938a4214420c6c00d077e18444ae416fa34e1c6a0b0c56d001905262eb8068828b23b4006413ba3563fa41ad4135835a0032096c1a5001904762a684c482230d0c5da40eb8352003206cce691cda0fcc73a40b3829209ea053c269069a099a048cf7d094d01f6486800c80d300ec30440458b624192006c00d047900861cf8548801f30fc479918c801b0034007813b01d602cc022806901b201f42838143004218748ef812c8043003406c800f027603ac059804500d201f40a1850703a21d340d3850f06ca199408e866101221a1c01084cf04be064a010c02101c2173a048c00d01b2003c09d80eb01660114034807d0286141c73b407d8cba35f431d855f0cba1c0c34986030c0e1cc4474891706720cf410c878504421d2423f406980d20664022813b01d6199408e81f3001e1d340068395034e0d94287807d037e342c42f80a70efa157c78887bd0e321d1c088407d86ca00341c484c707ca077c1dc86ad048d011609d80eb001e01a400681990372365c2838143026a03ac059813b0cba19840dc81bd08ae01a4007874d0cca04740cc8d97001a050c28381a706ca074468385350d26187403e802109da2db40a28099008900860f9809101ca08fc0104091810a3a6442c80910c2a171203ec693001a003c08e813b01d6199484a807d243a233a08ec0eb0eca0362075c00f03ea03ac08e81a706ca12a400681bf0e9a04942818c0d1f721e2c3bf928b0f5203d404c831f1aa90476007874d03ea03ac0d383650a560d8c18f83b50672136c0f98371095200340df81250a06072c60686b1251642f4007874d03ea069c1b2852b06be12a400681bf0e222134788811c81d7003c00681bf09521d340c980eb0f120d9209dc00f0e9a003434786910c3a04ec0fa81bf0952140c0b081930f121d120b0c125034e0d940b080f50e690586295836106c60c7c1da83390db60b1410586a721ca1c4404c884d01ca3c440608246827701a409d8198828b466424684cf0acd04ee00690eb001e050c2838691026b181c096c09109da39ca088c00d0692100a075c1a703e90346372868e801f03ac0078111072207cc0c981a706ca1d3442f877d03963c44068411183ea03ae06c825b0e9a069c1b2852b19ce0e440f980eb001a06fa075c0a71a16064a053c37b014e113a06cc0690331003e007896318950346006816080d31d3403481f3001a06fc1aa86f9074a07d405981cf0cf2034412d84a9039614ec0c681250aaa1e2c0c9877f026a0d9420a87a901ea02640eb80ff1e4d034600681bf085e049c03481f301a2072c06480d90d26181c22f84ed204a0f4c712813b1cdd036600681bf24e21e2c4278069074a073c0f983550df207d4059861d0c8221d426a90a30a4e064c388812d0d4e3e8425440d1801a06fc21792710f1a1d643e08127074a07cc0e781f50d9a034439381cb0c1e181c04291df0c3a221c43a802709521a8c665823903b601c2068c6cd085e0e940fa800d0d1e1a4444386070952050c22f84ed1996095c73e4069801a0e940d783a503ea1d3c33286910bb21a3c2da86cd227610bc00681bf016603440348c9901b2064c66384a881a3259c0ff886880d3003c62382a503ce1bc2010c21301ba104a006c1a303ea0bec2b0822f00420e740d183f90ac601a41d0830502de034400680eb2152422437886b707d20b2c04881951d4a387412a81f281d71584117818907d2172410a8091032a038c7528ec91c3a37e42e58cf4801b00842b0822f01a20bec0d1816f060a1d341fc819d06ca14ac1b0800d032a1bfc08f80eb00ea169c042809102ca1de442781110c3a334c38841118ac208bc075820d0d2503ae17d8561045e0fe400681950dfe047c01081a301a205bc182819d06ca1d340758607022202442b340eb81d6104a088c3a10ac642a48448f850915003601082fb0ac208bc068800f060a0fe41d0839d00d2158c0888145001a132c48286ff0b3242a484480df01221bc47c286c9188e1efc1b843058ac208bc01080d109da181c04280eb08210bee0d1802109fa0e742b0822f064207d403483e901a213b40488ec08473181c8ef823920150a461078215008e43ea142c7bf003e2b0213fc03b1e75096612c803b073e3cec1f3871a84b300ec23c4247870a33320c6c2850622063211dc313170d066e22f8c9e82c31ca40df41478aaa04948938fb882333eb42524021834604640ce80208233003c1c7410d8dda07bc159410b89a6149407e844d0a9e05ac093838d0b1a4a24425897b0f161e34367877f0ff21dec3ac859308e2058425083250b5e00d41fa84610966) (ReplayFast.packedGroup 6 0x1b7c19b82ff2266146410a40e9826a477c06d82f3047a06c206dc011039e06b41fc91df01b5039e4de80fd14f9036e0758e4b019713d42ca8279056900e617c80391db6196c77e40c384ce0342057c97d0392328407f8674807300e40ce8006807300e42278f8300264a0c0df8d731aea068c25884210c2e1a3a01cc44f1f06002494181bf0bb61e7c816904b1db6075c21b8f0b028a0abc0c180a5007231a47a881cf06ce1c7c0f88321041d02961278e7680733c240a28183009636846e08db71b56174c16e8039014a422412d822d04aa2bac06580c3147902967848dc105ba174c6d0804b026a04b4068811104aa0aac06580c314a900567be9025002a490a04fc3fb1b4d024e5eb858d14c9021e11d8bb480cb050c719832080af0a3c215403f978e2c6c1398ace804b04b409a8a64804304d400fcc2b178e1cdc61440078042001c577801e8043007c010843d000e0a840708e2307e23882010c02103d6001c070859c804307ac5778007807e001c76b801f0042082c0008057004a3b9a02bc03f087a007a01fc021000e3b5c00f82d70bde076c06083b50ce6209c77a85cb0b4a17842d08ef8804b0b4440f4007800e007e00f81eb089e0a82003c007007e015c012836c80af390c0ad820d1d75009601f802104aa0fc402b80e300ca170c2ed81e1004a37fa032c01f00d200fe00382d70126056c0a7838f040e000403283fd007e0c2473a406580423b6441a80e30f42191c2c7403f800e024c0ad838f040e0004010825500ae0ff478185d301c607842c780258f423e1c4284007803e0084060803f013e0b5c0328007061203a40128087014a0ff478185d31026062441f85ef0c960f640df843f015e3bfa052c03f05ae01940748025010e0084060801f1a8a3b642e58813031220fc2f783d9037e12f412683850325001e04f8021000e39a476c8155106a0e3c3d080e3040e3e1c422858e800f027c010825507fa39d40aa838f01c6081c2c78001011200d40038850813f10f41ba809f1cd20fc4736409f807e04b407580619f8a051441f40218042018400f8ea907fa0fc4759844f1d590186030820520960b5a049ce4307fa3922030c01f03d6024c0344021932a0a8403082d6803f06ec18880db079e0084713801f00c30814758401f862200840718e0100c2022400f40618042038c1ee825500ae076c0dd80db079e0c44075812d026a082c106828506e21a1c1d7826b02ba197c57c809f1c15007e01080e307ba0c4400f85d51dcd007e01080e307ba09541888ee7003e039c08d401f8622008407183dd1dce380412a8057024201840dd812d008204fc24882cd0746079422087a11df21dac34383c7003e0292090c02101c60f7406d83cf062206ec76b8e011c4e39cc7738035011201641028eb104aa1754065c0cb0242048c24b40cb83661d543a987a70ee2079409280ca8043008406dc0db073d0dd60aa820d06e10c4618880e30042036e1ba80e305424a0c0dd402183760a842ed80eb08c2008440e926d01b50c461ee83111bfe0fc46fe43dd83760e7c1e780e500421022188c1bb073e0f3c072820506210f3e0dd80e1054200844c74311837605fc07283111d5238841e7803306d90f3e12a80570cee082c0008231189207e476d86871db90c460dd831106db082c0004311806a06ec33b823110a216cc3cc879d0f5e3e2413e83cf1ac6109c34383c686033b647548e2104aa15920ddc2d703d601942084021825a0c44054849108c2176c30181bb06da096c010830102fe29f45898b8b060a1be413984d9158e2d5c16f83dd03790c061b6846103760ebc188825b026a03ac05485db1d820c04190436d88c206ec09a80a90922092c1b681cd82e20c120ddc135062203ac05484610bb6073412d81bb12e60c0618084688377176c2308311039a04d405480eb060211a40dd820d0c6911a60df83dd0e6219741658f7306720cbc92482091e6d0c068d88f7a839b02a409a84c317aa04b40df81a301d60c0477286a913ee07345bc8a6517ae14245de43118152118462b902d062111860a29282889f176c034444da09617bc10944478f9e06c221fc5890afe33ac32b8f68886b0f04037425984b206c2217c129024a26da20fcc25151e327c5ea4415828a3df2201c1eb028a02444af84a687ff00443a584a70806039409583fe880703ac00892770806129c208c3d90d21100e3a59277094e19547bd4091802203ac0729277035e02420bac16101d60044380840301ca010c05f801b02ea023c36a4403894e00443a5812b12be06bc1ffc6550f3d0fe63a5849487ef098433d82f887df1164275413d81ae098409e89a11b950ee61dc8e4887d3095c28643e7a4920c821f2cf0107de3bba1efced91dd23acc40f8e2887af17a441e43b99c8a0fcc721436b81c6038404b80d2807b0dac01e906300490ed677a8e27106a3ac21d0d1591ef50db61e2817f1dad0b5e16b836c873f065421a850503450e260de886f0c350a16122828485af0e2416b8ed8873b2e641cacb790e762e7211cd09504710e4640b8a8c871f3aec76183fd1d810b5e1f88ee8849b3b7476d8ed90712412c126867305ad0e261b683f707fa3b42113d133044d0e160ca81751e550dee2fd8a6486eb06fc0eb41bb8d8a1aa40dd43719d823aec1f88ebe86db3b5c77383f31de9)) (q (ReplayFast.packedGroup 6 0x30c03d820b01c6025c4da835f0f8e2b041b8854c8187047407f81ad01d60014146812f1042420440e90d31ad1025e0b0807b040a082c07180e101a601240618585058e025c35b86170e61030e0d3847d0906089c9338d8d018504be0d681350072087c1278c910e16120c33140ff823a00ec0b081ad01d604b4002828d0e5e0f040a1835f01fe04bc15683b1107e406424187d71ad104be002828d023a06b4397803b02c204b40a1835f01fe04d40978cb9027e00e41338628827f082c0e991a8825f0014146811d035a1cbc01d8161025a050c1af80ff023e069c09f807b0416081407180410302091414787b501720c0c3538397026a03ac096824b0a9a05540978081061227da0aac31522ad04fe09a80eb0072099c10f824f0042009409789f70aa2008c36b8713167503fe096814301d60c6c10682ad007203fc09780cb03c904be09a862881ff008409a824b01d6008c0f280cb17aa00944fb85270dae4a2459d40cba2ae03ec16d40058e96004483f80051ea20cd406581050239032e065801120fe00142eb829d01fe0476303800681ff029427540cb8196004483f874b000a3d4419783310656152c2eb829d0b06073c0dd80a9028a0fe4120869b01fe1cbc2498c9081ff03fc10280e3060625cc08e8e3c81ff079413384f48197004483f874b000a3d4419a832f06620cac2eb829d0b06073c1908607041a08241018039000e0414120849509d61b84000830b0e5e03fc0f24005802241fc2eb806906ea175c034874b03760012040c7ed13f5001600880050bae0834034887722320d3407280eb24ed01be3f88bfa80cf2edc55e89fb17a624745d540058bae01a404285d700d2019c0d481f5037e03ac3a58701000a103c33583e10c2e05a44cc913308aa12f4621806e800b032c2eb806900ce06a409681f50022083c040800501c902060d480eb010201bc83c80f1a4ee40ac16c813e81971d2c2eb806900ce06a409681f5037e03ac008907f0e020ef46e7836f0d7a185c1078999000a039493b84a31f4e04fc0374067802241fc1b385d700d2004483f80a5025a019c10585b903fe0764148843480cf03ac008907f0bae01a407881cf00ce045c0658e3c80cf004483f85d700d202940aa8085025a004403783c10286019c11080e480cf1d2c380898b01be019c097804908b2083c28a81e704310556008907f0bae01a4078808101e707dc0aa40818086020405f40f18e96029409681f5039e25cc042820f03ce45340f6821901d603c407981818782050464b818081e31d2c08b903b00de1c340a0833501e244ca153c4190aaa110c48887f4848f1d2c1538f50844302fc93b8f9280a3174c028906703c501b6303806c8333110470d406d80da04d4110819903a20c841e74199833201b409a91df034a0c84178835f0b7a16620ccc221035201b48ef80850dce08fc123406d825a066409a822f0c0e021403683cf073e01c406e84a6873f0664042806d079e0c341cf43cf810a181c1178407094d01b60d2835f063601b21cfc1a501d606640d484cf026a09a411782c9079e0e7c55c8bbd07bb27dc1b48a64873f0dcc1cf8a0907130e244e343cf978e288444e8c1487472b441398b1c873329f407e89be871f06941af8c4722b2404437882ca85c749dc74942478dd603920ccd1df033218ec3188247122e181c20642c98ae615a45424247a3be0b2c3438221810a07aa0ccc1a5034607d411091df04d241448ac81990596074411e90890d0e404419c832f1a0a16f43ee82c8833306940d181990a2e07d409a8269045e1b3409683990746091c1c789c6848f08bc55d817d0efa3c443de8979045e33a41e3824704bb14e45204247845e147c44a825b04ba091c6f88313024a0b8c12a8b0c878f1b44549439987320ed611783a3977a0e7e563827316250e6611780fd138e03f41c7c9f7071309cc4e9437586ce02921b8c46515710db618a8ba6866f0c544f1431197aa13d42f8871086132f5429583610e2221344298f110eba217c59a858d14850a8e1c682a30b190bfe9388c2c81072c1c04142f99926075a179c59107321e1419888b285bb1f7c1c442d587a62ed2168ca93059f1cdc54a42ab870e31a414e81d9041d074e67781d2854f0cbc11e429d8a8e0d9a149c3e5053a0ee2142c14b1c921004721422984522e3c0928a82849b09341374267875e087a127c3af17a908d62eb8234849b049c059423b9cd21a2c6d941f38cfe09820f2ce431b4e0fd472241e18e1616a434184d10d56401442e41db835a07ca0ddc1bf0352068a0d9c1950bc20a9a04fce49013e39120c4cdb31cea100473441838bc609e44e3415b8f8a1a420aac54d1581053e8a4802704662b02091c6130c9d04862918690823706b424980d881d300445ea40db91723092055c0a500724a9c21b8fc9015602c4742813521f613ac06d897f12e60c8416780e901ff08cc15a40e985aa3a1a06dc0a51ab206542758fc9086e02c487d81351d0a3c2c65584cd04fe036c07482930dba02b488480d081d31cc413f40db86421b8439840a5814a06a426791df026a04b407586830f7612fc546402d805a070c3cb835a814b06b405280eb022d029604280db014a376a06dc12d026a477c06d81a9028619f40d4812d028605840ce813523be036c0428d73035a03a40d883bf0e32) (q (ReplayFast.packedGroup 6 0x12046e5846301be0a0c6ce868f006a184c398869500be07fc101800104ee087a02fc3d104c205dc06b800100be0574104826684ef0a6c35742059cb6052c71b41778cee37746ef8dbf07d2367205ac0b50199046e1ef82311c0502d605a869101c205da05ac0e107a6025c00383d1026a04b40bb8693040a135c100813500ea133c148803f0f9e0c6c00f80650cf205a408d403f81d604d4190803f003e08bc13b83a3016a14ac27c8b5e807f0e1c31b803f10de17a4359833e852303ac09a84cf13e2297c0a38b7306362cd427c85290a562e8c0a08bd4840b0ebc5e34177812e038c102828302ee0332141c687086e003a0bbc3d304d6358c58d4121813e03ac4de409f874a05ac04f81a500da025c33c812103720d7c0a186e9059205dc0b480651cc505de04f806d024206940b581b906be0b240a182fb047505d6376811d0919048604f806d06a60e940b5817502ee1a1c3e2811b024205f6190897309ad04860b5809f074a0d4c0bb811b00da05d43438097099e089408981210a5201d41d784f91495046e03687c502ea1a1c04b812102360ebc18d84d68237050c164811a82ef05d430e802700da19e40ce8097034a05dc267869105960efc7b9803b234e1bc41d9832f067622cc08e8c470d36105c089848d0a5203d40be87830f021f9c3bd82831e4e0264216428381ea0c844b9816302ce0fac03a821e82eb01b404b868f001e1a4a04fca95059e027c549416b800e01b409a8a65152a1cdc54980eb137a027e075812d070e05ac51d8a7d028a1f3c525831501f60a0c26781ad028229c4294827309f2290403a800b10fa05d404f4283828a0e1c51d800704e6290412fc607036e34120b5c12d02d61bec29280fd22d21df43c087fb04be02a454280cd13ba443420c86a711f229c212fc12d22d21e043fd80fd099e058412f8a4b208e0f3453886a7102211d454283490789097e8b4877d10ae14941c38a3b0e960e0437d831504be0c3c1398985023e29545208283072e079c066830b0aa61b34392865104d61a3c34888e10b6a18f43168d570bfa0d1c1d94107a49a2f5c0838a64851f30642f1889d179d0a361b08bd0849730742cb8a2a844f06540dd42198b0e1bda0cdc4dd13922f520bcc135036104e61b68ba717e60d3c9388345024e1e2c3c6811317e21dfc3bd8011158203ac13c8273140e2fec58480fb02720a7c31b819b02f2133c13481b7010a181c04c850505ba104c5b685e505e507de39480cc83a7103c1504113826a074c125806d0226001c09681f7044e00ec0788b030fc6086434740f1807601b40a2825b034a03ac00386870cba1cc4474891708b60ce419d833d0d4a1b144be8265099a06740788fcb13160392132d0811ad20f62113c24b03a601b40fb814501d604b40898007044e1a3c32e843d04b6069401d820d04161cc4474891708b60ce419784cd0d4a337c16086c4844f187414685b5004e2c0c10cccbf095a184c0ce882e83ef092c0d281d3025a044c036822f012e003c01d8f73077e0b2c347832f0676050c2e091a70c9e07dc11d80e304c907de410898f05622c22089c1d3049607dc117870300da001c0758691025a089c11e82af051e086413b8c6d09ae0c6c1bb890b0496074c0368007051e06940fb8693025a08641af812100fe16f400086911a2e089c11e80b9055e03ac089829316910a3e12581d300da001c113823d055e06940758d170d261c0c0a289170c76129c0ce83b5077646041dc80fd140d089e0d281f7025a1a4c30e80270d22345c036800706760e6c3938219044210442558013033a10844174221800e1334253850b01e60daa10cc2fb0b8203620fbc1a50e0601b400386931a2e07b4096882b0286129c85f819d077507b60d2835f03a216f480e41d98d0a39d20e9cbfb0d6a2e9a05cc5bb0171065e0d281b0830309fc0a482ca82ff28ac36589e282d301b40d2870301c6034c18c811d0709006e29484f8801705040a2800f0bfa002c47f868e80170cd40a087cf0e0205840d681a7020a17f434787df0e2a047428a91110016006c65941419fce18f419a868f020a1a4a066c0cd027f04d45da40cd819a04b453b40cd819a304c1178b0d06fa01b41d28141180605fc0b48b87010e049444e813e82d3096c0e88197181105060758145181249c43c6877b0f161dfc2a88127019a304c0d281a70346133c1178b0d06fa284409c8b510cf21f3c608928b0f5203d404c814117da313456282df1b9232f43644141819a304c33c822f161a0c6435b82730d922b12066c3810e6e30441c38ac506a2147453b85570282300c0a287cf019a30245a88a11024e49c418a928901f6286c3c5819b0a52133c3bf848704d1050639b8c110a3a29dc1c38ac501d628448b4877d1e2240fc5c38187072504fe0758a10825f367c71083f51c45047622d845709d503fe54982cf14c903ce22e83ee818712bc0a0409789d6001a007c12d023a06b407f800f041a025c18d9283059208ea04bc11d0076058409a800f06420d7c10680ff035a04b400280970476008409382d10049025e08e81ad2505003e08e81ad2506025c07f811d02c200141468651025e00ec03f820b040a038c0078081848a03ca007c13501d604b44b9800f06be0c1c01081550d9a00941518080812f03fc08e803b02c204d4002828d1c66) (ReplayFast.packedGroup 6 0x4b4023837a80932f1c45c8c28808f16fc093855117aa19241b0837904e21b3411e403f808604d43848011008e0dbc1e686a701d604b401f82a506e2018c5de8049178d018e3748313172227ac1b48b8a807f0c3409a839105c201dc03183ab007e168c61b810b183100fe39d8667007e307a023c0430e1204d43dd8047177a2f1c0248bd707920e4408587068093004455c80eb025a0f72023c1350f76004446a83150e762d5c5538b6b01d604b419b83691495010e186813501d601240218047002204b41c88077075e018e5eb89f7177a2ae4031835d22ce03048e3407786e20e74189812517ae27dc5de8295235d018e5eb89f7177a2f3c55c85cd0efa3c448d7811f231a01da023c043009205e2021c0490086018c0d48087008e19dc0758135019a02241b3861d075e27dc5de8ba706c603f420c8773014205ea044c0490086018c0d48087008e0e1c096867701d60c3409a811701120ebc08b89f7177a2e9c1b184f5078a02846f34089826a49dc07183ff1f06099c648811f020d011e82388f91fce18f481d8046810f010c096804901d61244186808702aa0e9c0e6828905a20334044878b0efe45a416d40898e521554827834a810f04d409680eb17ae27dc5de8a6517aa31143be8f11030e07dc01a406380be001a021c0430352017e0428802808704b409a897300c606fc075805f0e021d2c14e85890bfa1a441ff83bb0bc2460485f80430771017e02480eb026a017a031c13512e60124075812d208e017e02c8bd713ee2de45de8a650a122f5202cc97106261f82024c25b026a03ac024800703ea01b4121812d00bd012612d8135009208b4844805900c600441b883af0dea01de13a8afe80c7096c09a80eb0486017e1898057010d0166844822d04b604d44b980eb0a36033402b83ab0dd20c4c57a89eb011a2e2a02bc9f716f22ef453288a117a901260d4825b061a04d44b981bf01d61b8c36e84b7097604b402b822f0a36016401d873118ae012432e82df08d2128c7b9811501ca082c9334059845e096c68b869311ea245a02bc12d026a060406c83af16f2049453240498dba245c32e8356808f10dc06881e701be17a201fc801102100f603681f509d61f3c1128972806b0d2c57f40338c2202e2018c73b167603ec4fb401b806a37fa001c4a705ae000c27580e303961074069841b086e04d409680e100f6006c26b83af006200843488d07037203347118033021217e435b886f14ca032457f403392e60acc08681e7064a416a018c03103fa16f401989730566015c34c40338f9e07248cf4031842200c43e78e33007a04248d182c6806325cc3dd81e703de1a1433f83cb1dfd006e25382d7000613ac07181cb083a034c09a80eb025a03842678075061a0804103806500020c6c024801b0bc62d9c27c80fb0a56107c03180110af217a437a401b85ae13ac0968135094e000c07181cb083a034c032831b040e0004075802106ca341c0a08dff008e08c403189c701f6032c54f4003894e038c09a80eb025a038400183af09ae0804103800100620364024801b0bc610bc0108e231bfe0224118803301461da43b686730f3a07748208eae8037129c16b84eb01c2038c00183af09ae08041038001009200c406c812d099e01d4164831b003600fc348401b97f6006c5b340498d0a046a01fc6930242049c01f403185ae000c1d784d7026a03ac09684cf094e01d408f883f028620e40b283b9063607443bb80cb1e22004401880fb149601060b287771e2249c41db8b608063060c01891af0241000e09a812d000601041f2400385ae13ac09a80eb025a120c1dc804901b2000c4fb4049829a016426b80fb00920c6c10c40499486049c59a400385ae13ac096813500820f9424183b901f6050c59d82d708f6120c253807b01c6012409a8161034e1f3c346831b0d7e000c28a8123063a1a4c09b404185ae13ac0d384a70d4e017c06c883f0f6a010202cc64d1365011e25382d709d6038c075812d0bf2050441f801f01b2049c4de809f14c9010e0a680d8806b380c1f98dfc804302d41e884a700420fd46a1805307a202d404b8007007617f412881a702c219dc09a812d01d601dc01a8e43090205dc75485d50086000402382091d76099c1558151049e033c5328bc713ee094c94f4043812e19dc01b80390d1e3124141825501be04ba01bc6770d0e0a64460914b01be08c46fe4035804201dc05a83d1012e001c0b080eb025a0fd46a18053007617f412881570296087c11d82090406050c0008ea9059a0d7c18d849b0f423e1c01b81c31dbe00e423f83c30d0e1acc14c80cb02b9008605a8097034e372c01a80210d1e010c00782830002341c6558f0b23f202c488586b70e61008605a8007012e00d409a8c59007617f412881a700420164246811d0fbe21d4066838f07a6007a02cc097000e058423f861323fe2302010c687000e025c01a81a70bfa05040ba86ed019a1a6c1e982cb0041010e2d9809708c600e4347828b0846003a01ac0b51b960f4400380970906198c2d78161007617f41288c590902118c33b80eb006a03940978043011e01640bb80d70baa0a1c12a87a10f46033c7a787af04ce09f4104822b0c8a0b4c05f4177825a04d4101926f04ce08ec02fc6d314c900d605a83d1012e001c0b084830cc600ec2fe825118b2)))) (q (q (ReplayFast.packedGroup 6 0x3cc0de80ad007a0f8c227801504261f3c11f403d84d604bc0f9803c80c30034072826b00c602c41b3854b2216084c227806080c70034019844f108e01861fb812f007b03245914033800e02441ff401b800e00340b0819d01d604b413580e50cee1a44347861d0b6a251401385fd04a2145408e80f30dda1f7c93b83410742030c13080d700ba3bca006c00300460034071820d041610dc040400d81c200f400186870046083421e80cd1d7e06647634003807a1a4c042800d0b7601ec001814505ca0214050800d00f6008c26b803d0d221a4c30e802700361c5431e8011000605140b0819d01d604b401985bb1a2e04d41dd91810772018406c84cd023a21bc36380e7024a0c6c03180fd16e22bb41398aac80c7271c4f382731395018625790bf01a60bb4174809480370214050800d00f6000c0a2816101d604b401184d7007a1a4c34880330b761a9c30e8135099e01d436286c1216604741dc84cd023e059418d87770ef23c44427801b035603340cd8061047a0de42a08a7d1afe0e62030c02302ca1ddc78880eb025a02d41db855502be295c0c8401b80460284006807b010a000c0b0803d0d261a4401981450b761b0408e84cd025a1b1426b831b217e067468b83ba801b00f43488085001a124c04283e4801b00f43498135010a0284006811f1fda01fc00d8201025a03ac070883900c202e403180110c7a0f3419f81070bd2000c1dc8145056a09cc08140b98036081c01e8693026a07b41f3823c80c7008c03a80a1099e047c0b287790efe1ddc788813501d602d41db8bd7145a30e4938916911ba05140b8401b814202147f6802309ad003601e8691026a0214011807b00360f3419f817d0006135c4658201001a177c0f8401b80f600f468b81350cee0214050802300c613ac0df84d701d6080410380cf01c603840ce80b90e06096c1dd817d23021b241dc83b50002006c23683008173021401e8063014213ac0df80eb019e044c34980e101c6008c26b820704020364248807f0d2204d42678075017202d418d812501f6133411080ed248903ee32886cd1e62311c1eb86c90dae03d40b387770ef2215c3bf89eb1a5a3c5c00b8bd880c7021403140ef816a049c00f40cf807a06ac09a819b0d2618e40ca8d170d22021405084cf004601d42758491037e11bc066850b099a177c48b86ed019e02d446581470b2e07345b8407b80f600f4348808507b1033e4fb8323049502e6354817f22ae36040e6403d810a0284267802300ea00f409a80b9030206c400880cf01d603ba067c135010a028405c8181036204b41c8803d099e008c0a287cf01d612fa05cc07b019e04d401e80a1099e008c03a80eb01720044077c0ef183102e62678717183202e42cb40ef81de0dcc2cb8a2881df27d47088ab681730d4c146403d826a021407780231016081c10080b90d0a000404280a101c6038401e811a819f02140a280ce81df008c10681490cfe3b1a05cc1b1002201ec0428023101602e404b80cf882a000a05cc0a1025a205c267802300ea051407580b906360e5409283b7145a2f5c60f8373255d02e605c86670e760dcc27940b9977a27dc6c08b3a816b04d409680fe81470a3c60c85e301de1f32050c085000d023e0cb81a2811b17542e88eb88113078c09483da810f08c40fc407789822e6202cc53f0001010e3cb8078807f06b418f8f60807b069417a84930e35008e186803f034e0514011803d034a068c0d681810006208410a807b082900f6011803f01d604b40a28135072206c43e780110f760b8401e8043062a1f62021c45f0aa2049c075812d17ae27dc0498b3b071a1e34944875909e20b54250403d834e06b40d187db062a27dc049805f06b21e2c3bf8c92804700fc0968145026a010c0108007099e00f40118077003e0164164846b0232024a03bc679007e0c3409a802312e604b40a281431c660a5c021800700420b1403180770cba003c343873102d200e434a86b7059239c41d781e080ef04b40a28143000e058409a82cb1ee61bc419c832f0d6e0b0c1058267043208ea031c1450005008e01f8043000e05840a2802306be0bec01d800280470b3401e803f0086001c2678145004203ac0968135003e0754011806302aa0eac1d3831505a21a240b68551024e49c43c5878d0f221dfc3ac84a509421b34278845108a610e4851803506522b6c5169279043602641968319036a170c42086d880c707541668bd517ae29944fb80930a56153c0b68127071a0d843c6879125164a243ac80f501ee2cec18b84a50d1a1f0c36686cf157206d421c832d043600d2011c03f028a00f409a801f01d604b40898023006a0ebc5ea8bd714ca27dc02f85270a9e0e2c0938d0b2516186459d405f94ca049c0834023822604d401180cd08320ebc5ea8ab9099227da01ec30d007e010c003867701d604b40a28463026a0e1c3e7803d12e6050402f8077067e152c0318333066a0acc08288e080ef010c00387cf070e03ac005910080c70c3419f832f00c5017e1868043000e05040a28135007a1f3c1c3867701d604b423181ef03ce017c348868f0b0618b409982fd00c7018c18a867104e62b92031cbd706c629945d389f715fe0e0c59d405f828a003c6a44043835a017a01fc03f0086025c186856a807f010c01f81350362071c07581e90092) (ReplayFast.packedGroup 6 0x22c022835a8027003c722800d0016001c03e906a801f002c06f8e23025a00346e8800702b2055c0a5802b1dce3afc73681a91072050c1778ef11d5a174c1438fef0d85002e096800d1ba2001c6ff8029001206a40118ebf094e002c722814b1cda080c41c81431d5a3bc41668050801700342538ed10012008c75f8007035a06a46e88dff005203ac09691b1041240640008e6d0b66401c0278042801300340e94007801a03ac0058007025a003c00a8033089e002401084b701e22c0a004c00b0066176c8128007035e002c019872f001e02d400a8113089e19dc01d85ed0bb6067409a8f83209604443cf80130012012c8d880e5017e324400d822b041207e40008645084a312401388db007100ce00a800f000e067409a800b006606c405a812b0d221a4c07285e10c3a49fc0138189024e007c0d788db0016001c93f81890e0a316c43a84a3050900ce00380230d42005409a800b004212dc581825b045a037403882648043001c17d800a802b003c00381350016005401982fb004100ce941800a8043002c0ad81b0802b003c003819d026a002c0308023002a1a8401081b102561a4434980e50bc2187421880270bfd0086003800b096e12ac0ce813500c20b2c0e8823d0bc20c8419e844d22660ae406a4015800e002c0d7800f033a04d4096844f0bb6341c3cf80cd2096005432886871e1610cc20b8021045e096c0cd802300160f44003805704ba00cc557827315e900ce2aa8fb9024a1e3c3ad807f089100860668007001612e425b81af092204d409680d1016a27e42aa8057039a008461c832311122e72010c4cf0e6e01740638a2a801f001c0ce800b001e008447c90470c7a06e47f38cab02821b1c349868f1f064a0c0cf90c320b500860078701000e067403080210bfa0014347861d0c5a1f7c013811d0a2a47fc003800f004217f407280050d1e1874013870100c206743ef811d125d00860958032801f003c003800b089e04d4415904b055e16ac1098021047e0c8400c81f112be1e7c19f81af2235008615c83cc801f001c005844f002204d400784eb07fe12dc21b8247209606cc01e400f800e002c2278011026a06bc2018821086e1f1401e400b80c2001c0058003007601a40a4858b0b121774007819300421c043a58011039e04b424c82410a96005419a91ff08fd00860058003030205e2007c00f0032002c001814904fe018409a80e1030209842be802304b219fc391821f00222b5c10480010462188a00cc00d01c9003e05b8003001601a42ee8149026a00f2005c00b0007000c253400b826a0084003800b035e12440078687001a008c10f820301d600ec33b84cf003208ac3188cbf00c6047c03281cd075a4abc16d406585021eac339813c80c7001c00785fd001a008c10f820300161a1c00c8875023a00ec3188cbf0042018411d84cd0dc224ec09280b480bb1cdc5cd40218016003c343800d0046087c1018011105a0062005c0eb000e025c0058007026a003c343800d0046087c03080eb099e008419083bf016a007c193807b17aa14ac17b8b3a8043025c09a812d001e1a1c0068023043e080c2fe803b04a20c6c032814304760174031802101be371401e402181ca008400380970c3a009c0308d57090207940a58dd080c704d4010800f0d0e0034011821f0406082433b8d07007a035c0008261010e37fa007c00d0046087c101803b000e1a3c01c8063012e003c0968283034e04d40a08f0b0132037c3988081063601940a18073137102060038135004603ac2678321064a02d400f905b064e01ec5ea870f0f520bdc3be8187167d01ee26780cb193d018e3478007035e01ec09a806280f70034003836701560012031c007035e1a3c0068023043e018407585fd007609442678063045e04b412d865d122e23a419080cd015e1cc41bc819b023a133408f80f1070a10dc2478099025e01ec03fc07f099e4abc1c4407f94fa0324589407b97aa197c3d4877d1e2215049578a7c80c719dc2fe803b04a20034011821f0412080c3478007035e018c14b800d000e06bc248803900c203ac26780d70002191411981c118921e6412a87af025e0a040e6819d01be10dc122814f0226262c4e38515078a112c2fb4063801a03ac08b81e50cde13d2030c161000d00de0e6863f19a1006e1028dbe80330034011821f0d1e16d40a2803d002a03040668019039618f43178cbf016a00dc33182090e62232c1908297027a0004322801a806f1554285821f000e058426786c50572315c266811f031e1e343bd8165082e035c000803707ea1bf200cc68f0c3a009c0038161033a00546ab80190e0218b428a811d0e6100660068023043e1a3c30e80270b6a05140038161033a41448ac864f0412198c128860b04c2035c00085b10a2a416412b84ad047600642be403d81be005200dc5b11a190056003800d02c204b40728023002a0efc16582af003600f404b814300e6087c03280ac807b001c16582af001a05840ce8cb7095a1b743e5835704b2129a00dc0070596003415787e30e0605840ce801b095a145425388c10d1e060200dc0070596003407582af02c20efc04b91a71a52129c0c0800b0551005600a80cd18262ed439d8c0e802b09ac00d81b1001a04b41c880630cd2001c0b0819d01ca018430e89450c66190c0138515023a)) (q (ReplayFast.packedGroup 6 0x461c5db90cd0aaa119c02d401b801204d45d18baf1796247439980e91569006609a87331781000e0018741000e00640d48491001604d400d81f504b60c1412191690efa3c446f88c10804b002408940198032006e001873b026a06c4008827915b50066005813501d60694002802100620612002c1a5001204b4003874b002207d40d68655000a050c00c8367021e18440b74019801a04d4075811706423242002c00d0022069400480eb077e0014253834d05c60062001c00b06fe00245fd85290036000c5b392891845006e00581350036096c04d8b988037001c0dd874b02f1000e011801b06a6002c09a8003184e049c50484471835000e09a80eb025a0694010802703ea0dbc26782a500050086134800680371c840058009026a001c0d8874b002206ec170824900dd002e0058025003604b4003816b0352027a005c00b026a04b41bd400b801604b45468025003604b40038349013d002e004812d026a008452c86770036002c1bd40218cee04b42fd801104f228ea00dc0eb025a26f2007c007035a069c13d400b802204c2004c021026a04b453280090056008409a802917aa002c00d800f0e421ccc13780bd1775006e0ca8007035a003401f801b03b6068c03e82bf05760074107400f801600240158021026a00a45ea8361025a008c016800f001200a40158021026a03ac0238bc6805b008409a8bbc8017008409a800700da2f5c003806d001200ac010813500522f541b0852b00161874075812d071a2f1c3248093177a1e2c17580328053001c1138021026a2f1c0108135025a29940168029004204d45de812703ea0044384802b004204d408584d3157a0d7401192ae805b00a4384802b004204d4096802d177a2f1c532810b17ad00b600586330c86008409a812d005a0c940a18219000e07642028000805703ac09a89f70043008400380eb001618f4036802b05b500ce0ed8006804300ac010802f81d604d42f1402b804200ac005863d0052001c113812d151a30648b4877d1e2249c4611402d801618f40148643026a03ac0968007034a07d426781a9031a000a015c02b032a001c0dd802306a604d405a801f002649c4504878b0efe088c0d682f88057065400381bb0042069403681d7035a009a010c195026a03ac09680070cee0084015802d005e0dec0dd8031808e0122017c02b0cee03ac173402d805603ac016802b0042001c33b8195026a04b48b4877d1e221d0439d80b303760bfa016c7410cb100ae0ca80110056001c0dd8279159d00ae0088021004609e426980eb025a271c21d8a3a80430084008802904f22b1a014c00b000e06b4035871d010a1f52010c677032a04d40038021035a023a010c6770309006e00381ad032a03ac00681bb007e058c88c400b800e077c0d6800b035202941b3801b0042009c13c87410052001c0ef80a506ce06b42718ac88053002c0ef8007035206b40528367003600840138353026a04b48b3877d1e2200a4938837a80531d04614402786a604b45468c1922ce1df4788927101b500860ef8007014a0d9c09a801b035a06a4005812d1f9206c41bd8049177a0da455c401b826a03ac4fb800b03be03ac00380a506ce0b9a00ac1350e0d003e5e5824d1411002e8ef80068013089c003400380ee08a414740018012003c000800d1b66008c0018dc3000e06b40d484cf025a03ac09a831b022e369c44984f5024e0eb453e81010b2e26c2001cdb3000e06a409682c88003001c0078001010a008c6e14001801e002c00180070816080c6df8dcb0352082400080151b3a04b49528850802b001c303840b061a047c0d681a9099e04b4075813520d6050c41c80a303a2369c18d8031102e13d40628040801f01d40e9812d0042006c007800b002a009c00381a900a60824000808b00f21d7c3398fd5005220e40a181d1011a0b3418d849b014a08d406f80828053001c03c87611f0e39a472d802d027602ec1d48e77084608ac83f8e78802b005400d40278406001c3038053000e06a4014813501d606b4267830d004e0a3a014c007028639a46f58209005e000403c879710a1009e0b080291cd21a0c0178e77004e16d40c640299072074401382090115009e1668053000e01e418d875f014a19cc411849b0cfe3ada010c075094d006e00780750016129c0e9801b0046398a00dc007035a06a409680eb0782050c7e282cd0046014c0038e3d1d7600ac03c87610ebe3d3c339849b1d4607fc000801b0b660404242401b805e001c000835b0b664192007c007023e01d40078263035a32440a880eb022e0a5c0058053094e3aec01780790ec21d7c7c3801b1d4607fc02c4013826a03ba007c075001e022c017802b002608242094013800e06b4075907d1c85003e003800b00a601e43af807502a6006c007841304063ac2007c0070016014c03c875f0036052c7ea80270ec23e1c03a81ad002603940758021001e045a010ce3700423932013c49d0ba20f6a010c007035207ec1788203042e08e4377401b9faa19cc2ea80888027052c0058053000e01e43af86730026037c70687eb1c6e005603a8203094d004e00381ad00a601e43b08f871d0a003e14b82bb056e00040e285b30b623b7a005c007001a374400580df1c4601340078e45002639b40a881531d7e3b9c0d68e85052e0aec15b8eef0002) (q (ReplayFast.packedGroup 5 0x3456c873715b5003600281a7000e06b40d1800d0002001c3038d3f003a129a005c0130efa0014231800b00060dfc00887cf002a00642948c4d251219c200cc00b001204d409c8b48802b004c3be800917e631345674013800a069c00381ad0346150c001800100da002c78892711f7230ac44a81871721003e0a280058016000c1bf8007000201b40758005001e286451580110692271c510884b068a09cc366853d1286278a007c003000a002c096800f0aae004c60e91690efa3c447dc83c7030e0172009c00b001e155c001800700220d24009877d1e2249c47dc8acf172209cc0c38b1a8027000c0049169158e31345f8400f80060d4c0028023000e0004036800b1872307c1a4823718550016006800b00060dfc003800100da04d4075870906aa0c8c39b817122d2147c00f877d035206ec78880cd1be21ca42a08555173a0d2c08f8037072e06dc4b480c10dc209b430081ea8007001c000806d0016002409a80eb025a005400181a9015205140dd8bd5022613fc28080cd083200140098f170efa3c443948057006a0684264800e802704d4001814502e60052007c1351571001600a81350002001c00181a901522f541b081bb0a2e051407586a908520c42001c13500062f545e38011000e00040368009026a03ac096805e800700340118015000e0004036800b02da002409a87090a560d84089801f002615445048003071a16349458923177a1e2c3c980f501ee03e40d6877f109e0c7c06687a90686106402d8099013a1a9c22880e50e220304313861f07aa1bf2001c007000201b409a8bd680030004075813513ee000407580030cce0004075800f000a0b9a007c00101d6001c0d481f505cd000e0178001826a000c5e78009000604d45d380030032003c09f80090016049c248813501d611dc20c800107a21d5c37e80c10036019c580821d04d6029c3288379054d006e00083d100160e3432982a6801f00642488003026a06940028bd5001e006c0108bac80370d84005812700462822007c003026a0064248801b000a2f54295800b0aa2003c012891d004e2acc269818a803704d40018bce8033000c0058135000e0064014801b17662f142aa81a903ea2f540158bbb1112096c5bb402b801e0062014c0190006002409a8007174606a40fa81128037006400181350036247455c802780020f4420c800b08ee15540d2813500222f54010800d004e3c5c3be87830fde1f9c2228d1f07d9009e09a80eb01fa2bec02a84f48037000c09f4019800604d45e78009026a001c00d81bb028a145c3a58bd50032044c1b091670f0e21543c187e7001605b409a87330c42) (ReplayFast.packedGroup 1 0x38005035a000c000806d01d6003c0048a2d057a00444e3827304be274a004c00f000e000c000806d001203ac009877d0016044c00b8c4d0196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34470 : (runProg 6 (evenMask 217) (s34470,get4 s34470 0) p34470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h60 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1023 84),(R (R Z5154 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1834,(R Z5819 u103 103),Z1834,Z1834⟩,⟨Z2666,(R (R Z7009 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u72 Z180 72),Z4176,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5298,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2175,Z6106,Z2175,Z2175⟩,⟨(R u24 Z2853 24),Z7381,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z475 12),Z4472,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1407,Z5541,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7805 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z696,Z4672,Z696,Z696⟩,⟨(R u29 Z1557 29),Z5675,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R (R Z6624 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R (R Z5854 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R (R (R Z7129 u40 40) u98 98) u104 104),Z2748,Z2748⟩⟩,⟨⟨Z267,(R (R Z4243 u60 60) u124 124),Z267,Z267⟩,⟨Z1329,(R Z5435 u103 103),Z1329,Z1329⟩,⟨Z2211,Z6170,Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z7547,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4540,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5578 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z6440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩,⟨⟨(R u80 Z807 80),(R (R Z4722 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1595 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z6743,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R (R Z5232 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,Z5942,Z1996,Z1996⟩,⟨Z2776,Z7245,Z2776,Z2776⟩⟩,⟨⟨Z300,(R (R Z4360 u60 60) u124 124),Z300,Z300⟩,⟨Z1354,(R (R Z5478 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨(R Z2993 u124 124),(R (R Z7705 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4578 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),Z5610,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,(R Z6536 u98 98),Z2381,Z2381⟩,(R u64 Z3279 64)⟩,⟨⟨(R Z904 u20 20),Z5072,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5737,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2574 u98 98),Z6813,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3892,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,Z5263,Z1191,Z1191⟩,⟨Z2133,Z6016,Z2133,Z2133⟩,⟨Z2818,Z7330,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4415,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1383,(R Z5513 u103 103),Z1383,Z1383⟩,⟨Z2269,Z6278,Z2269,Z2269⟩,⟨Z3041,(R (R (R Z7746 u40 40) u98 98) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4627 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1510 29),Z5642,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩,⟨⟨(R Z959 u20 20),Z5122,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1800,(R (R Z5776 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R (R Z6861 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1030 84),Z5163,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨(R Z2675 u124 124),Z7017,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4183,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,Z6126,Z2185,Z2185⟩,⟨(R (R Z2887 u104 104) u128 128),Z7513,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z495,Z4492,Z495,Z495⟩,⟨Z1411,(R (R Z5556 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6414,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R (R Z7810 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z724,(R (R Z4684 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1567 29),(R Z5686 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R (R Z5187 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1945 u40 40),(R (R Z5860 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2754,(R (R Z7146 u40 40) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z276 72),Z4314,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1336,Z5442,Z1336,Z1336⟩,⟨Z2215,Z6184,Z2215,Z2215⟩,⟨Z2965,(R (R (R Z7589 u40 40) u98 98) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4544 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z6498,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4727 u60 60) u124 124),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u64 (R u24 Z1615 24) 64),Z5723,(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u49 Z2527 49),Z6757,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3866,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1146,Z5243,Z1146,Z1146⟩,⟨Z2003,Z5978,Z2003,Z2003⟩,⟨Z2781,(R (R Z7266 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z320,Z4367,Z320,Z320⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨Z2239,Z6251,Z2239,Z2239⟩,⟨Z2997,Z7712,Z2997,Z2997⟩⟩,⟨⟨Z564,Z4588,Z564,Z564⟩,⟨(R u93 Z1497 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R Z6543 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨(R u84 Z920 84),Z5100,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1730,Z5741,Z1730,Z1730⟩,⟨(R u49 Z2578 49),(R Z6839 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),Z5267,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨Z2831,(R (R (R Z7354 u40 40) u98 98) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u124 124),Z6358,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3045,(R (R Z7770 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z618,(R (R (R Z4639 u60 60) u103 103) u124 124),Z618,Z618⟩,⟨(R u93 Z1530 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2441 64),Z6594,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3372⟩,⟨⟨(R u84 Z968 84),Z5133,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1814 u103 103),(R (R Z5787 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z6921,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z5169 u60 60) u103 103) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R (R Z5835 u60 60) u103 103) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),Z7057,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4208,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5309,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z7523 u40 40) u98 98) u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z505,Z4507,Z505,Z505⟩,⟨(R u12 Z1416 12),Z5568,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6422,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩,⟨⟨(R Z747 u16 16),(R (R Z4699 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6664,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),Z5209,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1960,(R (R Z5866 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2764,Z7181,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z286 72),Z4332,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1344,Z5455,Z1344,Z1344⟩,⟨Z2220,(R Z6196 u98 98),Z2220,Z2220⟩,⟨(R Z2972 u60 60),(R (R Z7605 u40 40) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z550,Z4552,Z550,Z550⟩,⟨(R u93 Z1485 93),Z5597,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6506,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5060,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5727 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),Z6770,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1151 24),Z5253,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z2095 45),(R Z5990 u98 98),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2787,Z7275,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z328 72),Z4383,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1367,Z5497,Z1367,Z1367⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨Z3015,(R (R (R Z7733 u40 40) u98 98) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4610 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1502 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z6556 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨(R u84 Z924 84),Z5110,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z5282 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2158,Z6058,Z2158,Z2158⟩,⟨(R Z2837 u103 103),Z7367,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4458 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5527,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R (R Z6369 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),(R (R Z7774 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4651,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5656,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6608 u40 40) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3384⟩,⟨⟨(R u84 Z972 84),Z5142,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1820,(R (R Z5799 u60 60) u124 124),Z1820,Z1820⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6951 u40 40) u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R (R Z5175 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u45 Z1873 45),(R (R Z5847 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),(R (R Z7099 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z4227,Z247,Z247⟩,⟨Z1316,Z5419,Z1316,Z1316⟩,⟨Z2204,Z6148,Z2204,Z2204⟩,⟨(R u49 Z2901 49),(R (R Z7541 u40 40) u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z509 u76 76),Z4527,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1440,Z5572,Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6432,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u80 Z757 80),(R (R Z4711 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6694,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z5217,Z1128,Z1128⟩,⟨(R Z1974 u104 104),(R (R Z5872 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2772,(R Z7238 u98 98),Z2772,Z2772⟩⟩,⟨⟨Z290,Z4355,Z290,Z290⟩,⟨Z1348,(R (R Z5461 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2224,Z6206,Z2224,Z2224⟩,⟨Z2989,(R (R Z7610 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z556,Z4567,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5604,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6518,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6795,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1158 24),Z5259,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2116 109),(R (R Z5998 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,Z7323,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z334 72),Z4408,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1374,(R (R Z5506 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2253,Z6266,Z2253,Z2253⟩,⟨(R Z3021 u60 60),(R (R (R Z7742 u40 40) u98 98) u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4616,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1506 29),Z5636,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z6570 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3333⟩,⟨⟨Z934,Z5117,Z934,Z934⟩,⟨Z1788,Z5752,Z1788,Z1788⟩,⟨(R u113 Z2603 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4163,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1216 24),(R Z5291 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2162,(R (R Z6072 u40 40) u104 104),Z2162,Z2162⟩,⟨Z2841,(R (R Z7373 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z470 12),Z4466,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1402,Z5533,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6374,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7799 u40 40) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4663 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,(R (R Z5660 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2494 49),(R (R Z6616 u40 40) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3433⟩,⟨⟨Z988,Z5146,Z988,Z988⟩,⟨Z1827,Z5810,Z1827,Z1827⟩,⟨(R (R Z2654 u20 20) u60 60),Z6985,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1024 84),Z5158,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1838,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1838,Z1838⟩,⟨(R u84 Z2667 84),(R (R Z7010 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4178 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,Z5299,Z1254,Z1254⟩,⟨Z2178,Z6114,Z2178,Z2178⟩,⟨(R u64 (R u24 Z2855 24) 64),Z7490,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z478,Z4476,Z478,Z478⟩,⟨Z1408,Z5547,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6408,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7806 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),Z4679,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6632,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z5182,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R Z5857 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2749,(R (R Z7137 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4244 u60 60) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1330,Z5436,Z1330,Z1330⟩,⟨Z2212,Z6171,Z2212,Z2212⟩,⟨(R u113 Z2934 113),(R (R Z7580 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4541 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1468 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4723 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1604,Z5719,Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z6748,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5236,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1998 u40 40),Z5954,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2777,(R (R (R Z7249 u40 40) u98 98) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z315,Z4363,Z315,Z315⟩,⟨Z1355,(R Z5483 u103 103),Z1355,Z1355⟩,⟨Z2236,Z6238,Z2236,Z2236⟩,⟨(R Z2994 u124 124),(R (R Z7706 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4579 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2382,Z2382⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z906 u20 20),Z5096,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z6831 u40 40) u104 104),Z2575,Z2575⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z5264,Z1192,Z1192⟩,⟨Z2136,Z6018,Z2136,Z2136⟩,⟨Z2820,(R (R Z7345 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4418,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1384,Z5516,Z1384,Z1384⟩,⟨Z2270,Z6280,Z2270,Z2270⟩,⟨Z3042,(R Z7748 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4628 u103 103),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z6580,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3353⟩,⟨⟨(R Z960 u20 20),(R (R Z5124 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1811,(R (R Z5780 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6863,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),Z5164,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1864,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1864,Z1864⟩,⟨Z2681,Z7018,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z4187,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5306,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u98 98),Z6128,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7514 u40 40) u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z502,(R (R Z4502 u60 60) u124 124),Z502,Z502⟩,⟨Z1412,(R Z5561 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6416,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z741,Z4687,Z741,Z741⟩,⟨(R u29 Z1568 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5190 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1946 u40 40),(R (R Z5861 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2756,(R (R Z7148 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z277 72),Z4316,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1337,Z5443,Z1337,Z1337⟩,⟨Z2217,Z6190,Z2217,Z2217⟩,⟨(R Z2968 u60 60),(R Z7590 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z524,Z4547,Z524,Z524⟩,⟨(R u29 Z1477 29),(R Z5590 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6500,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 Z819 80),(R (R Z4728 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u64 Z1619 64),Z5724,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2528 49),Z6759,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z1147 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z2782,(R (R Z7267 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z321 u8 8),Z4370,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1359,Z5493,Z1359,Z1359⟩,⟨Z2240,Z6252,Z2240,Z2240⟩,⟨(R Z2998 u124 124),Z7714,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4599,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1498 93),Z5623,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R Z6544 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨(R u84 Z921 84),Z5103,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1735,Z5742,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R (R (R Z6840 u40 40) u98 98) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z6038,Z2151,Z2151⟩,⟨(R Z2834 u103 103),(R Z7355 u98 98),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R Z5524 u103 103),Z1391,Z1391⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6362 u98 98),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),(R (R Z7771 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6596,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3373⟩,⟨⟨(R u84 Z969 84),(R (R Z5135 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1815,(R Z5791 u103 103),Z1815,Z1815⟩,⟨Z2626,(R (R Z6924 u40 40) u104 104),Z2626,Z2626⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5172,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1869 u104 104),(R (R (R Z5836 u60 60) u103 103) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4215,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,(R (R Z6138 u40 40) u104 104),Z2197,Z2197⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7531 u40 40) u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z4510,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5569 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z6424,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3201⟩,⟨⟨(R Z748 u16 16),(R (R Z4700 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),Z5697,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6666,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),Z5211,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5867 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2768,(R (R Z7207 u40 40) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z287 72),Z4336,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1345,Z5457,Z1345,Z1345⟩,⟨Z2221,Z6198,Z2221,Z2221⟩,⟨Z2978,(R (R Z7606 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z551,Z4556,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5601,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6508,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5062,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),(R Z5728 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),(R (R Z6771 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1153 24),Z5254,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u45 Z2096 45),(R Z5992 u98 98),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2795,Z7309,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z329 72),Z4384,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1368,(R (R Z5500 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u12 Z2246 12),(R (R Z6262 u40 40) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3016,(R Z7734 u98 98),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4611 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1503 29),Z5632,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2396 45),(R Z6558 u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3320⟩,⟨⟨(R u84 Z925 84),(R (R Z5112 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1770,Z5749,Z1770,Z1770⟩,⟨(R u49 Z2590 49),Z6849,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z4156,Z139,Z139⟩,⟨(R u24 Z1203 24),(R Z5286 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2159,(R Z6062 u98 98),Z2159,Z2159⟩,⟨(R Z2838 u103 103),(R (R Z7370 u40 40) u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z455,(R (R Z4459 u60 60) u124 124),Z455,Z455⟩,⟨Z1396,Z5528,Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R (R Z6370 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),Z7776,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4659,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5657,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R (R Z6610 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3385⟩,⟨⟨Z979,Z5143,Z979,Z979⟩,⟨Z1821,(R (R Z5804 u60 60) u124 124),Z1821,Z1821⟩,⟨(R Z2651 u20 20),Z6952,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z5176,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5849,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R (R Z7120 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z255,Z4228,Z255,Z255⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨Z2207,Z6154,Z2207,Z2207⟩,⟨(R u113 Z2921 113),(R (R Z7542 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z4528,Z510,Z510⟩,⟨(R u84 Z1441 84),(R (R Z5574 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2331 45),Z6434,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z776,(R (R Z4712 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1592 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2520 113),Z6696,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,(R (R Z5219 u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z1975 u98 98),Z5886,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2773,Z7239,Z2773,Z2773⟩⟩,⟨⟨Z292,Z4356,Z292,Z292⟩,⟨Z1349,Z5462,Z1349,Z1349⟩,⟨Z2225,Z6212,Z2225,Z2225⟩,⟨Z2990,(R (R (R Z7689 u40 40) u98 98) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z557,Z4568,Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z6520,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5069,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5734,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6798 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,(R Z5260 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R (R Z6000 u40 40) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,(R (R Z7324 u40 40) u104 104),Z2807,Z2807⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4410 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1377,(R (R Z5507 u60 60) u124 124),Z1377,Z1377⟩,⟨(R u12 Z2255 12),Z6267,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3023 u60 60),(R (R (R Z7743 u40 40) u98 98) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4619,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1507 29),Z5637,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R (R Z6571 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3335⟩,⟨⟨Z936,Z5118,Z936,Z936⟩,⟨Z1789,(R (R Z5758 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z4164,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5294,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2165,Z6078,Z2165,Z2165⟩,⟨(R u24 Z2844 24),(R (R Z7374 u40 40) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z471 12),Z4467,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1403,Z5535,Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7800 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4664 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),Z5661,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R (R Z6618 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3434⟩,⟨⟨(R u84 Z1017 84),Z5147,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,(R (R Z5811 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2660,Z6987,Z2660,Z2660⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3724,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1025 84),Z5160,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,(R Z5823 u103 103),Z1852,Z1852⟩,⟨(R u84 Z2670 84),(R (R Z7011 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z4179 u60 60) u124 124),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u29 Z1255 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u98 98),Z6118,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 (R u24 Z2858 24) 64),(R (R Z7493 u40 40) u104 104),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨Z491,(R Z4484 u103 103),Z491,Z491⟩,⟨Z1409,(R (R Z5548 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z6410 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7808 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z714,(R (R Z4682 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1565 29),(R Z5682 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6638,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1931,Z5858,Z1931,Z1931⟩,⟨Z2750,Z7138,Z2750,Z2750⟩⟩,⟨⟨(R Z270 u8 8),Z4247,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1333,Z5438,Z1333,Z1333⟩,⟨Z2213,Z6178,Z2213,Z2213⟩,⟨Z2942,Z7581,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4542 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1472 29),Z5582,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),(R Z6494 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3237⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4724 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1606,Z5720,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6753,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R Z5239 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1999 u40 40),Z5962,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2778,(R (R Z7257 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z316,Z4364,Z316,Z316⟩,⟨Z1356,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨Z2237,Z6242,Z2237,Z2237⟩,⟨(R Z2995 u124 124),(R (R Z7707 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4580 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z5618,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6540 u40 40) u98 98) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z907 u20 20),Z5097,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,Z5739,Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z6832,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z5265 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2138,Z6022,Z2138,Z2138⟩,⟨Z2822,Z7346,Z2822,Z2822⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4419,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1385,(R (R Z5518 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2273,Z6282,Z2273,Z2273⟩,⟨Z3043,(R Z7751 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4635 u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1528 93),Z5646,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2433 u103 103),Z6586,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3357⟩,⟨⟨Z962,Z5126,Z962,Z962⟩,⟨(R Z1812 u103 103),(R (R Z5783 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),Z6901,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),(R Z5167 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5831 u103 103),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z7045 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4188,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2187 u98 98),(R Z6132 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7515,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z503,(R (R Z4503 u60 60) u124 124),Z503,Z503⟩,⟨Z1413,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z6418 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3170 64)⟩,⟨⟨(R Z745 u16 16),Z4691,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z5693,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6658,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1096 24),(R (R Z5191 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1948 u40 40),Z5862,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2762,Z7177,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z284 72),Z4318,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1342,Z5447,Z1342,Z1342⟩,⟨Z2218,Z6191,Z2218,Z2218⟩,⟨(R Z2969 u60 60),(R (R Z7597 u40 40) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z531,Z4548,Z531,Z531⟩,⟨(R u29 Z1483 29),Z5593,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),(R (R Z6502 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4731,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R Z5725 u103 103),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u49 Z2529 49),Z6766,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,(R (R Z7270 u40 40) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z323 u8 8),Z4372,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1360,Z5495,Z1360,Z1360⟩,⟨Z2241,(R Z6254 u98 98),Z2241,Z2241⟩,⟨Z2999,Z7715,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z568 12),Z4607,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1499 93),(R Z5625 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),(R Z6548 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3317⟩,⟨⟨(R u84 Z922 84),Z5104,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1736,(R (R Z5744 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6841 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z5279,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨Z2835,(R (R Z7362 u40 40) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z441 65),Z4442,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5525,Z1392,Z1392⟩,⟨(R (R Z2293 u76 76) u124 124),Z6366,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),(R (R Z7772 u40 40) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4643 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5652,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2468 80),(R (R Z6602 u40 40) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3378⟩,⟨⟨(R u84 Z970 84),(R Z5140 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),(R (R (R Z5793 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,Z6925,Z2628,Z2628⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5173,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5840 u60 60) u124 124),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2714 113),Z7064,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4223 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R (R Z5311 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2199,(R (R Z6140 u40 40) u104 104),Z2199,Z2199⟩,⟨Z2893,(R (R Z7539 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z507 u76 76),Z4520,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1425 12),Z5570,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),Z6426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3202⟩,⟨⟨(R u80 Z755 80),Z4703,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1583 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6668,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1109 24),Z5215,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5869 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2769,Z7216,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z288 72),Z4343,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1346,Z5458,Z1346,Z1346⟩,⟨Z2222,(R (R Z6202 u40 40) u104 104),Z2222,Z2222⟩,⟨Z2979,(R (R Z7607 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z554,(R Z4559 u103 103),Z554,Z554⟩,⟨(R u93 Z1487 93),Z5602,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6512,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5065 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2549 113),Z6772,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1154 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2110 109),Z5994,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R (R Z7312 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z331 72),Z4395,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1369,(R (R Z5503 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u12 Z2249 12),(R (R Z6264 u40 40) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3017,(R Z7735 u98 98),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4612 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1504 29),Z5633,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),(R Z6560 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3325⟩,⟨⟨Z926,Z5114,Z926,Z926⟩,⟨Z1782,(R (R Z5750 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2591 49),Z6850,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R Z4160 u103 103),Z141,Z141⟩,⟨(R u24 Z1205 24),(R Z5287 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2160,Z6066,Z2160,Z2160⟩,⟨(R Z2839 u103 103),(R (R Z7371 u40 40) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z459,(R (R Z4460 u60 60) u124 124),Z459,Z459⟩,⟨Z1400,(R (R Z5529 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R (R Z6371 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,(R (R Z7797 u40 40) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4660,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5658,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),(R (R Z6612 u40 40) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3427⟩,⟨⟨Z980,Z5144,Z980,Z980⟩,⟨Z1822,(R (R Z5808 u60 60) u124 124),Z1822,Z1822⟩,⟨(R (R Z2652 u20 20) u60 60),Z6960,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5177,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z7121,Z2734,Z2734⟩⟩,⟨⟨Z256,Z4232,Z256,Z256⟩,⟨Z1327,(R (R Z5428 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R (R Z7543 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4531,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u84 Z1444 84),Z5575,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4716,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,Z5223,Z1139,Z1139⟩,⟨(R (R Z1976 u98 98) u104 104),Z5899,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2774,(R (R Z7240 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z293,(R (R Z4358 u60 60) u124 124),Z293,Z293⟩,⟨Z1350,Z5463,Z1350,Z1350⟩,⟨Z2230,Z6218,Z2230,Z2230⟩,⟨Z2991,(R Z7690 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z558,Z4575,Z558,Z558⟩,⟨(R u93 Z1491 93),Z5606,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6528,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5070 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5735 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3888,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z5261,Z1187,Z1187⟩,⟨(R u109 Z2122 109),Z6004,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2815,Z7325,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4411 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1380,Z5509,Z1380,Z1380⟩,⟨(R u12 Z2257 12),Z6270,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3037,(R (R (R Z7744 u40 40) u98 98) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z585 12),(R Z4623 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1508 29),Z5638,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R (R Z6572 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3337⟩,⟨⟨(R Z957 u20 20),(R Z5119 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1791,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2605 113),(R (R Z6859 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4167,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z5295 u60 60) u124 124),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2166,Z6086,Z2166,Z2166⟩,⟨(R u24 Z2847 24),Z7379,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z472 12),Z4470,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1404,Z5537,Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z6390,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7803 u40 40) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),Z4667,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z6620 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩,⟨⟨(R u84 Z1018 84),(R Z5149 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1832,(R (R Z5814 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u84 Z2661 84),(R (R (R Z6993 u40 40) u98 98) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1029 84),(R (R Z5162 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,(R Z5824 u103 103),Z1853,Z1853⟩,⟨(R u84 Z2673 84),(R (R Z7012 u40 40) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z194,(R (R Z4180 u60 60) u124 124),Z194,Z194⟩,⟨Z1278,Z5302,Z1278,Z1278⟩,⟨(R Z2184 u98 98),Z6120,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2867,(R Z7512 u98 98),Z2867,Z2867⟩⟩,⟨⟨Z492,Z4491,Z492,Z492⟩,⟨Z1410,Z5550,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z6412 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7809 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z722,(R (R Z4683 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1566 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6640,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨(R u93 Z1088 93),Z5186,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z5859,Z1943,Z1943⟩,⟨Z2751,(R (R Z7145 u40 40) u104 104),Z2751,Z2751⟩⟩,⟨⟨(R u72 Z275 72),Z4251,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1335,(R (R Z5440 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2214,Z6182,Z2214,Z2214⟩,⟨Z2946,Z7585,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4543 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),(R Z6496 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3255⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4726 u60 60) u124 124),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u64 Z1613 64),(R (R Z5722 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2526 49),(R (R Z6756 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z5242,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2001 u40 40),Z5974,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2780,(R (R Z7265 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z319,Z4366,Z319,Z319⟩,⟨Z1357,(R (R Z5491 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨(R Z2996 u124 124),(R (R Z7708 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4587,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5620,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R Z6542 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u64 (R Z3286 u60 60) 64)⟩,⟨⟨Z908,(R (R Z5099 u60 60) u124 124),Z908,Z908⟩,⟨Z1725,(R (R Z5740 u60 60) u124 124),Z1725,Z1725⟩,⟨(R u49 Z2577 49),Z6836,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z5266,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2144,Z6024,Z2144,Z2144⟩,⟨Z2828,Z7350,Z2828,Z2828⟩⟩,⟨⟨Z406,Z4420,Z406,Z406⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2279,Z6288,Z2279,Z2279⟩,⟨Z3044,(R (R Z7769 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4638 u60 60) u103 103) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,Z3359⟩,⟨⟨(R u84 Z967 84),Z5127,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1813 u103 103),(R (R Z5786 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6907 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5168 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R Z5832 u60 60) u103 103) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2687 49),Z7055,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4199,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5308,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u98 98),Z6134,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7517,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z504,(R (R Z4504 u60 60) u124 124),Z504,Z504⟩,⟨Z1414,Z5567,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R (R Z6420 u40 40) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4698 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5694,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6660,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1098 24),Z5192,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1949,(R (R Z5863 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2763,(R (R Z7180 u40 40) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u72 Z285 72),Z4327,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1343,(R (R Z5451 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2219,(R Z6194 u98 98),Z2219,Z2219⟩,⟨(R Z2970 u60 60),Z7599,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z538,Z4551,Z538,Z538⟩,⟨(R u93 Z1484 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R (R Z6504 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4732,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z5726 u103 103),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2530 49),Z6768,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1149 24),Z5249,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z2090 45),Z5988,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2785,Z7274,Z2785,Z2785⟩⟩,⟨⟨(R Z325 u8 8),Z4374,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1364,(R (R Z5496 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2242,(R Z6256 u98 98),Z2242,Z2242⟩,⟨Z3011,Z7727,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z569 12),Z4608,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1501 29),(R Z5627 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R Z6554 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨(R u84 Z923 84),Z5109,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1737,(R (R Z5747 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z6842 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z5280,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2157,Z6050,Z2157,Z2157⟩,⟨(R Z2836 u103 103),Z7363,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4447,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨(R (R Z2294 u76 76) u124 124),Z6368,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R (R Z7773 u40 40) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4647 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5655 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2474 80),(R (R Z6606 u40 40) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3382⟩,⟨⟨(R u84 Z971 84),Z5141,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,Z5797,Z1818,Z1818⟩,⟨(R Z2649 u60 60),Z6948,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5174,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1871,(R (R Z5844 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,(R Z4224 u103 103),Z244,Z244⟩,⟨Z1307,Z5312,Z1307,Z1307⟩,⟨Z2203,Z6142,Z2203,Z2203⟩,⟨(R u49 Z2895 49),(R (R Z7540 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4524 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5571,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 Z756 80),(R (R Z4710 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),Z5701,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6680,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),Z5216,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5870 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2771,(R (R Z7219 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z289 72),Z4347,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1347,Z5460,Z1347,Z1347⟩,⟨Z2223,(R (R Z6204 u40 40) u104 104),Z2223,Z2223⟩,⟨Z2982,(R (R Z7608 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z555,Z4563,Z555,Z555⟩,⟨(R u93 Z1488 93),Z5603,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z6515,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5731 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z6774,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1155 24),Z5257,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2115 109),Z5996,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2797,Z7313,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z332 72),Z4399,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1370,Z5505,Z1370,Z1370⟩,⟨(R u12 Z2251 12),Z6265,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3018,(R (R (R Z7741 u40 40) u98 98) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z579 12),Z4615,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1505 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R Z6564 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3326⟩,⟨⟨Z927,Z5116,Z927,Z927⟩,⟨Z1783,(R (R Z5751 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2602 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4162,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u24 Z1210 24),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2161,(R (R Z6070 u40 40) u104 104),Z2161,Z2161⟩,⟨Z2840,(R (R Z7372 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z460 12),Z4463,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1401,Z5531,Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R (R Z6372 u40 40) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R (R Z7798 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z671,(R (R Z4662 u60 60) u124 124),Z671,Z671⟩,⟨Z1552,Z5659,Z1552,Z1552⟩,⟨(R u49 Z2493 49),(R (R Z6614 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3432⟩,⟨⟨Z981,(R (R Z5145 u60 60) u124 124),Z981,Z981⟩,⟨Z1826,Z5809,Z1826,Z1826⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6984 u40 40) u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5179,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R (R Z5851 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z7125,Z2742,Z2742⟩⟩,⟨⟨Z265,(R (R Z4242 u60 60) u124 124),Z265,Z265⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨Z2210,Z6164,Z2210,Z2210⟩,⟨(R u113 Z2928 113),(R (R Z7544 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u84 Z1450 84),Z5576,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2333 45),Z6438,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3209⟩,⟨⟨(R u80 Z806 80),Z4718,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1594 93),Z5707,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R (R Z6740 u40 40) u104 104),Z2522,Z2522⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3850,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5230,Z1140,Z1140⟩,⟨Z1990,Z5939,Z1990,Z1990⟩,⟨Z2775,Z7241,Z2775,Z2775⟩⟩,⟨⟨Z298,(R (R Z4359 u60 60) u124 124),Z298,Z298⟩,⟨Z1353,(R (R Z5470 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2231,Z6220,Z2231,Z2231⟩,⟨Z2992,(R (R Z7697 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z559 u76 76),Z4576,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),Z5607,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),(R Z6534 u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6810 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3889,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z5262,Z1190,Z1190⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,Z7328,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4412 u60 60) u124 124),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1381,Z5510,Z1381,Z1381⟩,⟨(R u12 Z2260 12),Z6272,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3038,(R (R (R Z7745 u40 40) u98 98) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4624 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z6576,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩,⟨⟨(R Z958 u20 20),Z5121,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,(R (R Z5771 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R (R Z6860 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z4175,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z5297,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2174,Z6102,Z2174,Z2174⟩,⟨(R u64 (R u24 Z2849 24) 64),Z7380,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u12 Z473 12),Z4471,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1406,(R (R Z5539 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7804 u40 40) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),Z4671,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5674,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z6622 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩,⟨⟨(R u84 Z1019 84),Z5150,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1833,(R (R Z5815 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u84 Z2664 84),(R (R Z7001 u40 40) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34470 ok34470)
