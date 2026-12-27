import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31877 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3260747) (lf 16376004724) (lf 548871)) (node (lf 131403384938639) (lf 138546787287107) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 918828887084204072) (lf 16040730827) (lf 16040730827)) (node (lf 130307900154029) (lf 2056368) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1116987273641295888) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 810742496564248620) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 10067443734) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 13087637548) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 8855211860285916020764) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1116991671688134708) (lf 6510321693) (lf 6510321693)) (node (lf 66528440295481) (lf 16375677044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120685952352403462) (lf 1080971124496269356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8265105227498765598796) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 9076626829067826954262) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3391835) (lf 8560262128882793775160) (lf 1597587)) (node (lf 1466419) (lf 1144050653250650179) (lf 1466419) (lf 1466419)) (node (lf 1071978771065127054) (lf 1135006070465789992) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298240007367613317292) (lf 16845946950) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 774704907278172292) (lf 112163272884240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558581) (lf 1144014369366392848) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 8855355984270085161004) (lf 53332287348809) (lf 53332287348809)) (node (lf 112434676557187077582258228) (lf 108863463424070) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1286299) (lf 13690830883) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 9150503880653881835548) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1008906378532159542) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933496) (lf 1098975075497836556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1400875) (lf 1116992774085738550) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 138550679928886) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1135043453861691476) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 7969822192339821985828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 9002983993249698086980) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 11543085072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 117653516124200) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 882782501905924108) (lf 16175194287) (lf 16175194287))) (node (node (lf 1225023080250851340) (lf 10469531676) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362543145) (lf 138546787287056) (lf 4362543145) (lf 4362543145)) (node (lf 15034163414) (lf 9371909855430677545006) (lf 15034163414) (lf 15034163414)) (node (lf 69827109511283) (lf 936856483760046148) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15101075613) (lf 16107724912) (lf 15101075613) (lf 15101075613)) (node (lf 8523341871) (lf 16107044904) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 918839882737614912) (lf 15101321425) (lf 15101321425)) (node (lf 114852565098911132447113276) (lf 107761669537806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 97318390292621) (lf 117653516124227) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 16912449608) (lf 1679563) (lf 1679563)) (node (lf 66527500509225) (lf 138001997955142) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 882802295128490022) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 127557845188696) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 100059182333968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1008923970718318632) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 96766956470292) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5704491029) (lf 918820090991370268) (lf 5704491029) (lf 5704491029)) (node (lf 1007677) (lf 10469670940) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 8265006135112823734324) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 1062963870396416080) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414891845003001860) (lf 138549404860456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575601) (lf 139649520484396) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 117653516222536) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 107762072190996) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8707709974640019669132) (lf 1080976073842098252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 131955757547606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 10403086356) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 1044936280431722552) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 8707746009480191049784) (lf 1138821)) (node (lf 8781505959783715651726) (lf 1080981571400237142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 810743593928343592) (lf 16040845521) (lf 16040845521)) (node (lf 139104396091597) (lf 12349300792) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 24740152582149) (lf 107212852920336) (lf 24740152582149) (lf 24740152582149)) (node (lf 135801968418983) (lf 918829986595848208) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 864785691287486508) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 1098968478159634468) (lf 16577880243) (lf 16577880243))) (node (node (lf 117659959222406) (lf 12080021539) (lf 117659959222406) (lf 117659959222406)) (node (lf 2056363) (lf 810733699665920028) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9150548929844295155764) (lf 8389369933) (lf 8389369933)) (node (lf 13872496542763149099064) (lf 792714907673067532) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 819750800901554310) (lf 1144009973803499566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125358017388738) (lf 131953475846196) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906676933) (lf 9371909871923351961676) (lf 15906676933) (lf 15906676933)) (node (lf 3391763) (lf 118757322850326) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 8781695115361749106744) (lf 4630618117)) (node (lf 12282405043) (lf 85764591550480) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 918834384642424872) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 14496784472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980775231620) (lf 117660831105040) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558569) (lf 5637734416) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901719) (lf 1144008871808499756) (lf 8120901719) (lf 8120901719)) (node (lf 139104664576181) (lf 129754184351852) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478020865789331144716) (lf 1335380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058221) (lf 1080949679992766492) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1135007169977679926) (lf 17114603743) (lf 17114603743)) (node (lf 1121530463204868280) (lf 8707691942095406694412) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15772000427) (lf 918839882200670272) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 12885590080) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 9372062999808240975958) (lf 16577847527) (lf 16577847527)) (node (lf 3227943) (lf 8707745998485074772004) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 130855037943876) (lf 4764852231)) (node (lf 134702591025331) (lf 12885426192) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 139646433034280) (lf 5704933395) (lf 5704933395)) (node (lf 17114718439) (lf 1062926487001071628) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 774704902311346204) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 1144046255204073488) (lf 106115288719541) (lf 106115288719541)) (node (lf 16644833497) (lf 9298276001523035996206) (lf 16644833497) (lf 16644833497)) (node (lf 66528440148023) (lf 1071964472581406788) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15033958556) (lf 16644595832) (lf 15033958556) (lf 15033958556)) (node (lf 12819292335) (lf 95669054717996) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 1080969471202066496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703804) (lf 7674521155976508391444) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 130303739125901) (lf 131954482479176) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 123158993305676) (lf 1663115) (lf 1663115)) (node (lf 136905372803301) (lf 118757658787928) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522869) (lf 11812519974) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9195012228) (lf 3219847) (lf 134155988795496) (lf 9195012228)) (node (lf 1499191) (lf 5637472272) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1117015860944044072) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 936830095480979476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339626117) (lf 107212853379100) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 136349911810076) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 98961684234292) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 13959757904) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692565637) (lf 810742495423397932) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 11677532206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 139646433132616) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 9076897043945958047764) (lf 3293443) (lf 3293443))) (node (node (lf 11142328850567594852390) (lf 1135019269370642508) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 131956428636256) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 882787994900324374) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227973) (lf 1062957276011003972) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 7969885253729721565240) (lf 1138823)) (node (lf 132503030849709) (lf 1117024659922944112) (lf 132503030849709) (lf 132503030849709)) (node (lf 13624729743) (lf 864790088797028392) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 94562496643088) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 98960878764048) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 8855301941074556616748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727597867123) (lf 882796795557085222) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5973155861) (lf 12214362166) (lf 5973155861) (lf 5973155861)) (node (lf 4362575901) (lf 864776895194464284) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 9150593965840568942644) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456473) (lf 792723703766220812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9150666036628746534988) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 134150485868566) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 130854232637496) (lf 10000343173)) (node (lf 16308953267) (lf 85766739034128) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418129) (lf 105557948629032) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 15570526312) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215980696489771014) (lf 131954482479120) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 66524279136297) (lf 139646433034256) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865737) (lf 9298167914032467279916) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664461493) (lf 891813890416492600) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663780156267462668) (lf 14362001475) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 12080021544) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 9372026953419035902006) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 108861046964236) (lf 2089211) (lf 2089211))) (node (node (lf 1417261) (lf 1080969471201927232) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 138551351017536) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 91269868093478) (lf 16577781927) (lf 16577781927)) (node (lf 3457321) (lf 114360215797796) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 118760544075846) (lf 10134560903)) (node (lf 103916265447589) (lf 14362001424) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1117004865827602472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372026984762366017710) (lf 828740405889007630) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 10469310492) (lf 105565532897460) (lf 105565532897460)) (node (lf 778323) (lf 819754093060210740) (lf 778323) (lf 778323)) (node (lf 136905775538391) (lf 936857583271673926) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 11543314476) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 9150593972437638709312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 8707601874500905631764) (lf 2089087) (lf 2089087))) (node (node (lf 130304812916909) (lf 138551552344136) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 2056328) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391803) (lf 108862791794726) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3441021) (lf 135256305746036) (lf 1006739467)) (node (lf 65424767508503) (lf 138546786926608) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 1135043453861691432) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507057660081) (lf 9933226004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 98966046916740) (lf 1116999920441557020) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548467) (lf 810733698323644444) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1135006070465953844) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 1108004264716714072) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026915284114751620) (lf 94568939323436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1117015860944044104) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 792724803948953622) (lf 3449251) (lf 3449251))) (node (node (lf 97318524510351) (lf 117660831105108) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 136355548954736) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 747687708499165220) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211591) (lf 972891880533196880) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 8560226100085774745656) (lf 1204363)) (node (lf 131953275027628) (lf 1135039055815114819) (lf 131953275027628) (lf 131953275027628)) (node (lf 1071978771065159878) (lf 963869282075574312) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368016167084) (lf 16845930564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293049477) (lf 105557613084688) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 864791188308672528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1080958476085690412) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867061) (lf 1098969577671262246) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153937533927446) (lf 13087801408) (lf 153937533927446) (lf 153937533927446)) (node (lf 8389107765) (lf 963856087936204828) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 8855301946572114755638) (lf 16980353181) (lf 16980353181)) (node (lf 136905641238713) (lf 792724803277864972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57728185999397) (lf 864791194952532022) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503909063) (lf 117659958689846) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 1135024762163740756) (lf 7986864231) (lf 7986864231)) (node (lf 3440925) (lf 1044931881579905060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 108864805060676) (lf 11074117765)) (node (lf 31339638464533) (lf 1116978477548142608) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 1080969471201902632) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 666609719791747084) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 138551552344080) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023605) (lf 1135019264605519888) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288969) (lf 1080959575597318190) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498612) (lf 1098979473275912248) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12684861581) (lf 15033983072) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 13690830888) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 105558754000960) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 135249326424076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11068532857727317475340) (lf 112163272884296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12101532530700077023300) (lf 14362001480) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66528037642343) (lf 138001058431032) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 129753378816036) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 118761215164496) (lf 11208351879)) (node (lf 103915996881045) (lf 16912449552) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 131948912214056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 9530572814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946329107) (lf 878307490923020316) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261812) (lf 100066027552796) (lf 136352328261812) (lf 136352328261812)) (node (lf 104576584825608356753915930) (lf 9297978767246163886132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672183) (lf 1098987169857306694) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 98966985670696) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 123156845821996) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 112155823800392) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 7305739396888977145876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6936768500368374268044) (lf 112163272949836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 16643981396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 698140415546802196) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 130853024677926) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 94562832187408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 9371729710346070769708) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919390896) (lf 936831194992607254) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691175955) (lf 1144021518205829148) (lf 3691175955) (lf 3691175955)) (node (lf 1564851) (lf 1008892084880736284) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8265060178308352278580) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 1108013060809736296) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724216359) (lf 918841537910636588) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 139649654702126) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 963882476215369804) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 1107982275423682582) (lf 3383707) (lf 3383707))) (node (node (lf 105015240155279) (lf 131954482479188) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 139654620758136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 101166881374235) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424585) (lf 14496956504) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 548883) (lf 3391821) (lf 16510222454) (lf 548883)) (node (lf 7010555477762724118670) (lf 138551552344148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 963864884028997672) (lf 14966988999) (lf 14966988999)) (node (lf 139104396091621) (lf 1130512370469748792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 135802102669479) (lf 1135001672419213328) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 8264952087519248678956) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 747687707224096804) (lf 16443662547) (lf 16443662547))) (node (node (lf 100065692762246) (lf 11678277678) (lf 100065692762246) (lf 100065692762246)) (node (lf 1466523) (lf 9150359765465805717532) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1135006070466052148) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 16509894774) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100617059360903) (lf 1135001675037114412) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 12080283700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 8855401037858544992332) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 101165136543766) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 9076770962947600744504) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 1144052852273938499) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 1144013269854748712) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 13959299099) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 10939432976) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772813353) (lf 105557948629008) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 9150503889449974857772) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434676557187076642734132) (lf 114361021562960) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1269907) (lf 13691543628) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 9298077833243826683932) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1135007169977581622) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521802424) (lf 11812306956) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3154485291) (lf 1116992771199623222) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 139650191573046) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 8855446079352376918102) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 9002839860469435924516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3244397) (lf 118760409858116) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 11677319184) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430988) (lf 123151745351720) (lf 131956429430988) (lf 131956429430988)) (node (lf 17114718443) (lf 936825697434468364) (lf 17114718443) (lf 17114718443))) (node (node (lf 149538950225934) (lf 13087506460) (lf 149538950225934) (lf 149538950225934)) (node (lf 66524816023593) (lf 1135024762163740688) (lf 66524816023593) (lf 66524816023593)) (node (lf 136354476007638) (lf 9150593962542034059310) (lf 136354476007638) (lf 136354476007638)) (node (lf 69827109511255) (lf 972885280779075652) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1573020) (lf 16643981347) (lf 1573020) (lf 1573020)) (node (lf 12953575607) (lf 16643981352) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 8265060184905422045248) (lf 15101305049) (lf 15101305049)) (node (lf 139104664527069) (lf 129751902421006) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 130304007577771) (lf 117660831105096) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 17046683720) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 114359612276816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391797) (lf 1044931881714122790) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 129756868477016) (lf 7305658333200028598407)) (node (lf 9002839869819446395028) (lf 105557411561488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1080981565829988392) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792527921232) (lf 828743704423890964) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5704687637) (lf 918841536836894748) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 117658213859356) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 8855301945472603127860) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 1071971069651173456) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044026257412) (lf 138546787147816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 98967723868206) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 123151745450056) (lf 1892515) (lf 1892515)) (node (lf 1148555359906676926) (lf 114359142055956) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8707709976289488437388) (lf 1117004868713644108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 136353804124246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 9933119508) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 1062950678941237304) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 9002893914660080746552) (lf 1204357)) (node (lf 8781505959783715618958) (lf 1117010368419266646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 1116988373152940072) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091565) (lf 16845832248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 1335312) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418967) (lf 1135002771930857488) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 7527136367765052981292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 11006967844) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825393685) (lf 12080930868) (lf 3825393685) (lf 3825393685)) (node (lf 9224227824150015983770) (lf 7527082315773431414812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 9298122882434240004148) (lf 6241755165) (lf 6241755165)) (node (lf 136905775554793) (lf 6789068428839538032652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035927981531652258) (lf 98966985834548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112163408068740) (lf 136351522422836) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906676901) (lf 8855446073854818779212) (lf 15906676901) (lf 15906676901)) (node (lf 3326231) (lf 127553416003606) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 127555697705016) (lf 4630683653)) (node (lf 12148170899) (lf 774704900767711248) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 963870381587218472) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438324271) (lf 14496522328) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828892453707908) (lf 123151745310736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362543159) (lf 131948912115728) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 8265105209906579554348) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028069) (lf 134152230862964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164980977407000588) (lf 688195) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 9371909845535072895004) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 8855446061760190873654) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 101164465455116) (lf 1024123) (lf 1024123))) (node (node (lf 11745452171) (lf 918841539252813888) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 85222218596374) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 107763145932836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 134153572876356) (lf 2617434119)) (node (lf 99517816152213) (lf 589840) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 112155823800360) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773452463) (lf 9396355084) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 1135043453861691408) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 9372062977818008420398) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1098986070345678916) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 98967589650476) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 8855401031261475225664) (lf 942181) (lf 942181)) (node (lf 1139548161054572732) (lf 9002686729286012026900) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103915728511141) (lf 136347495497795) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 127553751810152) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 101166210285606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9195012228) (lf 3375485) (lf 135255500439656) (lf 9195012228)) (node (lf 65424767508531) (lf 123151745089552) (lf 65424767508531) (lf 65424767508531)) (node (lf 103366625961301253300994070) (lf 1135030259721961512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074417) (lf 972858892500008980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810733704834072708) (lf 1008892084880957468) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 138548935098396) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 963869282075738164) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 1044953869933412440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229436549) (lf 819749701120606252) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 112161863598126) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1008923970718318664) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 134150351650836) (lf 3318163) (lf 3318163))) (node (node (lf 11142328842320922066958) (lf 1144026463994478659) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871693) (lf 136354475212896) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 1044920335768289302) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 13154779204) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 9002902921859335503928) (lf 1204359)) (node (lf 132504104607919) (lf 1117024657037197379) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966907023) (lf 98960878764072) (lf 14966907023) (lf 14966907023)) (node (lf 130307497500845) (lf 13153894427) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049483) (lf 107213926793232) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010591510958326464662) (lf 98961684070416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 918828887084433452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329415253) (lf 936839991085629478) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 153935386165268) (lf 13087719478) (lf 153935386165268) (lf 153935386165268)) (node (lf 8389140541) (lf 864776895999770652) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 9298167918430513791028) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456441) (lf 6789140486433576091660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31338833174565) (lf 1008913530995081268) (lf 31338833174565) (lf 31338833174565)) (node (lf 56630687899719) (lf 12214403126) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041038983332) (lf 1008923970718318676) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522841) (lf 792724804888477732) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 134152767569976) (lf 11074084997)) (node (lf 16308920467) (lf 918820090991050768) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 918839882200645672) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 16846258284) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 136347495456784) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8120639543) (lf 112155823800336) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 819750794525327406) (lf 5973385289) (lf 5973385289)) (node (lf 1135043461982863588) (lf 936849886690279480) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312397) (lf 14362894422) (lf 10537312397) (lf 10537312397)) (node (lf 16980091037) (lf 12214255656) (lf 16980091037) (lf 16980091037)) (node (lf 12986944728738600517712) (lf 9372062982216054931510) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056435) (lf 114358605185036) (lf 2056435) (lf 2056435))) (node (node (lf 59926403915789) (lf 1116998268757762112) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 139650862661696) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 11812429960) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 8707836070477622345764) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 127556637229126) (lf 11208302727)) (node (lf 101716973625493) (lf 15033171984) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 1144026463994478632) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 882783601417551886) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 819740898585133084) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780468) (lf 94568469331996) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778315) (lf 8264961099116549947444) (lf 778315) (lf 778315)) (node (lf 136905775538359) (lf 972886380290703430) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 112161729380396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 9298167925027583557696) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529086) (lf 9002758786880050085908) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 130304007577741) (lf 139646433034307) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 14362001492) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549880550) (lf 882790748511567884) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506491) (lf 118758396592166) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 139646432772112) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 1144050653250650152) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 828744803935518742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810733704834072708) (lf 1134992876326379548) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548459) (lf 864776894657396764) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1144013269854912564) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968232630) (lf 14496628824) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1026919682161262724) (lf 94562832375852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 131953073193006) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1135039055815114824) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 91269531746326) (lf 3482023) (lf 3482023))) (node (node (lf 105015240155303) (lf 123151745450051) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 138554572243056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 96768029392923) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 13960085584) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 8707800052675719594040) (lf 1335435)) (node (lf 1080969475564880044) (lf 1135039060579942512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999913480043151502) (lf 1008905279020367912) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8855504637150434525356) (lf 972886377069330459) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479093893) (lf 10939334672) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 100061195714576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1135001672419442732) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305913909) (lf 11141185574) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153937533927444) (lf 1335368) (lf 153937533927444) (lf 153937533927444)) (node (lf 4094009373) (lf 1080949679992668188) (lf 4094009373) (lf 4094009373)) (node (lf 1135030266232406172) (lf 9150449851752004452406) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 136905641107641) (lf 8707610877302113878028) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1333096278779019300) (lf 918834390481076278) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14430036103) (lf 123157516910646) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 1117015860944044116) (lf 7449927751) (lf 7449927751)) (node (lf 3473693) (lf 11812503588) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 8707800059272789360708) (lf 13221601413)) (node (lf 64325255864357) (lf 1134992876326060048) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 1116998268757737512) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058031) (lf 738667313829806092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95667109314694) (lf 139646432993296) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825639465) (lf 1144026463994478608) (lf 3825639465) (lf 3825639465)) (node (lf 8120967257) (lf 1135002771931070510) (lf 8120967257) (lf 8120967257)) (node (lf 1135041812513980596) (lf 1107986672530669624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14832345229) (lf 16107044899) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 688168) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 963875879145504832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347516) (lf 90169483231246) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11068532865973856059404) (lf 5637734467) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101532535098593321028) (lf 15033172040) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642313) (lf 107762542510148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 130852890460196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3277175) (lf 127557308317776) (lf 13355835527)) (node (lf 134702322458773) (lf 17046683664) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 136347495596072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 675621317093015572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704425491) (lf 89620667236380) (lf 5704425491) (lf 5704425491)) (node (lf 516157) (lf 105563585773596) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 864790089333997620) (lf 1827037) (lf 1827037)) (node (lf 136905775440087) (lf 13288669254) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29140078370853) (lf 100066497314856) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 131952938975276) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 963882476215304264) (lf 1876131) (lf 1876131)) (node (lf 140204310388927) (lf 9002839851673342902292) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8707709976289488486564) (lf 963882483530252364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 16912449620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 747682760227078164) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 134151559610406) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 918828887084204048) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 7084360466799689891884) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367650955440) (lf 972859992011636758) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5838921751) (lf 1335336) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 1080949679992406044) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 8855355988668131672116) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 15570370664) (lf 2039929) (lf 2039929))) (node (node (lf 56628540153895) (lf 94568939421740) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613893) (lf 100067638165556) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1080976068271833164) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 11812388886) (lf 3162383) (lf 3162383))) (node (node (lf 131404458762415) (lf 136347495596099) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 139654889193596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 101166881923128) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457353) (lf 15570698344) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 7674728341350577111096) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 139646433132611) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1008900880973791272) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823949) (lf 972878684984377400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740152582155) (lf 89620666875920) (lf 24740152582155) (lf 24740152582155)) (node (lf 135802102669463) (lf 1144008871808172048) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 9297969755648862617644) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662515) (lf 96768030212132) (lf 16443662515) (lf 16443662515))) (node (node (lf 117657878806662) (lf 11677491246) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056371) (lf 9371720694350722990108) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 8265105214304626065460) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466033208) (lf 5534689831825006821388) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 127005875364007) (lf 1135014320024813612) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 117659824472116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 9150548943038434689100) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 107762206408726) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 118759604551736) (lf 1409392645)) (node (lf 3691405331) (lf 1144052856904466556) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 864791188308672552) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 13959913552) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828891447050372) (lf 5637693456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825655861) (lf 1116998268757737488) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 1008900880974118956) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028083) (lf 118759068074072) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 13690830915) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 963856087936303132) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1144014369366540342) (lf 15101321431) (lf 15101321431)) (node (lf 9187586568371679461560) (lf 7231952416195958210572) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11745468587) (lf 1144014371850010678) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 12885491776) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 9150593984532266614870) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 101166076067876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3211631) (lf 127556503011396) (lf 1543626759)) (node (lf 93091568025198314593222676) (lf 12080021520) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 131948912115752) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 972854494453497868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 149538950225932) (lf 89620666974236) (lf 149538950225932) (lf 149538950225932)) (node (lf 8120705081) (lf 1135030259721961488) (lf 8120705081) (lf 8120705081)) (node (lf 16644776150) (lf 9371954891426951331886) (lf 16644776150) (lf 16644776150)) (node (lf 69827109511223) (lf 1044942874817134660) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1835164) (lf 16644333688) (lf 1835164) (lf 1835164)) (node (lf 12953575599) (lf 16912449576) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 8855355995265201438784) (lf 15101305041) (lf 15101305041)) (node (lf 139104664527037) (lf 130851414065166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95119232770189) (lf 131952334995528) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 13690896460) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 138002669043792) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 1062946280223637542) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9195012228) (lf 3539321) (lf 130856380121176) (lf 9195012228)) (node (lf 9002857884217955877012) (lf 4832165904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1117010363385823272) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 882786899952435220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 89620667334684) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 123155772080156) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9150449850652492824628) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1098992667415445584) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 139648916504616) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559217) (lf 100067235512366) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 131948912214088) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 118757188632596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1433647) (lf 1117004870861127756) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 138552827412566) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 738675561106538518) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178821) (lf 1107986675215024184) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 107764488110136) (lf 1335429)) (node (lf 8781505959233624260750) (lf 1144031966183538774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1135002771930857512) (lf 16040730767) (lf 16040730767)) (node (lf 132507057627309) (lf 891820483057057819) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143965709) (lf 548880) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642742935) (lf 1144009971319816208) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 864785692092792876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 96768164429862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877333) (lf 12080144436) (lf 5972877333) (lf 5972877333)) (node (lf 4362575925) (lf 7896017197248293535772) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 9371909858729212428340) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554777) (lf 81373255860236) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1035923583015338118) (lf 918833290969448500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 138550545711156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 9150593979034708475980) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 129752439291926) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 8781713129760258621496) (lf 4630814725)) (node (lf 16308936883) (lf 783712100156669968) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 1008906378532012072) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 16846094424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 123158389325840) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 136347495497744) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 9150548925446248644652) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028021) (lf 1441928) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020038606868) (lf 1597524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091061) (lf 11543085096) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 9150593966940080570422) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 7969876222341210996748) (lf 1040507) (lf 1040507))) (node (node (lf 15772016811) (lf 105564055699520) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 131954281152576) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 137998776729622) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 9002902910864219226148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 8560226107782356140102) (lf 4765048839)) (node (lf 134702322573477) (lf 13690830864) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 963882476215304232) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 738668413341433870) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 810737553593761820) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1144050653250650128) (lf 136902151184567) (lf 136902151184567)) (node (lf 761939) (lf 9372080992216517935150) (lf 761939) (lf 761939)) (node (lf 113038991888536552793096246) (lf 1107993269600436292) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 100067101294636) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 9298122889031309770816) (lf 843843) (lf 843843)) (node (lf 1139548160517701820) (lf 82473304375316) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 97318390243469) (lf 136352529055816) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 136353133035596) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465828) (lf 138004279656552) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 107763280150566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122438) (lf 3391869) (lf 134156257230956) (lf 1122438)) (node (lf 31339772698647) (lf 131948911853584) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1117024657037197352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 1044916486538067988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85771907383428) (lf 1080949679992627228) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558540946620442) (lf 139648446742556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1008905279020531764) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 1062968268442927192) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 810742502000967812) (lf 819749694678155308) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 11677630510) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1135024762163740744) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 792723704437309462) (lf 3326211) (lf 3326211))) (node (node (lf 11142328850567594852366) (lf 1144026468625399884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 138553498501216) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 10066550806) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293509) (lf 1062958375522631750) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 9076689898154307928120) (lf 1335431)) (node (lf 132504104607917) (lf 1117024662070427760) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040648847) (lf 918833285130780712) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 13154607172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093899) (lf 98966985670672) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651925158) (lf 1116991671687872528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 963864884029227052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415221) (lf 972868788104658982) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533648916) (lf 12886237248) (lf 153937533648916) (lf 153937533648916)) (node (lf 4094074925) (lf 918820090991411228) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 864791188845625398) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 8707601870102859120652) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112241189) (lf 1080962877555081268) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 112162400469046) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 1080981565829988436) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 91270471270436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 135252279214136) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 85767544340496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 105558753935400) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 16375832692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997189164187654) (lf 138549404860432) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 35737953542185) (lf 1080976068271767568) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 8264961095818015064110) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618513076) (lf 972878683709308984) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12684861589) (lf 15033720928) (lf 12684861589) (lf 12684861589)) (node (lf 1564735) (lf 12885426216) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 9372080996614564446262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056427) (lf 8707908114877520871436) (lf 2056427) (lf 2056427))) (node (node (lf 11068316684945203691532) (lf 1135012667535679552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754527527676485877828) (lf 13690830920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 16845766792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 118758262374436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 129755660517446) (lf 13355786375)) (node (lf 134702591025317) (lf 16107044880) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 117653516222504) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 972855593965125646) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475188) (lf 95667980976156) (lf 136351858475188) (lf 136351858475188)) (node (lf 778267) (lf 8855256909476329340980) (lf 778267) (lf 778267)) (node (lf 140204444672231) (lf 1044943974328762438) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1400995) (lf 17047249022) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 11543412780) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 9298239982621621616704) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 828759098391986196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 130304812884133) (lf 139651063988296) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 15033172052) (lf 59928820162573) (lf 59928820162573)) (node (lf 136355549880548) (lf 1130511268005314572) (lf 136355549880548) (lf 136355549880548)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258007) (lf 783720896249823248) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881991) (lf 1144052852273938472) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 882787999464062998) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966516703364) (lf 1135014318951071772) (lf 98966516703364) (lf 98966516703364)) (node (lf 1548443) (lf 918820090991149084) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 918833285667848244) (lf 1663131) (lf 1663131)) (node (lf 9150697582724241866934) (lf 1062977064535949416) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113556504708) (lf 107213927022636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 136351119769646) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1144046255204073544) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 828759098526203926) (lf 3514795) (lf 3514795))) (node (node (lf 97318524477583) (lf 123158389325908) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 139654083887216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 11141341222) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375433) (lf 1062968271127281752) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 8781587028970692018232) (lf 1597579)) (node (lf 131954281685166) (lf 1144046255204073539) (lf 131954281685166) (lf 131954281685166)) (node (lf 1071971074081079438) (lf 1080962874132037672) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007368015970476) (lf 1130533262130511942) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835717) (lf 4832387088) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 1116992771199516688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1144008871808401452) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329300565) (lf 101166882029624) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 237595) (lf 589891) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 918820091528314908) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9298023804341949300790) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 828759097855115276) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1333122668064743462) (lf 1008913531129298998) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 15503777927) (lf 131953610063926) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 1135030259721961556) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 7231952429390097743908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 114362363281476) (lf 11074183301)) (node (lf 64324987297813) (lf 1144000075715018768) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 112155286896680) (lf 16174948557) (lf 16174948557)) (node (lf 17114734831) (lf 96766419599372) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898509) (lf 139651063988240) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279119913) (lf 131948912214032) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 1144009971320029230) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982748852) (lf 12349145144) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 103914386137229) (lf 16107462768) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 14362001448) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 1080969471201968192) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050675216444) (lf 11812323342) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11068532865973856010252) (lf 13086916680) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 16107044936) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 138001863737412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 134151425392676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3342711) (lf 129756331606096) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 94560953106448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 138546787287080) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792662171752) (lf 738671711876317204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1946329093) (lf 85766739353628) (lf 1946329093) (lf 1946329093)) (node (lf 499755) (lf 10469572636) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 7527136372163099492404) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 972891877848842320) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 24741763391493) (lf 10939334696) (lf 24741763391493) (lf 24741763391493)) (node (lf 175926223011896) (lf 136350985551916) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 1080976068271767624) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678942) (lf 101165002326036) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8707655931444491223180) (lf 1008918473160097859) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 17046683732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 882786895388696596) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 882806693846089784) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 94563637493776) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 810742495758942252) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085497268139327664) (lf 1044917586049695766) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10256777044238822162438) (lf 11544059948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 6420241642551826022428) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1008905279020630068) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393833) (lf 15838806124) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811084653856798556166) (lf 94563637682220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 105565196386356) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1117004865827668044) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 7305739397988488773654) (lf 3244303) (lf 3244303))) (node (node (lf 131403519221903) (lf 136352529055828) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 864785690750451752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 138002669371472) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490121) (lf 15839133804) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1106053) (lf 3457357) (lf 7969876246530466807864) (lf 1106053)) (node (lf 8781442908838841073806) (lf 139651063988308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1080958476085461032) (lf 14027382927) (lf 14027382927)) (node (lf 132507057823917) (lf 1130522266074546232) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957888523) (lf 85766403489808) (lf 24740957888523) (lf 24740957888523)) (node (lf 100617327796375) (lf 95662343831568) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 8264961094718503436332) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880275) (lf 828752500516913188) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959222418) (lf 13087653934) (lf 117659959222418) (lf 117659959222418)) (node (lf 1400987) (lf 7084360458003596869660) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 8855401024664405458996) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543862660726840) (lf 6051198665889813790732) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 127005875298439) (lf 878307492130979886) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840311429) (lf 123157382692916) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 9298122895628379537484) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 114359276273686) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 8707908139066776682552) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 10469212176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 100060390408232) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897071) (lf 16846028880) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828892453707914) (lf 13086916624) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 66524279136309) (lf 112155286896656) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401673) (lf 1080958476085788716) (lf 5973401673) (lf 5973401673)) (node (lf 136905641320629) (lf 127555161096296) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1286173) (lf 13691805772) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 1008892084881096732) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1080963973643927606) (lf 1843423) (lf 1843423)) (node (lf 1121531562716496056) (lf 7674674273965792755724) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11611234443) (lf 105557948653632) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 112163071557696) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 9150666042126304673878) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 7969876235535350530084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 129755526299716) (lf 2617368583)) (node (lf 101716973740197) (lf 12214255632) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 138546787188776) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 1044912088491556876) (lf 16040943791) (lf 16040943791))) (node (node (lf 82814444134824463330082835) (lf 774708756574732316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120639529) (lf 1135039055815114768) (lf 8120639529) (lf 8120639529)) (node (lf 136354476007638) (lf 9298239972726016966702) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440279095) (lf 1062957273326649412) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1835200) (lf 16643981379) (lf 1835200) (lf 1835200)) (node (lf 17114341567) (lf 17046683688) (lf 17114341567) (lf 17114341567)) (node (lf 15101272273) (lf 9298077853035035983936) (lf 15101272273) (lf 15101272273)) (node (lf 1139548161054703836) (lf 7231799298206673846292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 130303739125925) (lf 131948912115779) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 117661435084876) (lf 1925323) (lf 1925323)) (node (lf 136905372803303) (lf 118756383326235) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473717) (lf 1107982276497424422) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9195012228) (lf 3187075) (lf 134154915053656) (lf 9195012228)) (node (lf 9002857885867424645268) (lf 112155286634512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1080987063388209192) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107185) (lf 891794099207192596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339626131) (lf 85767544659996) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 131951865233436) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 918833285130944564) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 1107999866670202960) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 810742501865848876) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 105564793733166) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 138546787287112) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 130851816718356) (lf 3187075) (lf 3187075))) (node (node (lf 61026049777679) (lf 1135019264605519939) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 139652339056726) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930661) (lf 1130504671606538262) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 12349472824) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 7674737348549831868472) (lf 1597573)) (node (lf 106114751783085) (lf 1135030262339436640) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040681671) (lf 819754091852234792) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 972885277557686299) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 1597456) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505322663) (lf 819754091852234768) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 8265006130714777223212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 828753600028540966) (lf 2007157) (lf 2007157))) (node (node (lf 5973155863) (lf 12215148598) (lf 5973155863) (lf 5973155863)) (node (lf 4362575917) (lf 8264952078723155656732) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 8855446060660679245876) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554745) (lf 7674521151578461880332) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1035927981061849222) (lf 98966985932852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125357547602052) (lf 139650057355316) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547813) (lf 9298167931624653324364) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 130851950936086) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 129754720993336) (lf 9463472261)) (node (lf 12282388627) (lf 810733698323546128) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 1080963973643681832) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 1130533264412213352) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 25839664226311) (lf 131948912074768) (lf 25839664226311) (lf 25839664226311)) (node (lf 3825655849) (lf 138546787188752) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 8855446056262632734764) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205941) (lf 882806691161735224) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606860) (lf 14362632278) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 11677319208) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 9371954895824997842998) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 107761535320076) (lf 2072827) (lf 2072827))) (node (node (lf 8633859947400709554314) (lf 105558753960000) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 136352327729216) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 90170356465700) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 108862657576996) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 114362497499206) (lf 9597689991)) (node (lf 134702322573461) (lf 688144) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1080976068271767592) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 96766553817102) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 810733699330375708) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 1144052852273938448) (lf 136902151184565) (lf 136902151184565)) (node (lf 761931) (lf 7084369478396991160372) (lf 761931) (lf 761931)) (node (lf 140204444672243) (lf 13154451524) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 1144019871287656622) (lf 105564659515436) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 942147) (lf 8855446067257749012544) (lf 942147) (lf 942147)) (node (lf 9335178535360133824700) (lf 6789140490831622602772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 130304007577765) (lf 138546787188803) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 138552156323916) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033582820) (lf 1269896) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359035) (lf 9002902911963730853926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122436) (lf 3416479) (lf 135255903092846) (lf 1122436)) (node (lf 65424767508519) (lf 136347495235600) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 1135039055815114792) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856689) (lf 1098959682066612244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 98966516703378) (lf 1116978477548462108) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564861) (lf 774704900767809564) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1080962874132201524) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 1071975467697684568) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026919682631049378) (lf 864785690951942188) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1144031961552699464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 90170020102166) (lf 3416479) (lf 3416479))) (node (node (lf 97318524510375) (lf 117653516222531) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 139653010145376) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429613) (lf 10403102742) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162439) (lf 1098987172541661254) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 108863999754296) (lf 1597575)) (node (lf 105564995961004) (lf 1135039058432458864) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845455) (lf 98961684070440) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368016167116) (lf 13154345028) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835723) (lf 98960543219728) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925142) (lf 1135006070465789968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1008900880974020652) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 1044926382142717990) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261056277933637652) (lf 12885450816) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074909) (lf 85767544700956) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 7527136373262611120182) (lf 14832738461) (lf 14832738461)) (node (lf 136905641238745) (lf 90169349013516) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57728185999399) (lf 1135006073083625524) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 12214501430) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1117010363385823316) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 828759099465728036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 7674737355146901635140) (lf 10000375941)) (node (lf 1482805) (lf 1080949679992307728) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 1008911876090232872) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735783) (lf 16846323828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222795) (lf 138546787147792) (lf 11745222795) (lf 11745222795)) (node (lf 4362543157) (lf 1117004865827602448) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769417) (lf 95663149350958) (lf 66526963769417) (lf 66526963769417)) (node (lf 1135043461982863540) (lf 1044936277747367992) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14832345237) (lf 15033172035) (lf 14832345237) (lf 14832345237)) (node (lf 4362592311) (lf 589864) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 918839882200711232) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701))) (node (node (lf 11068532865973856059428) (lf 112155286896707) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101460473106039095364) (lf 688200) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1908841) (lf 101165472743480) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 127554355527716) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134610055) (lf 3211639) (lf 134153707094086) (lf 10134610055)) (node (lf 134702591025301) (lf 16643981328) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 123151745450024) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 1044913188003184654) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 864776894858919964) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 98966515908636) (lf 136352328261814) (lf 136352328261814)) (node (lf 680011) (lf 9150404814656219037748) (lf 680011) (lf 680011)) (node (lf 140204444672215) (lf 1062958372838277190) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1466531) (lf 94568939094056) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9372081002112122585152) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 1098975076034707476) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 130303739076749) (lf 112155823800387) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 16107044948) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 10403020812) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 129753513033766) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 810742494416699408) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 9150368781461153497132) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 891795198718820374) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 1144000075715338268) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 85767544438812) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 7896125296833490157620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957162926262) (lf 1099005861554978920) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1368103) (lf 918828887084392492) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 138550143057966) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1144052852273938504) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 882802294054748182) (lf 3547567) (lf 3547567))) (node (node (lf 131403519221927) (lf 131948912214083) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 138555109113976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 16845684774) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408201) (lf 1098997068146311256) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 114361557975096) (lf 1335443)) (node (lf 131954281685164) (lf 1135043453861691459) (lf 131954281685164) (lf 131954281685164)) (node (lf 1071978771065159822) (lf 1116991671687872552) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298226494919463764140) (lf 13288824902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552966797) (lf 13086818320) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 1135007169977434128) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 8265060173910305767468) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 107763951796292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 1597512) (lf 221203) (lf 221203)) (node (lf 8389107741) (lf 7896125283639350624284) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 963870381587365942) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933528) (lf 882802293383659532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1333122668064743460) (lf 1080963973643788342) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1035945575395639430) (lf 136351656640566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 1135039055815114836) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 7305739405685070168100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 8707836088069808390212) (lf 13221666949)) (node (lf 93089501971846011145191444) (lf 327696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 5637734440) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735727) (lf 828739306377379852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 149534722342924) (lf 10940022812) (lf 149534722342924) (lf 149534722342924)) (node (lf 8120639541) (lf 136347495596048) (lf 8120639541) (lf 8120639541)) (node (lf 136904298930391) (lf 1135002771931168814) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 891820487486259268) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 16107044931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 15033172008) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 1135012667535720512) (lf 15101321433) (lf 15101321433)) (node (lf 14020088513050138345532) (lf 101164599672846) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97318390292645) (lf 117653516124195) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328511995280900106) (lf 16643981384) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129453998121) (lf 108862054137926) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 828759099599945766) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 134154378182736) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 95660598951952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 139646433132584) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662171728) (lf 747678911131074580) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3557007381) (lf 107212853280796) (lf 3557007381) (lf 3557007381)) (node (lf 499739) (lf 112160655638556) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 864790090139303988) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 1044949471886901328) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274378863047984037892) (lf 10939433000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 138550008840236) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 1144026463994478664) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678910) (lf 7969876226739257507860) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8707709976289488486540) (lf 1080976068271767619) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 123159664394326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 9932333076) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 972878686393663544) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091751) (lf 1080958476085461008) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 7527082324569524437036) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 1107967980832997398) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 11543273516) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 774704902646890524) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1080962874132299828) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 15973023854) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120682653817520134) (lf 1080958476085649452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 12080185396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 1135019264605585484) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 7969822184643240591382) (lf 3408145) (lf 3408145))) (node (node (lf 96218744414351) (lf 138549404860500) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415751) (lf 94562832187432) (lf 14027415751) (lf 14027415751)) (node (lf 139104127639725) (lf 1441947) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539273) (lf 15973351534) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p31877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45828dac32904c946ce29385488f171f543c551b18afe1764332861aa18f054c86351af8efa02ca8d6c6df053146ae36f8490a35300c403247f189da139c24547e78fce21a402687f0a34f00bc033417f84da05fa8d2c4ed0915466e1b9803b2335468e1e0841e8beb175c2fa51a18266028a8cfc133028543ee2d290faa33b07d487b519b87e20e328ccc47f09ed465e29584f6a32b14fc26343958b360e528c9c133006e028a8c8c1f1038601e40d7518f8d9e15ba8c6c68506150a3e144828f061520d61b3821c8fdb21a441a85508e8b185c30d87452241063e0a9818e8ed71dac3f6518b8b4a46262c185d0a28f095c35c47f18fe2451a1c7c583071d02a600c80a8a30f176430d438f86e60e3a8c2c1ad0615460e09e80f2871f00fc1c75181829a167c0bf517f90de209c29a45c38b861eb2840c007002e42028bec00722f7004c076517984ae03c28b9c007002645ca8bbc4e707e545d62b2865088ef11dc23984f6a2e704cc07651718aca1aca898c36b0af2114c1c1449386ea44c2248c49109ca124a8b7c6810b1a15ba41fc3732101170e3ea883f0b850a6e2d78055073d0a6614c82f9053545b62c087170ba145ae2c087190ba12166359822d0c391ea602a806a8efb1ea442c877ca1c315ac2af90e0a2d3002c0038102a2cf001c08251658ada157c0fa80590319099e36b86d9020d098e13382f104c5431e03090c6a2c714bc31e875ca19b0d3486651618b06172a084c02f00ca004405241078212004c083515f8db243e235ec151007205b235bc2c705823392310c3c10835187635e85570d6d155631085550c3945763958509011e44642f881bb22b721cc3dcc8510f7101ee210841900f602ea436c86d10de1ef28acc0730141455e1a48292a2ab032408250198aa615543284655a032407432a901aa2a7162485b5151819203c28a7c07301751bde03980a48de71bcc2af86f687c70d141f147cd84f221fc43187cca29b01cc051514b82aa069c0115149802a15ba8a3c59f072b0db41ca47a38f46214e4238852a28b08a41855143807e03b28a0c1530b5a15ba068c0d108e6114289fc527083544f602780aa952f44f454b8697152544f634c869b158121e643c887b101d44ee0d28202a273115c89bc8711027218c40951358c9e02ec20d513386e644c601a838ea25f16842e6512d85660b1468a512b829643040b1486186720d523b7c86d0ede209c29b47718ee22182894c4ff0e710e061b583808fdf219c3f7415f8296057a39dc72b0e75449e02880668e731cac39c511f8e66447a892c2490615448e1b58573075e0e02890c1c30615447e34184f68157069403c80ba814f029c00480aaa22b445429b511d8e6214b43758760a2370d1c39886cf0ec143b619c90eca2330c742f8873ea22f14e488ac359222720b441787de8e9b1cc41a385290ec216a419385110e9a176407744cf8a5244421f1c1a5041e08221eec3dd099e0f8a83fc5090bd241fa888c731068e1d8a887c5150e9903d61e387350a5e190c3b182fb0bbd03be397874b0e9a1a042c3856e80df03bc00580f480db01bc003806ca21b0144036510b807e0e2a884c7310d9e1d84272868ca20f14e43ab9105a0f62092881c11b220320a43c8c8630f2143fe1a68764a1fb160c1c450fb86ea438287cc34b0ebd43de0a985a7031943d603c81ff017543ce0a38513028543c6118830aa1df08a414a4b21964202ea876c31306b143ae01f80f0964300640824b0386ba2c840478b028ecb1cc43b2485586e60e3a3b5c76b10a943a61ff8403090213da873c59100820e32872c8230fd9438e08180190175438623d839ea1bf032c185407f824a01fa86ec1f303de0c2a580c08d011e2c0286dc5ab0b66081286cc50f078210ec1fa50d78b62063a86ac0cf0205434e06481028d6b159435a50d1834a0822867d0c30a714336398852f0c9e1d8a0c8c1530b660642421c85910851f2628783f48eef1ddc3e450cb8a220cb4864c72f0e99431e2d9818e903721ec40d50c58f2e209a3dac86f0f69430e83e8826903b20bc40e50c18fda208c3d250bf8a2a0fea85ec323215142ee3e288630f311d7e398875e907b1f9c434883ca1731a6418c873ca16f176430c50afa15e197a85ac7c510c621c22eac1a50409174e2e985530ba942ce6518874a16316a437850af90f221ec424484f8cbe1dce3b9884ea11f0c6c84750ada0f621aa850c317214142ae0aa8157061542a60d281de8f4f1e9c43387e4a14f0f1427b50a58e5e0cc430a874ea14716f433050838e56420a850c72b0a1a1a6439e509f815a1dcc3c180c0a13b1f643cbc86f0f2d1e1684283548eeb1dd43c2509b86260c3c64d50998fb21f0e43787c2a12f0ddc1bc84f6a12b1274223845aa127111c23650918bd606ea847c50d0bd61cfa846c22921170694194830aa1130474286812ca10f035c08b5085a0fa1f623bcc779103611b2659c339066e32ca841c50d0e7942062c6838e91071e8443387a69067220c1aa87e18eee1f823b3c767106615423ddc87b0f7541fe32f873f109641f6437886ca0f721ec43c507990f221ec3eb5077862204741ac808b0fbe04bc651c7750f3914f63cb886f0efd0d761ae8ca3011a2a021aec08b01222ada1adc35d05b60d6a29dc53d099614ea83ac2ab066e0d6a839c3c70831) (ReplayFast.packedGroup 6 0x4a5e02c8022a52b18a485752938bd21ce241cc43110714a4630590c8a51f21d44048532a51b017c86950afa15e1d5a945c80107bd4a2688f86b8a50f037c09650b5a16a090a942c30103b54a0e17d81daa503141434b873ca4ff1a5c841527d8e0a21fe3b8887e82630244098527b8d961d5293cc33f24e31b143aa43dd84461f3a098c37d026249c41ee5277a4e20f6a098c3150a0602440728130a4eb16842e752738ee221c2089d269022549c6401879a903b207444047fd8ffa21d2937c58f02dd49b643887710e1149ae439880307bd49a63cb878ea4cf00f40b6526581ee1afc14b4f378be23cda931c58502dd49862c185cea26300b40b090c12261470635c86b30452470292fc0cb04691f9e21887e6a4bb14a43b046698cd2173a90bc059242d496e2b286b8a4b300e40b847e78fce0e0292bc00702e549563428234a30700dc8c15253807a163c12d8172a4a300ec1c5524f835e0c2a926c34b0ec116462c8804110a9492e1ff924988ea11bc27b5247807e20fa209c41108254916129817282c308ec0b052438afa0e020b0c57b02c149062d285cea47f08a414b523d807605f291dc673043d48e62d292378e3a1742913c05d244d48d62d9818ca467014c8d352318b1e05ca917c22906920a5a916c4db091d48ae2c28170a45300cc89352278b4e16140c7818d02e61f4c0b852258b2205ca911c2fb03bd48862c88170a43f00cc0b6521d8a56468a90dc52b09150ff60d8821e87ef0fdc26f83fca43345741e084db0831485e100887aa42b1a942b7521383921774901521186860da23c4c5370f12209a907c22904b948362d8818c835b06b42b7520b89ca13b420f520986a2051a8d0c3c1079246828d9c14721e646ca903c4eb09ea106a902c55d0c2d480e03a81aea40312ec2528da6a3ff16842bf86650b9947f62bf85cca3f7074c33a51f98cd644ba8fbc3c107e547d61a5830aa3e714c40a251f18a221d1a847c531028d211e42391b282ff012c0bf40b1817a01c4058908ea3df1a1c22851ed8a1e0fca847c029211d47ae5dc91e981f62e4a8f3c2ef053947962c1838ca35f08a412f516f806a1ea203bc07701453e667cc8f96a2bb0f041fa514780a62c82891c58923ad446602a885083c70f1403f40b183c602c2871c051224e002c08250b98792107a2e2c5730b8942462d5839ea11f0f4c891507f8b120e323bec4e509da106a0bec58310a902ce059877d02f93e667cc81971f252c860fb887b8b5a0632423c4db108d21be03881e7235e0602431c5270c41216e2d9839e90a316941cf484789be106a3a2c5870e8920ee02e80ba90731cac83f4837863a4572417c05721c520b602b8b2090470c74848482186e645ba40fc71b228d205e39591188e9b1d34267412d823a04b23a0c72b0e81058e0a5816282c3052c0b0412f823a04ba098c11d026104a608e812882570474095437f86d60dfa1c2c36b070906060a6818082fb05340be47538e5a1d4a3acc72d0eb11d563968754901b1cac84747e38e5642e239ec72b0e790e5e1b683968e7f1cac39f47578e5a1d5a3cfc7e30f3d1e4e3f187928f0f1f8c3c34809905e20b2403c82f102d1ff641788088fab20bc3fe42278faa089a3b6c7d50ed9001641180048fe7208c3f9480390a2201a3fdc8510ff51ec642887b08f0721443c147f990c61fe23e2c8630f891ebe43187ae8f1321bc3c442ed90de0bb2063c86f018d2006437880289b321ec26c47cb90f61f2a3b4c8470ed11f46423885a8aa320ec2a847c1907215423dfc8370aa1136640f84d88f13208426c444b901a112a1dfc801077d0bb63e882ec844f1f0411347698f7e089a063c789018d00163b480048edb1db400243958aca1862024c0490729438602f90e0a30301348c0429b86ea0a6a068c37901a1458e3989162a21f1cbc887510b86e6442a87ec37321f943d602c90f481ab048c06a468d8e661a320d7c155035d1d76398875c8ec31cc43b047638e621d8a0c6c1530319062e0a9818a827f048409f417582a205d20b9c15102e505be0a8816e82e305440b8418982a606221c5c3730715177e39a85de8e971cbc3a547498e5e1d223a3c72f0e8d0e7e1ba839e846b055c11a445186f211420b6c15102d91d3e397874ea1070c7c841438d86e60e321c4c3730711435e02e90d6a1ff14bc87f51bd8b5e46f28c8c1552321467602c919ca23b0d2c88e419180c20642873c37321cd429628a90a4a3c70c0417d829483c71dec3f241dd83ba0bcc0f151e189be107a8efc0eb003202828eec5d90c2d476e0298064a33716248cd508d843a422c10f47d3869242323cec79d05da20bc3e947ad8faa1eb20bfc19702fd476613d830aa3af0f041fc51d5809e019a8e9c035224d41ce2ec9072a1af054c14890d6a3a313b424a428382a60a0c2d8818aa39f0f0420c51cd904e20464378810a39742741a951c9878e185a8e3c1d3043d471606684f6a38705340f3817c87070dac1c1417f829a165c0bf51918bba46428e0c32d061546fe05b8022a2ff45fc408519983920c2a87fc64f21fd12162429198a1f7017c87d4413882613da8dec37500be12241cf51078a42441a434c66b0b9d219e1a88142908321a44204421878213da20ec41d09ce10823bdc8670ef546ee01a80668f9f21ec3e782eca3730d9c10f51b78b4a)) (q (ReplayFast.packedGroup 6 0x18d631a863b0add4f0e1558352a52b0d0494a47e7886e1f9a883c72d220d4ede29393b68167011c05952df89f64b7a9a1c58d27854b061a092c0a2470f0489152eb8a2a4d0a15ec2bd25d54a1e2c19236a3430c5c943444b806e4682113c0570209047e1b8844a818f047c063414f829e089a3b4c14f0ed10efe1b783bea6ab0c6c9aa527b867e49ea9e3c527278d4ee629393b8a75f0cb49d753ab863e4eaa9d4c52f27514e9e28793a6a7a301548d35243805a490a945c505251549862d29260a5b70c7496d43ef8b160fba9cac24f27294e4e2c69392a4430104910530f864e4c3a995c5192655216e030885aa79f13f42168538a6ab142c9aa53cd8a160d5c84e9354a5330c7c286879720fa04b494c9082a7971414070831f025949ee291927aa7931b4c36e85f8a49b14a492653c7878210ec20f53c58a1e11042a453c387120b7628b82dca783141c99a53998a164e6223fc5af08fe0e7a9dfc5210a6d448e89183f4a77b147c2808536a7770b141ad53b98a1e10ec2a44273a0f61d5c3a984d504e61f3a9dbc43f276b107c26f8548a767129429d53b18a6e44143aa53af8d5a1d2294bc205041201cc94b528586524a1412f53ad86264a029d5c50d025d4ea632486d50eb94e9e1e0843b07f14e963cf88770e7d4e8e21f8548a743027c0a15397a72e107a9cfc03f25754e7630a910ea73710f48eb5399811a04ba9cbd14f00b610628c7c34d0c7e1d7a8c1c6d5231d0fbe01c81d702e904f61f483ef09ed02a601b813d0152460a9cac0cb24a94e4e01f838ca72303ec5cf4d6b897a12ec2548d6aa71b048c092938ca6c7017c9b143818afa00b41c0415f805a15f40af5149802e45221c0c3812182057a9c7c415040528be07180e1145d4e360a88039004515ce2b98380a19f433c39f538b80724e2a9c0c03d270136c60368dce9b5f36bc6d881931b6d4e2e2c581d702e14e26337857f270f169c2e753858cde15fc30d53838cde49062bf9240a703073c97d537f895a2ba29bec4f509d6049405d81fd0831300627a812109c6049405380a100760fca57acaf526d902ce0f3859d01652bd6600808b15e94dee2d7839ea6f3143418f873ea46b018491a53778f721f721aec35d14714dd60908142879f0f3c26c4dbb9b76372a9b9c12102894dc62bf85cea6df1b5c24540f3806203ca518caa71462024453c536d9452299c0488a5ca6d700d495d535d8d4a1a3235ac6b50c314c8617a84e326b936fe01e93209b7736fc1d28dbaa6d3024453a53678aca187a9b2c123024200f407651418bb245029b1c12308f604129b0c16503b14d7e30c935da6b21d2a9adc2cd02851fce2ae861e8f571eac3f98396992744ac1c04aff94f22bfc0468c92a6b3160438b85caa6af0dd42115355812204ba556c4ab095a2ab22fcc5f90c0a15ba9a9c3330a324cac86486a526954d462809286a69f1324248532184b64c829a6c37306ee0fca9a5c6030bee15ba9a4c6a90d6215ba9a3c52124e2441429b53458abe154c35c53438c120fea9a0c501266949c619f9270a67f0f0416e83f2a67b140499a90c50a6d4cee29d80c126731e1c41842dd8b1a491c42a81bd813604fa0dcc1bd05ba06e28e8c52b23a2108a99bc43d23454cd618d808b025d4cce1e083faa6630e84758532f875e3bea97ec2c725f94cb6924841aa6570ccc3a55329888e127c22d52d98a324b6242cc85904b94c9e18792dca64b159435d532380b61252990c58f02e94c7e295839b0845082e36b852d0ec1081e10582fb040d4c7636b9162a6371b5c87f531980b60e7a40bc4fd251e205a98bc60907e54c4e31f9312a62b14a4989c34d0ec54bae34c831d0bd61cec43888730f8a1ee4975435586aa41e683c8754a62302041ef530f8a224322986c5b103154c2e27f87e2a613068c41b40d5889e0352983c32721914c1602c8188a607431c20e5301a37a216c14a52cba59621c297fc5bd1ff54bf62de8708848b0c540ad82bd048901fe1e4807ea5f7162c0b8529981ae4a6292dc58724b6186a8bac55f22e94be6284873ea5ef4924262487f8e0a21fc3aa52f58f9e1ecc0db52f38a5e4442978cf9b1ffa05be2c5816ea5df1b643b052ed87be134c29952eb82b606dc1758240a5d318a43a952e7834621ac43987bb0f721dcc0f481b7032a1972972c7bb03d94b8e27d84ad0a654b862c7858b0e9d49c62909270a5bf12b422d52dd834606ea96dc5f10a121d0296cc33321914b5e2848816a5ab0c3c96887d906aa0b9417181bb04861f143db52d18f6a1f0c96852d38d3e4ac21cec39d08394b460dd82eb04854b3e356874aa30f161c8c352cd89a2116a965c81308b54b260c19156a58f181c2fd856ea54b148c95252c586761d5293fc87724fd4a2e18c869f0e79207640e846c90f342bc32f84d32516212a24ec447093a1b0c22d88790ea94aae28883310a520d2c86487610ec617fc95552af86624aba961c2b506a940862de9020a58318a43ab52bf8452098295ec4e707f14aee2c48854a5731e1439e52738a0a1c14939873ca56f421439f52b586624ace288874a8ffb1ff41ec52b1863242d439e52af8a224a42956c5ad03154aae2d480eea55341ec3ab52a78f3e2062432c7e110c94a963618754a5470764950c58b02e54a7e2de8662a53b178439f529b873215ba94cc68f04c1) (ReplayFast.packedGroup 6 0x53660709328a9af0d7ca5054d5871a439c01d81d8a9430ca4a5094d3868a083c1b450938652059484954d1856630b2a50d4a106520d1ca688368a2f746a4018917a9a5b0abc69654a1a942534610a86e30e5e0ca49ce8361028a048428c932b25b217fc0e98745049e04faa67c5ad0ca15286194836906861b8c0a2932b25b21ab430594a11735533629787630ec2190c37454cb8c924d22a64c3290d6218443a454c7a87a1942a5bc5a70b9952865f78b7117d218a459f826917d60ac481892ad296d39fe046812a8dc71b8c73f8345028d4ff618f93989cff1b8c73f8347028d422618f90889cff39fc0a353618b8e1c9a73fc6e306be1b8c1a1936103224ab4986930503124ff402e8343173647445f78e7f17bd525e22686d10d4e5062a07d2c7281e15ba9b0c6e306865282371c6e3028d39fe36580fb1cfd1b8e3719361041e0694a4b53618dc6083c9b086e2a9870e947685361834a080c05c81a51d5a0ca49b0549184520a4a75dcebb1ce609dc74746e38dc65244a618147298b0b249fe8eaca987051ca4886e305922cfc5cd93ff16e153060328eaca97f05e474654af90ee1d02a55c1c7061552a683d927aa923051c3719490a94f04fca45c4db09be108aa37c3292955393e7278e3d017a3a8a72bc3c1084534b61638d2c998751bc74d46e38dc60d9c0a346e3828e08543718153198608a459f948b052e16c40c6801700a6529a726ce4d1ca2066472b54a784520ca4a5494a70b9a52ae0b3858104bd529e1148329294e373ca1e54a984520ca46e7943d294e2fa45f585bd1df5529e11494a6a9171b8c6618229065201740c685612952051409094a51ba20c2c0df946b229551b6076825ca0df16c402c818c99871b8c91a8147042a4ab49868189260a01743af8b7117362fa45f791d10c522f7c365906e8dc752841148293167e52bca3686e32956330a371c329294208a40a38b3f295e08540a28121287a0a4ca36829529161cc4371830b037e506c3598581297b52cc75e548b97d22fac5f78629291552be114829505261b4c36f86dd045250ec194946d028a0484a1e9149020a52bc01093dca977013ca5d8064a25f173489785a30ebd52dea5b8fcb05622faa93fc31f21121e7c93f54bb801202eaa2ac62328a9528659f8b9b16e252dca5054b98c464bcaa5bc179173552d681594b39d36065c77d54b186824a92a57cdd12155044e18f8113211152b6125830aa8db0ca4028946d00c952ae1638ebca9530ca48ed946d82ca51b2a53d43b27b95296194816501d20972a51c17929430abc7e5549f82f20abc747549d84521b6414a549b8c461d8aa4cc02f03b1525e1948ead00a64d869b08064a92b43d4185549380ae02aaa48c32906d14a160b39284a91f4ab4986875ea91b014c0c75361a34e4d82a45c5bd058e40ac81885a10ca15226157945fa8be3af23c6c7cb0f19521e9f78876a90b114c806548382f23ab49fe8fc8a90301b4756547f8a464b02a3ec4b3023551ee8b49126a7ab181c9ea50938132076207cc0f701b7127c84940c781f2036c0635265a4ca04626cdc4bd0966366aa3cc34b286551c69569470a8ef01748e85475813e145c8eb5473a61a06440c4805d092151c60c89305083951be74581951df54f0e19b93c2a8db00c412e546b8456032412e54698456097aa33c3130e795196356932aa8c7182c9d74129810204a2a30d1cb0251517e9fe8fcaa8bb0204047813f0a2e363aa2dc3c10b220fea993d327061e1ed4a20439d8c9a008c8df839ca8b310c46c054578b761c22a2ac6bf0ec95096a129398a8a7425c0775451a3964e62a19c63d2865513e2979336a89b1824887544b86224e62a24c52f0c7a4e5aa23c41d218e0832a22c5912887137427683faa8831f641ac543f82ae4b92802c3d720094af626d92bca87b1cd40d4830aa8770ca40b386af04bd50e6295933684e709cc0f454378db25072411cbe910462d62a1ac5eb034606da600c09f180150ce2978762a37f02e48df508b824608ac84552738d2e12d493941bd81d206f2a18d0b3210550be993942d8f721e6aa15c05d031950a635982608f2b068c3ca93e8a84f039c0748022a84b42741ac542382ee43baa10c0fb022d507e0bc82a91f7d50762978760860f0c0417983070359506e18082f304bd4d5e1bb9356a83308b4346541784be0984a0ac03d02e1504e3b987dca82317ac64f5109845a1a9c884540f878e177a972c22b00451e569728794a74b0c7428693a527d14fde34b84b50e09300628b813e8dd31ba49fb47758eea1f7a1e2c205281608221e1c3c3078a06ba271c4e309ea30041fc41ada15606b4185540d807248aaa05c059031d502684e835aa80f1a3c39d5405845a0c2aa01c5570aa61bd29fdc32927f51a1e343856ea80314bc3ae53ff82f23f229fec053031101e603c81aea7f7076c9fcc2470615192e325856ea7ef1b8c2b753db8be24f6a9fac79727314fce311865ea7e30cbc04f81de906f0c4c96b883710ee0b949f7c7e106b14fb63ec93baa7d721dc3f093baa5f317a497c53e98a1a4cd29f3c80d0a1a42cc99a53e585820d6a9f1c56f27ba061414a47ed8d261fb29f0c5eb1ff94f7e0ee81e1034a08729eec6d30dba15ba9edc08f03754f6631986390add4f5e295841ea7ab0ca41088167034a076a9e9c08f0189))) (q (q (ReplayFast.packedGroup 6 0x42ec12146e390ea328c8d046a38016004c03246a18a1a0c7ca5793aa8c97006c00680a28c8b00e401b825c8a971b6c1cc85b484571a8c2a586a082ef191432540b18162051a074c21f1fcd02c60bb832d0e5e02c41a28d7101d20d9c9b990ab028a4cac124915b061602c40d58ead02ee0cb428c932b04ae04fc96c86b10dc6186c1f681bd0d5202c48d3801700260e748a440e981624334115822902ee1b8c05881450a320d149b9832d0e5e208c09f80e901ce517c86e9491224e24e41968345045234b4a4886ad0e5e0c2c0d590ab004604042618d631de534b61968f350e9d2676130803d04bd208e0998822845705dc115932b028908ae74b822b045a0c04058834502ee0cb41b4872f26e642ac6b886ad0d62093c12681450a324b6409f94e7037a0fb4696951b288e07dc8588647002e26748d381031d75546e49c91bea9cf34b4371861b0aba1734a68818f1f962cfc7d2819520555346008800701493a5e0bb832d0dc63a5c79a87489d2f05dc3568d2d2a3d366e00e800f014135c6058834502ee0cb41098369028a1b8c0bb832d289a14649958257027e04247564d639b36358c25a8d709a5b53446968c689a43539c10642078c824cda0bbcbed028e02c4103821302ee546c18e8b3f17d22fac5ea8e970b7a0b1c25a869724d905de0588d2104520d2419081450242456c37182c9040e084ca8d831d17d217ac49c893517aa46142828f350e7e38cc0bb55218be2362a690cd21028d501e0d5809503c534865f682070162084ca8d86e32a4230b469585eb00da348477e85bf1df615fca039370aa43081c1b38b3f055e547e0368ebcaa3b16142c08262840f081c0a353e18aaa4f846c554c58b0e187aa11c0fb17bd081e5f686e32a3a0b3c5ac8b3f17d6081c5f485eb25fe508c7fe4207aa3a0b3c5f5820720021a5c5ea4207816254741b181450dc62d6412b94c51e463ab48d3804f00a619041035303a606081a37ac5650aba1bd20b5c0e902d6098aa8ed45f028d53e60aa8153040953ce2968764a9a334b4a684f979fc63e5c0d98f1c82e3097439d8170a98b0204047813f0a2e2f223acc6cb0eb1517e05894358642535a8c2c2290d5e1a9c9f1515b8e6a4612323c6470c9a15ba0bbd15b02ed508e2bf85cd280f157430c54058e6650129ffc0370072098a9bbc32d259d4bbe8d3802f002202826c9c4b51b254b6e2db8662837b145c19581bca53746a48d3813e816302c40a3836705922cfc5b894c527fe2e6a92cc44f09ed3d1618783589e8714ac72b4f1b8f22045a74bd28117a920b620f841d078e4a6a411c73b24b209723dec34b25dd1cee12e858f04c119769bb81ba85bb0f1c30f4273878210f420f863329e502c60a3814501624cac3568bd517d62cfc25a82c7099207ae0368eb481631b8c16e814501620cac1a3821906d105de12f830b02b206840db40b197da1b8c0a2832b05ba2d64058831d16e2068c5f48bef0bd618a40bb81eb10d6197439f41eb9d2e1cac83d87bb04e61d4c0f48b9b0d7e508a0bbc62903460c7439582f90686097c5cd815904e61ecca1a40b197da051419582dd1e360d1ca8d81210e6242ac34786e3063a2dc40d192db17d252e45e485eb0a2e02c439d87bd03da07ac19e817717364474a48882d1e863d142c390b68e7741f43a0865d8a0a2f52058c93929722fa41a3868f015e14bc1e091110ec2447c39d85a90c8621cc2b788210f721dcc2c3904710461974058865e9e370b743718b5916e22fb45f48bef03463a5c18e85eb0c52501c43588730f761ee43b981ed29f2208a16ec2dd1e3605141958b710dc62cfc79a822928bd3cd612f858b282d3c6ea8d82dd17da051419586e3167e5474114825f04c2505c01e8133026e161478d939b17913c6e04785f11e6a3ca4724819723b63c6aa8ecb3f16e2517ea2f8b9aa67f0c7494042dda67e17840a28b710d1e0caca8d81a317da0c7496d8bc90a2e501c43987b90376020421e82dd22b90f0e1e1830aaa371b8c5ac533f8dc605145b8868f267e145c5e48b592a362fb299fc68f0dc62d640d18bed25b64cfc5e4551b83464b6aa8cc43d0cf94cfe195843d267d545e06680ecaa2b006407648798a16023443c542da85a06eaa89d4f70e7d09ce1a087bb04e5544619d8358aa1f015c081550d858e046a0dac1a30369517e157817928bd542e8eb83f32a1300ec8ac55078db20a5aa82d14f000e4562a81c2170cf154061a0862903d953fe21b80c4a9fb16ec331527f81c249faa7dc2c7023153e605e865ea9ef132c3ab52db863a4b6c8ad93daa8631a3ca184d2f867a0d046975431a8624fa2a7ac34706d13f0e0cc8fc2a95f1e7ca574e9786822fba747c34728653a0e7478e8303323a5aa79c43d083e18e42b785f90b1a0fcaa78c79b0f7206e2a77c4d11022116aa76c60b25b153ae1ef84d708b521e621883410c5221e2a65c643299514f629e80c4a4d349a408d54e18a0e5382a74d14f000e4532a73d0c70845536ea6d8ea6a9cb4b640a454e38a0e0c44a70c0e10259537e027805304051b8e3718146909f213c3ee54dd8d8a1c1212dc32904b6075e0eb813ea9af0d141b454a18c164a0e94183688dc7535ca5086e326e605148ccc72f06521464995919925b152ae8d38eaca333095c1249199027d091e19482472955536e74281951d19) (ReplayFast.packedGroup 6 0x306e0ad8ce097d3056c7b64267828e08660588219068e0514192852f0ec22fa460d836905aa082c133914898370d9c10c834717d21cc40a28325024242ac29787612222190c3248c69185a498c5f48219185a0d1c29787610416099c60d4c2d99a630b260dd0d51f052fa610c8731028a0c941a38121215614bc3b091110c86192463487bd18362fa45f58bed167e321c5c34c1b86ce086429787bd0e6205141928347024242ac3b091110c8619246348c1b24dd31a609092309837344460d82bf18d149be10c852f0f7a0d1c931cbe917d62fb410c8b3f2a4a2e1a918c51928a545265cd94231ef5344e5f5861d1a26400285bc57f216d36761a3941c9a2745246ce8d12a2931a64aa8512fa1ea0a3a6c6c6271b1a15ba86ad42317351a262618ff885170a2c3444e6f8d3e03947374f57a46205cc2c587489d7700bc8a64df38b0a44ba6c7c019002602ea343d0970d0e13da6c6d149003a02ea6c5c6111aa71aac3a44d51847608e47ab4cafa4de05bc3a34689819e1a2411a4c878d3216f480095231ff530de2c386ba906720cc93d4c01865e300210ccbef01622e1c10c81468a7b023429e9398843308640588b3f1a222c9ea8f870f86ce520210cc219164e0514995851902421cbc19180b10e1e06941a2820f0616560c50792550132004ca60470f84320c8c5938be9028a4b6428c81210e5e1cdc058870f0386074c1b38361061604fc06580f100622cfc15d8ebc964f08640a28b2706460d141078c3706d131ae02e90d4986f0a7c5f681a50242380418582212ab52c9e0a28bed29020d9c5f4821906462dc459f8319016218a441c8bc9057630048ab8ebc941f04fc92981d88eb3065476f470f84324b642ff932b0d561464aaa83230e5e54f40588b3f19a62c9c387871b06be048410c8a0f16e25584314893917361d642b78399092251cca3d94be964f01b474e46b581be2c9a10cd20904310af6633815b195d0866aab80b10432051415e8c37043e353c6478d5102b64bfc9318f9a857b2d6419280b1057a4bd435a8b3f02b646e47cd46b581620c9415e92f5167e056c64342bd8162354c35a815b28ba020404795271b16363415e8d8e8d6b319c6348c6b0d3217ac8dc90010d6a3ff26a9c3250162354c0ad8d111d75354e6338c6918d61a642f582bf2ab132969a2874a990f34447d242198162051410c8c37043e353c647815b25e217842f592d91aa508660588325167e321c96c92f50bc20864652815b16b13296978836719a63e9210ccc8726561a9435580b1064a4bd43978737167e04841a182cd2b0608646f9822f2822329407182bb1eba3af401880f0a823056c9f0c2bb1f49321e59f958527c232c4643822305464ac465253e18162056ca08945d0102023ca93836727c2363aa93c3250a2e04fc1b392671f3551761b39526a823056c19280b119a63aee75d8fa52ad20204933945d027e145ca08558596b20b3459f83250162056cac282bb1d763e94933945cab0b2cfc0ad82cd01622fa42f582bb2ad340bc0b78fa4a5eb49bc0b78748a2af46a401895689be742ac8ad830b21ba4f8c8f19157002e008465ac6df0209086619280b1043254f45f6932b25b249bc2f08b592ac232d43968315167e056c6f992f503462dc20b6c6bd02da00cc71f5583864e54f61a1953cab03079c7e4557f861a090aabec03d03b155ee0e9821aaaf30c341ac557786261cfa85ac03b0ded1d0685a8740aaeb113427b55738da21b6c963557188560312ab7c0e3265155b625e811aaad718349f85569802603c23a0c3190e814c96992861eaacf110c9eb5565854a090a3accbdf17360a943ac556380120064078556184462e6aaafc099027d557634f9032aab74ac45ea5559a05e1ad4819555781622e1aa90d11f0d755046a9085e928215486a908caea73b0cc49ce5409856e50248d0555586621a943a54a0fa1560cc4507555386620c2a696c3171a5a517a313c01b002a02ea2dcc6270b72198213cc2a504f10f7619e83dcaaa31a5c67e54218952508285dd0bb2341367634d8d9ca44b0c7c912468b8d16113c11a554f8542511aaa6c0d7047d478611882948483088c12047cd89b647823acc33f0eb21b2c07d87cc84671ccc119830aaa97006400580a2aa93006405152b18d3e141407192b0aa8f1a1435c47598a461d62aa2d397273550961889424aa870c6497c5541a8be42cc945553f856e472c8d0553d859a0da2696c0e51a5954ee2a98650aa5f03eca9755398c121d1aa9bd53323054bae1b983771b364baaa99c5152a6554d60fb885b1cad54ce30792158d561d1a887c515221e1d2c2fe860f242954c62d2856eaa171454304939a9a5f145430483c12a1533162f09502996b34bc65a833f198950de1a594369e373c6c3cc51df806e477aa8dd51b29ad54be19f86cb0f9a49ea35ac5870d6954b60d290a92a57076c01c95298b0a05ca0f7c1ef23c5549e79186bd1f352c9e0718b268227037c08955258d3216f4819902b2a471604897551b8f3e21dc8504d1185760b1c68854e78b021aeaa6bc50d234152be2d3940aa8bf0c5c28380e502594b4e28680e525a5511e19b8356a44b4ff485992f88ecb4c349568764985b306c1528c2c9d773cac35e8fa49d2f487c75e4041808248926b8c21329ad358e0ad8fa499a70abc15d8cd29a5b)) (q (ReplayFast.packedGroup 6 0x86638887131586409410c870b0e2616142bf8a6b06fe326cafc84b315812b0e10c870b0e2616142bf8a6b06fe326cafc9131094e0abc56186df153d086638882192bf938f61d190131eb2114c8d74d519f3a0e8c7cf4c859fa20e8c7e642198e2616140368e8b1d7a086438893b90b461c2c38985850afe160c535837f00da326cafc81932c321b7c74d90d7281651cc863818f2b9a004400980072732050405180ed03ee38f4a8e92831d5235440d98c84ac33064c74d90d710b658640878e74ac330e8c0878e76ac2f064c74956159d3e0e8c75051af847a340a10cc5c904321c4438587130b0a15fc535837f193601b425c8ef2993757e48d792832c1a326c6698cf0a35f0d94afc806d1d7a0aec1578cf1235e348a7edd0671f7a40cc825849b03260df41d18d831fb645dc82b437f8e221c2c2c1837f00da58467798ecf08a63c021bfc37f0b061724389871100da5842b09d6131d16064c75e56139d363b3c42d83a31db558466b296091de513962728548ac07580c55584271569580e21a842f1ab941b6b01906cac1b0c84adc8368ac1700b40c9960b1fb61e9422990e50709582e0b1819304763f6aaffcd211fa2064c80b512b805a114c11d961086ff44c453585830b0a15c4389870b2bfe01b4b0585eb0bd23b3c7458ebd1e0200b4229837f057644aa82fcfb1207a417cb06802d08a658468958384ac1f10cc21c8aa6ac1b3ec482f823b203d57fe2bf95fe9f7340bc7dc81931fad45de36f90c6a2631c44afe4a6b8b0615fc2e485850e261c2c388917722624ee4535528386464a0ab05c06d2c133b3c75e83a32bc3043c76d91bd1d0129ae38885c92bfa578410c8a6aac0f3ed48339025005a0584860d0c1070958162219058ac07418c2299046ac0312ac8215131ac02311461e85e920c6411c8178fb9226241b2b00c06d2c023bcc2598c4aac0358041be84b320855806aff85e918b157fe0368efcabfb01b477955fb8f4608aa8bbc70b0afe57e45a24faf8a1e45dc2a44d219f5e0e8c7d5440385e60bbc1ff84070806348410686df10b557e61938748abef12ec29d517f89f6147c8bf9328abeb144c09f552f8a1a14cc8619082a5c7088ca9742b18b7a0ac438443cd895a1a5c284872b088e147c9718825104e204483e84570e7a1ce416f83cd09b157ce18985eb256e3d12af8c65f0ee620aaaf7c32728991d7e1a6875eabdb147c2518536a5974a2c34f92caa1ef016487b424786824ec20ebc121048e13840eb54f989f613fc62e549d8596527273fc50b1cfd362e1988d8aa6a30c5c9a85297a9f24a5a996c52b26591276291849ca5a30c5496850cf89fe433a980c05f260157ae1959427287e0992119c123046557a693f8bdca50b160494255e78dbe122aaf2c341120d4aa629092a90a6d578e2578d60abc312e42578c3eabbf3b0c1d78eeaabbb12ec5ae55db84be491c12e55d9863a1cf2aebc31b025d57562908b469387270c24c89bca6ff4dfc57048f191d223d434b88f0aba7148428f8be6aba3148452d55cf80ba4552ae6c52b09194e662729398ab97017c1cf55c98022001c05055c78b6615baae2d0d70915570e27e84fb1895570675783a51d6156fe35781670b25503e2b781a9281d075e194825303ad544676195111dd556f67538e9f074a3a82addc553073d5496a928880a5534aa441252c58a424b12adcc2f905de097a8d2d1a50845445e290833b061e445aadbc01b014156d629d911306b556ce00c800b014956960a895a4ab6314643a755af8676441aad6c3752b55568e02c95a2ab5713a42798418ab5316440e683f6ab4f0c4409755a582aa076aa88c3a51da54ffe27f84fb140520f618995108b8b4ffc37b45738b8a20f42b955a3a60a483491f55a189fa13ec5595423a8462902acfd0e70712442c2c68262a2e3161c8b8861eab3b16042c2825eab370ceca334d99895e12946cc480788ae201c3ef5599a5322962acbc50109fa13ec58e559589fa13ec4ec53cd86364f32ac9ce431dc20f5c760548789b6521aac8c4af149d4ec629093b087e714541f9558f81da05c29b3c55726cd56365148a6f14e249fc534558b865650fc130825f02a2509aac4c51707e5561e5208a2726aa2932ac2c08d15a555a625c8b50aac32d5c5f285f1178d1fce2a987f2964713fc28084fd1645556e27f84fd15712bd6004800701752bbe57a808d011e2bba802d005203552d62c4838890b30ca442c54b385f20bbc13253f9811e022c56f425184a24fe28fac731045247d2741d4b529663a1c0ca8e82aab33a3475381971d39555e1cf855f08a1554634b9128aa6f015c02c9490aa4f0cac09092e5a1564b941855525901214e2a91d08506b52ab65568abf096e2aa2a7ec55f0aa61acaa78c60d087a51d2a43c4df0831519e189948728cd517625d84af17b11e169d683130f0950a6493890125ae253aa11d2d714b1507627f84fd09f635fa9ccc4ed08454bfe16082ab14c14bd6130868124614bc6404853a9b2f129425d84af1b2d49be25d8706a4c712e421a83b6a4631ceca145187885253f284ed355213a3d128a4c0910bda53c49aa40f5a75214bc8a485fd01e94526887953705de1d827b6c3671e9d34b6995918725b134462c3861a83d3068c0f44ce1a44205bc35e83f699a7056c7cd4c878d3634b2616c26714a5) (ReplayFast.packedGroup 6 0x160c2bf85c90b0a1c4c385871125b24ebc6c595330e8e144405480e501d205ec15e82b506a90af667c842906fa17b481d923b1fd105ee21984ab2c0903a60748cf5085217b482e923b1ff903a615a8d6281cb039464082b501d103960728c9f18fe12ac15a902481cb0df407282b52c02320a072c37d201902a60548c7b191a323c64584ab06fa4104803823b1f4d02a60548cdf1a822c4c0ad9148815302a42f68cdd1a86056c2558fb4815302a41be8cdd1a86056c2558fb2815340fc7d484ab183501260f582190afe1614385804902f634fc61892d9275e362c3a495331622336c69c8c891a6e03940ad80910bda3d440548f1482f701240f585830afe1c2c388817b188e362ca998c3f17fe0af461e417b8e221c2c38985850afe160c0f5804902f60ad41c1c7132a3d0d560ad8fa31f3a114c7d0417b8ae21bec34a93af0706311c154835502f50e0e8129033201a3e9464d802d04561dac1c14355a75e1afc36f86d9045235b46bb943b0a460b0419d909b06a91a566788d8b2a6633a463e8ce7057b17b4836417b9a464ebc668404983d608642c1857f0b0a15c4389870b0e22324464982bd0092304c63382a919a1012615e87110e161c4c2c2857f0b0608640f58c9119260c4c2b886bf02f60ad4024900d206640bc7d2833b06d61a542f485e302964b0c92187d70fca41ec3b386250ea505ee61382a1201a40bc7d285e90bd60e02024c2bd03d61c442d1870b0e2616142bf8583043232446498571056a3f9c8069033205e3e941b586950bd2178c0a592430fca1fbc3b380491f9605ec4df8461180d0126a0590c7261a3cfc80b81f7009240c24dfc59f1d7a446480b42bd83d61c4438587130b0a15fc2c182191922324c35f86df0db2328415e8c49056a409464d8d68857b1afc38587130ae216142bf858303d61c4410c8c9119261b7c36c8ca106260cec15e8c41137e270415a92c3201a40cc8178fa50fae1a542f485e320f6490c3a987e50c4a1d9a15ec7110e161c4c2c2857f0b0608640f58c9119261afc15e4ca199e60af46754c9399b630c415d9025193634e2648c5711922324c68a8c31046e0abc6334c9398621b7c1148d3b2876097c644837f0bd6418c82a8fb908ca435c7c64c91846e15c463382ab05821afc61386df0db2310415e8c4898cf40348178fa50bd217ac0168c929873326c8124c2f845250ea603cc070dbe1b646b74c079a3e1b5c6924a6b89324ef215ec33b0a4641e441e41eb8432172463381eb188a0b0469e41eb98ce1c442e48583043207ac82182bd14d60b046a4849b1a9529ae38885c90b06086463381eb20860af436f8a6b09663522535c2a9194d0af661c82bd18c61b7c1558c2e857b126c62c41eb98ce1c4c2c2870b14d6098c2c181eb057a301c1d1845319223b64744961303261b7c8638e98992346a402980551f9e064c7d64c07857a319c53587110e161c4c2c285c90432168c603822904be0bdc17a95b9211a3fe2603cfb51de6064ca468fd2857b07ac38884b31de6172410c8c3918ce1c4c385858514d656e413180310556328465341eb8b9207ac1d18c590b9208646338d490552329c38587130b0a29ac13186df0452097c1bf85830b0a57fc6488eda83d71c4438587130b0a17242bf858304320af40f58a6b18ce35242b882ab194e08a4a1d82c1180e418c2f89606994f0b046174ca180d60144029949098cf319c38587130b061c442e490251aca326ea42903298cf29ac38587130b0a098c2c18711204a4034b0480310746405c3d48ebc94d717245358c1d0432338c38887130b0a160c67f8c67193652148124c9b99fe33bc1548cd50dbe341c24d90431f6a11540c98ef31eca3f4c648c03123b5319e2e48a6b19de307410c8ce30e221c2c63382a919aa1b7c6488d0694d71c4438587130b0a17242bf858304320af40f58a6b188a34f415a955d1ac92c6e806823b1f552b0e2c185851f6a348488c8e8a94d71c4438587130b0a17242bf858304320af40f58a6b1872316434f8ac3185e0a846334ac38dbe32446314a6b94d61c4438587130b0a17242bf858304320af40f58ac31a921a7c58d82a31a321b7c6a58c918936419a58dd02509564ee46a74ac38e221c2c38985c90afe160c10c8585057a07ac56182b5204a0e8c58d8c678e161c4c8194b1b9d7a3e9480b823d00aa46a47ae4ac39586352415a900c94d71c4438587130b0a17242bf858304320af40f58a6b1a9231646bd82b5204a4034389857f074640bc1eb8ebd202e4f447954a6b8d3e3f6c5354ac38d3e410c805849b056a0a8c6a586df1a3129ae34f8c39189e0df4821900b09360a8463186df185d0af696c93af1b161d24a9987470a220af46a78d4519c6324469e8c391a920df40ad84ab1f4d0af615e8c45163633bc6b28c991aba0ad4072815b01223d3c0548f12857b0af457d8c1d18b2301c6278c6709560394048837d1ebe02a479642bd857a0ad46878cff1936580215ecac3066e32846538a6b057a12ac67f4ca79f463e742298b29194e4f346bd4ca1a00e3e8464d815b194e0df46504c9b99fe0df467d4ac39586409215ec2bd1a1d2b0e5618d27095634aa561c6df06fe35445358d070942343a535c15b057a12ac653437f85de0bc48de885b052507ae10c85c90e261c446aa8d7318de0b040f584b31b3d)))) (q (q (q (ReplayFast.packedGroup 6 0x3b52255c34306d2560c19088f5251623420b0c50f2699009648f8025009705841ba837706f2012c4df853f0a860e8470f8e2109ed012e0b083750956012c71483a31c3d12ae0b083751c5a0e8c710404b86ea0ddc1b983790096151424dc54109ed05861ba83730f42109402583730a7e150c70c8e15212d01ae4418160804b005c007806b004a247c7748375093612861d08eda89370dcc7674025895600944fa43858f4a4222012c4250956146c25088270f2e4eac83e937921120dcc84188a727d215dc01283cb123e15842ac8375002e003c0348ecf1db60e141d287e91df6210c2e7849b0ca617d477f44a1923e143429d8539092e12dc250851d0a4227f44f88993140d146e25584250a1a049c39b800f06e60074051851b13b2229c9fe808d0f2e1fac6ea8dd3104e425c28e85388fd7109448f850d06ea1e5c3cf882710ee14ec9bc84b707461fac1eb8f30915321049fe47eb8a72147445489e48ae3005c2b844ab884a247c3f584ab0a76276e413879727950af619082bc938314343fe93788fd755043f549bf8a8e14fc2a18e251c4e425a4c9c37506f24dba13cc22304f122b61ba837912664dbc4aa48a986ea0de429d8539092e147c29089db26de27b2429c4d30a71210604692768f4321042a287a090830dcc81e47ef8f32204c22c47e58fca14da3f6c33b06ad1fae45680b113251f96290851f0a3a10941ba8377141a106431e8a09087222a23d6c4bb094a282a3d3c88f085e249a3d2d0b326f11e8e3988529212d1e861b98e151c32150484b438588aa0e1213fc27f23b11dee2a9855d0c351daea8a91928ecf038c06f8af68ea7305c0708af08df3466c9c9813e8d2b0c742f584ff0e7d19a62ec953b0c2d0c0e28883028be710bc6c841f78e6a1cc40fb94ce8b3700f49224571801e01aa24dc5a10cd1100e0368dd0830337041d28dbc829b053433f82770aa21eb40c043fd80d63742059c7330e6216bc05943978e6a1ccc1ba95c6870721043f685f286ab1cd439983752a6102ce23c86f880e301c40594303864e1d2a15ec2cf1ae10ad621685e9219d0aa61548ac70be22ad2154c5ed0bd62ae2115c24b24bd08660708f1b29c107ae314910682f70c742f590ce8093174c02485a30b9d058e1968511259d057e156944682bb038484490c514d502a60548eda816b0c0c17e829280531c441c180b5005200fc01a814b9de6044473840e99d36064c74540298e2200a403680e88097012c8279039075a4142014c06d0052168c2e786731d5903a67678ef3075a3ba205ac71100da3bcc014871100da02d4af0838281cb043c74040b590aa02a677983a31d9d012e025904307424162025c391074e40f41d1904e805301b4013c7111de6009c0f585830afe16142b887130e161bec014804b1e023a2c75e802d08a608ecafd81608097160c76740299dfa17ac2f48e8b1e023b3c229815f005a4302013c0490b06161438985a30e2202d40138ecf1de60e8cb098e8b0dbe064c74d8edb00c2063a013c7110e1615fc2c180a9004e410c1b580b503d616142b885a31f6a419c831814b032600b411d85e90bc617ac7fc8fd302c6451ca4687a10f4a419436f90e522320e1482886930b361d9a013c0b5015207ac2c185850ae21c4c38585a301ca17ac014904b1f562c6c0c98feb1f9a4674919914721ae52347a08f2f20923e1436f8045004e44640b190390f4211942cd87ef072d00a605481eb01ca17ac2f480b50092160c2c285710e261c2c2d18711075a0e8c82f815d0dbe5234aff960b1f2a46f49e88407080a03a478b8f3b1ede012c7dd802904da079c2ce83850f4e06020aec3a30ae24464561912b20ad039602485830afe161438985a3208e3ee41d18053031e415436f9118816b02a43898ebd00921c4438587130afe40942c1900d07460eb40f585850ae230e480f90171f4a40bc20391bd22324f4401685e91e7e3e0c20286df1e560e1402280712062431c3f28fcb0ef6079c05a40a98e2601b475e806d01ca02a402482190e223bcc15784a71a9a1b7c68e40e58e2603941608fe681cb0394054804903d608642c1857f0b9216142b887130e161c4437d821f02f601b40ae822b1d6610dc2148ac51f5e58446bf422b856a0aa4b088d03185e34a20aec15d045505ee388870b0e2616142e4858304320124054821f02f6584410e82bd187203a415a82a903260d5401891db190a3f4a1aac0490b061c4c38587112a3a336436f8d0b0936410c83384551ec905ee38587130b0a160c07285710df608ac388870b0e26172410c80490152039410f86fb043a0af42c185850ae205ec69083550062476caff8c850746064c80643558b0a160c690951d1a060ad471e900c857b06942bf858527a2101420181e082f73ed48219067204a00b411d817a84573b3c7458ebd1e0200b415a817b84561e8c0b1415d886612ac82c40e5843217242c281b101ca05ec10f804903d6160c2bf85710e261c2c38886fb02ba3fd47f48fe30746064c7548fed1f8a45dc88c415d82ba056c2f681b3057a3a7c75583850ed608aa15ec355070a0af43f58ff710a608aa1aacfdd1e3e064c01791db1f810af61d183850fd6214c1158fef27a23c820bdc21f1f3503a67d58fbd08a63ed2072c2190b061724385871107fa3fe480084531fd502a602481eb0432) (ReplayFast.packedGroup 6 0x23640c082f726b20bd20c0c8f511b21cbc2b38559030210f430c4181830223d4270837706e60fec00b91a71b69060647a88f1015a2364212849709c21cbc025893906ea0ddc1b981810ae20fec70e8e111c5e02041d2889e8ae3159c2ac86710c3106062b8837706e623d427085e107f6020447888d9015a109424b804b12720dd40c0889fa676227a47ac8f111b21cbc2b3855906ea003c1b9861f11ea38cc17b91d5030226e44ba85f113a10bde17b82ff0ac21564339923706d123d62b3872f0ab2187c1fe8e3291e313a409b935691d313fc18e88e38ede1cfa46cc1372b5923561d48ebe826f04dc465c9390097012c48f48a18a0a111c07192ca85eb0bd450446ff9bfe12ae201909682c33efc0ca8fe0826f04dc255816109fa23644d5416182c204de46588a10a4212ac29881370c461bfc4718c2719162352471c8cb114212ac31188e282c3232c450852102c214e246cc8cb114212ac31195952b5d2356a9295e50ead232e25587a6917b3c141e98f46916315c477448a1826e02ec4aa4161826e188c412907b02c122261908bfe8f470cfc88346ff8c8204da255c6ff026e0ddc1b984ab0f4656243338ff2895704dc64686ff026e02ec31188f90a4212ac28091070a720b6c4138797140604b2255c137017623e429086ff0c4623d427f91070a720b6c19d8341067e209c46c88cb11aa41f4109873d11d223c416684aa8f4710f409b47039d9e1e8c76d46ff826e0ddc1b9842513ca1bfcac48703111210d44bc4703917210d44e846ff826e18342f0842513ca02ec37f88bd086a275237fc94f0dfe21f483e84ff0e7e0c7448046ff8a4204dc31187570682190448341618eae0cec1a08641130d04de0b08ca1026d1bf645086fd20d61bfc81546fd8dfa1c0c81a48a1a06641c438090688f470e9477d44098ace1564668861a87fb24cc50d89850bda27a209bc98102c20ff4297840902421cc484b87a312722c441a38021092e1d8435f84c308fa253c49685590ad61acc29d8829026e1dc44a486970e0a3dac0858f90881305841fe87a3028d0ff64c089bf028905864a084090ac2159c32883fd0ab20dd41bb88a10a4e143c0b0841b03fa37fc84b872f0c32339c64048a1911e10241fe8981092e188c1bb8373127210e445888a12b12178448cd5f10a7522c621c852112320dcc1bb851707ea0204ac485e119ce22c4480884b0f6a42bc17282db037524661bb837319b2338c64048b186ee0dccac485e10cbd22861bb837319b2338c47c440987fa26042048919002e003c03388a1116227244dc8431137d22c6649842b086e2782450c89f116222842148c92923315842ac85ce881310241fe85610ace19444c089390ace156430b849714d6389c712853b19f2051c0d28559001e0d14107832306d2076c9fd8172882f4cbc76744098ace158420485271272105c27584db0ca22604311849712321cbc2b385610ab2005c1a28327260e186c0d2820f06160da4101827b031d2466aca895512324aa2204c5610ace19441fe837706ea106c39781fd1bfe425c2888d0287fb26042a3840907fa247c2b884431a0e32246404d07930215841ba83730a2a425c9908dba9a072c440a241818302373248cc33b1231289629d84ad129123e647c8a2499f714844aa4cf9904e41f4a144cef864e0da2673c37706e6145c04f83f4914f083c4534ce38c2a0fca66cc5670ab20ddc1b98d9b07ea0fdc668c5150c31238e4718521220e14e416d8827111e230c9fa892694d733442168a6a99ab0c4c97c4c8586264452489c4a522291fae1908c84804314c40a38021002e0d1c1058105001e50dc48987eb00ca3a02668c9e1085e22c2650c42519411f963f2853a994f08a40b84ca18a5e0dd400b8377003a44d420c4c9f993e22c421a89c8993f10e4219889e9937580c216960e99270dcc6498edf074a3b02649c37506e640dca61904c992353840709268991f444c1ab4c8da73a4baa640cc81118502ee1ba801706ee0074297863d0846433405d4c8b89fe13f44f44889804a2222644c1210a2e425a642c2cf06d13206012894e8f430b243d048e38a0213f44714c2786661464613813f0042003c48f85f5099251940784c7d8c124b6263dc3310c161d22633c3312521279628a89e498934a9c22d4c47899217d2620c11b0f221f6c1ab4c3f81e204fa61ec3671d0930e62f083fa985f182c9834c27801e0074af794ed0149306e38b871b1d6d301e199813e97ff0b249084af786422bda58dc2290696541a589c69706264ae2588c72f0242146484b4af784520b241304ac786264f0a562c22905920d0c1494ac3a18a14ea535c4391141280e01280e1140528361a092a885eb008400783730806425c09082f51c2a1d2c0768de108aa280c01288e894170cec9d843fd802e003c1fe4a0986ee0de471a8e3709ed281e41389fda0fa4a2a456c51d0a42147c45649f5869652724f8c42f0a7127b6882853293cb0ddc1b9931691f3009447c49d98a2214a42a447a38242144c3d14993841e42f24c0c5f5123d25e601288de926724cc4f085f1130124ce2f485eb12f12346292848c914f0d1489d45f5801e005c03385f491074bc443a4843a39a11623f5c0fb12651fa629684f68f4b0e8c1d58ec48f430c84a7a45f586e60dd4054451b86ea0de490d44b78762)) (q (ReplayFast.packedGroup 6 0x342c11c8de504da37c2685cddb04da3762683c90f196b0bf40a98015003e055c65a4d03801a007c0ab815128d933ee090872f066642aa624cc4906b533e622083f6996b0a4c65a829499cf0d24106495792ae022c46242f38bee339c3b184db09ce432417985de99cf0bbc17d90c909be177a671c6e921f108261a481a504120484197830b045e08c420580930132008a582c08f011a2c12154c2a914f629fc2f48a8299b339e4734810b1d65334610488f5040532a606193390a71328e3d28ebe9943004400380a28acf142c070856706fa1e6c3cc88031026135e1ed84d708b1327e21a853a99270df4215903c991b4ce40614c8b894a14da4e8c9d10ec1322628f89c2990b0064009800e8dcf1b9c370856e990312949de4c49a22614da623c5270922123c20284dd0a91309e18992b706b12ffe1e083330c2a429404f9343217d2c4629084fb0ede4a2a512c6d70d4a0754512440b834a080c854840b03b129ae0d28093016e01fa3bac77501892896296875c9437146496c932b13aa344250ac5e10fd92826624812c94070cb43a549f98a5214443b089d10ec527c68e594e083ab1924321856e838f071c0ea830a93db09c41368fc684df3de41378f7093d3003400a806493cb4df490349e18aba0b2c114855f0aa623a24eac3312aaa362c86485ff0add27462d490c90bb203ba4e6c6d9249927262ec85ab0add270e27d8536937f4eac9bc80810bc24e9a4dec3132502421456349b9888e147c23549ab8076466c1c6858d0e9d003e007958a930f003caf54985801e503a4c0c00f287d25e600792e492eb003ca934955801e509a07ac00f01e9253e00795729293003c8874941801e4612323c00f0c8d05de00781769273003ca654273801e09ca416c00f105924ce00793d8925b003ca664927801e46fa1cec00f073906b600781ac860f003c18346e9801e1ba248fc00f252d241e00791829203003c9e448f9801e4e3247ac00f228123c600792c691d3003c9f14635801e18d2471c00f27b9237e007935291b3003c9a545f9801e17e2465c00f2691230e00792aa9173003c8a5474d801e1d32077c00f01dd15be007856e8047003c011488f8cde471a402c52d0dae1d723f6c4ff0a42238a3f2c50525951eb601a838a8ecf483414b81888ea721d465193508dff2f3c18e8b528d03101c10645f585fe0c1414a856b80ba0a5a2b3c0e1025515861a394f28ab30c04179825c804f174c2d180270b9d06e60ad81b88a37146c15f82b71875146e60882c5183d13a63b38752895712ac62b84a518a912ae257849f18c1102e007858b22810dde005916686eb1a048f04373895e32a217bc8131009003e00788ca826f10e4ada400f8a62003c0a3404b8676148427f8c8480430b1428093bf2226005a00ec5290eb9005e18887ec801f223c02589390042005c025801d026e003c10783e3028a145c673840b0dfd003e00b800f026e159c2b0855906ea15ac6c6948b083a10944a08955120e012c49c8cfb003a0ddc1b984ab252a027c61c4017802e012c0078949026e159c2b0855906ea15ac17b8d8d0886107217bc4e90039008601082f689d3083c28d44ab809624e421c88c312aa140444942f7802e252205dc519260d005e17b86fb003a012c49c837706e6005c27c84ff09fa02ec2958927013e0fec26386150bea274205dc4f9024212aa00bc2f7001e00740258939026e02ec1f180ad002e33ec274882b0f06250421c80c2802f04dc00e861907c604841918561002e1cc487f912f031d13a600e804b127213a429c842519cd02ee37d804b127204dc2b385610ab20dd41bb856b1b1a108c28e852f0a561eb43f2882520f6003c4aa80bb120d06061a1818091630b2487748ad8a424b0244fc43911270d040f547a7868e33ba30fcf3d2b023ffa30cc345041e1752007c017001e019400e8571842a3ab228dc01d064654f409b8561068a06941e244e98f4e14e2270c52113e10ff64f69270803b012c00e814485eb0c6ca704181859248fa00ec01d1622012c29584c1130100760c0942910ea202417a804b12724ffc00e84250a7214ec24b88ac830313840c042f5809624e400e8425188e0ff4413907d12ea27444e6933f137906060258181188e25d40258939003a10940c083fd188e0bd21feca2512590bd6413907d13a21a5418e89f9250228520c0c04b127200740c0802107fa322449c82f50a5613042fa43fd87fa159c2ac8619002e003c0328efc89c310f400e448789fe5762204c5e1217d0de60cc8e8a82c33e640b081931f8502ee9608940804b4a3c34a401d923e00942fa801d09c2012c49c85670ac215641bb837319b2327c28b83252b124d7c649402589c200740128017234d00961bb837307ea10241fb401d804a138409b8375001e0dcc00e80a1243100962708181191214741bb83732b12178401285f5092e57bc0258939017610d445840bb912623a445c4025809624e405d84e12bde06041bb837312ea27544e8852109fe0c7401288df2b1232242f0873f10ea202427f837506f214dc24b89c30a36121cae644e1809624e43d388b085ef012c0a24181826e0dd4ad5872f0e62012c17b81810bea24e417ac42512ea274417a89d485ef10f40c085f50e5e27444ba85670ab2187c4dc85f11c650bd6290817b1391060627484e10ac2) (ReplayFast.packedGroup 6 0x4a12128c40304a10c261a5892c860f0c241834ce78a5a1b9c3b04cb58a5a323e193834713a1301e21a8439188927464e89110942f0ccc8528615013e300492993de93ff0d1c105499b834a55aa4c7cc8f0a6d257e0aa81570e620d1c18546e38e5e554a313c34d0615187e7e481951ff50d8e31481791fb10a8615082232afd0586397816106620d8c6d890aa86c70d8c0b083310ad2158c0a98015003e054400d861f06be0d841a28343294227fc4c786270ca2464c081899b0dc6257c7c7810b1ecd266e1a2890292d7148494a436386c6187c1a3896a931b13b4207848a82c3003400d898d014233ec30f836102c1263665a861e92d733ec0a2491ba70a4b62378c361028d187e0a38363802a14446738cfb0666340c1b192af1a1e04fc30f83490c4e1bc48d4843f1c9d1bc61a882168c3f339c1998363289a14449578d0f027e340c1a88a17131a187c4228217002a46a4603461f8ac615b437889510c3e251447e89230d8a023c79c461f931a0d444cd896b011e0b5c795436399ce33ec50b8363127a0d241a6861f12a22514362890e8c3f0d341a480150ada158c378855b001a25142e58067123616ec77c4363927a339c1b192d90bc2340c50b8cfb0696263431383511a220cd4199851106b61f743b9861f0c46197c21889031a2a02f44919327273a23f268ac00d003e3cf479f957b22f204fa30fc98d0c4e0d440a9895f05a6095c09f957b0c3e240a4afc1531f9640c479f81e712050d8e6818ce719f60cd450b8945058a24f41ad87d720f60d8c35f890325d225421b1cd03142e0d446738cfb128a0b1449e835b0fb61e441a785690ac61944688833302421444397855b02a615b40ab815106c60a6407b895f1a2a125c35c908704b934564a885250c4e240c31493c711ca248c218901c86c7339c68183511a220ccc288801506c6087412b94ab027d0d8e50b83631a234cac6734d0b84ae0b4a681cce702822452640c74719024322673c867122a342c65ac72f001a055400a8157064e27fc1b0830b00ca373a640c32d0d71301e16b8e9c942f058c0754a1182a6055467349ff82aa054419381d902c107ae21c81ea93e3054c19183611bee37d485549ed82ae0544194825c93c70ca41658d02938b1e5c4138c80931b0b144c649a1810243624cbc15702a246d24c6c2ab1341260e29493c4908b14a4989462f908a18ba4bdd0c32bd9228e45182e32561259e25d934692c30c444f849598a2a54e24abc4ad1385242e19b890e918f265c07189fe918b12bc4e148658e0a21941ad48b58a22257244ac5110a9109be19595f484771464603416184760d0c44a88c505de055c0a882cf04be097446388b502a609bc385816111f5231e00a90d2918b08ec1a389510ada08ec1a383430ac61bc445a834511f623143628944918b054c7e38179120509be46288c704de3dd2463c27713da3efa462cfe513da3de245ac89504760d0c4ad82ef02ae054446288b506be097a462c1511f3522d62b188b5032a064c7f3916b1ff522d60a98fc8912b08ec1a2890311fa242c1a1890f11f6054c0a8817902b63e4a371c6230c3d1a86350898c847738040aa815704760c9c4d643638ab615b435c423b86c608ec37148858eae195c29c46e393060c94463832112ce55044bd423b84760d8a350c69913c508ee192823b0d423c8c0a881b31f351a8600695b686c705540ab89ac847737fc855823b064a0c8444288b5112a14343719378847737fc8558325001a006c050832102a605444f4836312ae3c4478c8f1d032623144ac896104761a824abc15302a2255c4dfce9d1d0a064c74649ad9bfe0c2a4cac99514221a6450b498f8c2a0cc4ad2464b8ad2156c0aa81510c96185c0f0495f802a007c08248e5a1d2469244dc7d90fcf1e5c83e89be8473049c0a140eb82aa055c44d80eb06ce0d941b082390afb100c18540eb803e003444d814101d6054c00a81510afa263c3f388e512b201947318e5d0326397a472c00d002a23922bec00d1136050400a857d11cb0d7c1b1806502aa055c6d98db5061515f62ad856d0afa1aec00f800d01d6257c47288c50fce26b24afc0df135a257c4b049ad85763d524afc00d002a0194737895e93171b2c13c49718d1e090a44dc89b1251257629393a2919b0cec4a8489b9136003400f80f10ab615b42be86bb121624544a5869f119a254419d88a2919b054c7a98015003e2734081890f1e9603ec13b892f0dae3da2451ccb52515226e071890a8fcf038407188cc8afb228c2a3800d002a019c4948563097e0e7c2ad8855003e03c40a981510afa262c46d80e1119a4cac38d87171d0625622bec547001a00540338563097e0e7c2ad885502a6054407188db1136399c7328e5d1cbe39a4016857d0fce2714957897102b6257246dce671cca0e8473448a391b633ec19a92d90666242c288800d003e03c40a0813f0102228c071800d002a006c9dc80a500ce074c73048a3914626b415b830d06a61f743c185270a9210940624d0f801a006c957944d0149236e00f800d01d6242c68788e501c63d9425988da9a1f222c00f800d01d6242c9dc8d0f011a248a687cd0b01be003400a80671c71342e006801b01424e743254d07862e54fa65ac8770fc255e211cc00d003e048468180eb1a0e242c00f8015196a040c704815302a2))) (q (q (ReplayFast.packedGroup 6 0x33941ac480b9382323c285836b06de33a447e8ce706620cb44b4880b07b60244448496986221f843cf935512da553c4b449c186d60dbc4e04ce7991e142c1a588fd065a339a674cc8f116d339ea04889699cb1f644f1c5e113c5338e1a688fc996b23cc3f78a008ffb0c4c28487fc991f10c44204c698fde27ea58bc92b0fdf0dac1b887ee96130dac1b888a50fdf141c07087ef29c5289649589c9128d1ff62f487fd25f12876286836b06e203843f793ca94374a9ca704a1186d60dc44d249f9828223024f8d5ef143927b619988fc90830dac1b7944b0a1621024f4d44d0666050a4f1c80107b12786162801693ab0b143c249d18c9e4c524e0c5e9138127261b583710d2e141489c93ac934b038422c49998282239a4cbc6970a0a115a4cac34b11f9262615d811a930f0c848a2445d88ba133422f4985826655f40784251838a09424b2c68f0e11257e29d93390189256e0d282f1045e076c695803900450f961f291c521d5218e28484e08fcb10ec431476b861a037ca304661863e433a312c5fd09d5175e257928b0fca21d42688809118915ee288871b0e2a1d2c177925c833f0a941558ce4829b016c4284037806e1daa022c5bd058e4a7c33081190186067c0ce87090e0e175c31280450af605320d9c7730f621e0c2de80c5058e4a7c0d9819e92ab14845ee49518a7614e4290894f97f212b45ee494ba79612bc561494989fa13824a2c347064e1454494446788761882231c46708c63df24a0c1111cc124f601e9528910b1f7c40487d720f60cec29084ff110a3512424c849109641ec83e951280cb17a403249398a4e10ec8e749359efa3e042318f7e926724cc06f80e3162d24ce58480e119d124be2c385db09d500360068d3e925300344e84927801a323a491c00d196924560068ce6921f0034671490b801a27220eac00d03a91b9e00686e6920f00344ea4903801a286a480c00d144923f600689f88413003410448fb801a27821aac00d06a923c6006898691d300344c24687801a1a1a471c00d12a9237e0068c6881eb003407a48d9801a253a466c00d1291232e00689408c8f00343234177801a05da463c00d127109ce0068272905b003441648c3801a24ca184c00d061122fe00689268dd30034374488b801a3472410c00d120d1d3600689008de3003447846a1801a23a231ac00d0c69192e00688e28c2f003446f45f9801a23622b7c00d0bf115b600688ca8ad300344614563801a20822adc00d0e9903be00680ee89d700342b74023801a008a00dd18d0e950056289895c801b006c00680152981105e0bc8f7286c7068ca80426d85fa13ac3b141eb812250bc9aa4195882e3ba20b0c0f1047503a60748ebc82af064c7ea4153a0563f2c0ca8fa480cb1424613401f9c9606cc77e401b8036007c109891500ca006c00f8153042205840ab895082c30c4c46683590fb241f449192d711f9055e0a9883d0fae41ec00f801b0c8210f4433816103f2145c09085630ab600342b68157080606b409c885522b905861e093c714224f5c49a890f125e1b2c96241558a4a12fc9e2415382c2252a0a8c53124110196866801a803f23ec2b1855b02a6003400a815100ca173c661401b803605542b485631116007c328861713e207ac4c4896502f226920f5c36312790556445821c81d70d0427f81ea803f192c30b888b00360584075801f0c2e054c006801502a226641b3836512be35244ad401f82c2006c44586170c9603ac48a8015003e0d9c1b2895f13e2040c704826d1bdd03ae4a5890b01d6141449440eb86260d643ec907d10ce309ca3385e10d1e0554099809f132e03ac4ca92f90d41192e0a3815302a20d9c1b2895f11f627a46d746178c96185c0a2464b8036192c20188be8c971bc430bc88b106a054c00a801f02ae185c1a58293052a1bac08246178ada156c2b485631b1a240c445801b02c219443258141122a4f1c30b8155026627b44a28923058a24f48178f5d0bd2231a325c5690ac6222c328856d0ab6363400d816110ce24541b293c70c95240e445801b01d60b2c4f685690ac6273432881610ab615b44f181331b1a05549e38616917f048419790aa911715b42ad85690ac63634006801500ca240c47d815302a2330c74d8e590cd6079c77f401b9116085c1b083650036100c855401b91fa003400d8121014222fc0458dd69aa318f4a274d4f887205ea589c2c31625353619491f49a9717a4284833b184d0d8e0a9890f11f60d8c4814d4980ca36ba0aac15502a20cbc0f04d4589fe309a0b0c1611115350e86395c49a7f0c9c4a44d3da55a4c343ae498182ca260269dd3f10bc2433a146c28d050e0c2a12ac25507dd035611780d49a731b4c11882969a6f43cc4ae40298e4600a43944d2b842242a2694c3332b6121a62d0858510d112c62e084b11dd51cfe18e95230e7d27164e2935092830b2c4a0498d89ce26324dcc4991371071e20181c69a4f0ebca614d25854a4b8a691c403244d348633290b69a3f0c8ca694c8580163212458c34311612c6e1658b1a860f0bec183439782a60e5a68ec72f28a531a63978c6891d30d244744a0f865e283a411c32b104525061a48940905b14ac4164d1986724c9a4c2c933130934560e795a89a2307d4a9a4d0f85665082681c12123310e762b1839c99f70c749ed492d8afe) (ReplayFast.packedGroup 6 0x3a3c49f843711520edc49287e70fed0ed615f870485ef035c57b4015911a00543de8497076a0bdc3c983e113ae0edc3fb881111ce202a1f0c79305ee00543de849707c20edc3fb880113320f6e1b5836f011a142c1ed43e185ee00543de84bf092e0f843fe88150282239c47988d711dd1ff63c982f70f7a125c44e479385ee0ed400a87bd092e26dc4dd83e111ba273a1f0c503002a1ef424b836b06e20dbc98783030bc21a3c1ec42f7876a0bdc1f089b70ffa271a1f0c42b086e277a17bc3b50f26005432988b705ee10ac4f38141255e23844bb88e7254e0bd217bc3b5002a1ef424b836b06e20dbc4db89cf12d2140c9878303011e178434782f707c122de3de83b50f26005424b88b711bb28740a088dc916f1ef41da8793002a125c2158a1d101705044704793916e275a1dac92b0f7a125c4058a1d101600543de84bf092e239c40a88190ff61e7c3c98a1f139657bc1db939d05ea0ed23c9c80b11ce20643c987bd092e23fc070950d12c523fe40c879f102a1fec40580150f7a125caf7939d05ea25cc1da83b691cf141c3de84971421235e1b58371132d202e460814100290ed64bf843712e500563de84bf092e00541b58371134e26cc4d783b511ce26d4282869708ae204c438880b136222642158a1d1352235ca7895d912dd202e00a880b134d239e1da8015113200544d3842b086e26a447689b0876b23fc00380150f7a26bc25f89b3092e0dac2a388e7136a0ed446b932b06664d0c7608905a34e46a411d48ff802a1ef44d784bf1366125c1b5836d0a8e239c4da83b511ae4b6495d90371d820e6c03343b5802a269c1b5837106da141c0708459102a20643fd879f076a0bd42dd896f255e26c2473c015134e0dac1b885050d2e115c40a889d8ff60eda405c43711311ef63de87f9802a245a3dec141113a1fe43de88e711191ef646e880b0f7922763fc889d1119239e046892b123a1fd42b348a986d60dbc454478786ce0a52077c3270bfa03ba00ac91d11ce241400a86fb06a21e1c0a1812111fe13123c3c8e7120a005437d8787127d241600a84bd0f7923fe29393c5078210ec287836d0806492499689390c8252ec76d47ff878210ec28790cd1aa2512457a90d9224621523c3c5bb0f0e0dac1b6893920a640e42d091608f0f0f042a3854306d61e1c8fb90450afe16942e547878a86100c8db8e3125ed005600a89250ffe1e1c25f89468f0f1e1c1a889e9129a251c3c384410a1e0d440a194f111ee23fc2f093a723ee026c42a85c90cea19f4320821691ff254c495833b0a0a309a47bc63d1aa24ea498c893891db0f04220850f0c12542c1f98747119300ec41f47878f0e1ffe00a87f9a77223223c3c91d111a125c49f8437076e1e043ff87f901021e1c42680c3015a239c9d393c70bc24fca473c015124923264db87bd0966275a3dec36b06da1ef2459c40309ed22be9e38467a122119a420d10b24a257d23f7c5290c7a458c21f93b50a92521c2d793188fab142c68347bd9de6410c8b7905087730dac1b8928b0d3e44e200ac7ef0fea22944dd83b913ee1ef43ea801511cd1fd6259891c8fdf0ee449f87ef002a1ef63fa89530f7a125c3f7cb1711811f5621588408f7b1f543f787bd098a253499586170e1a18dc00e47bd8a521f5424b84c50f7a14a4989891d111a24142158339062622bc1a982ab122122be3ee87fb123a0ede1b5836d076d221e01d95f48fdf0ee449f47d5897e1fd424b836b06da0dbc3ea89d31442281445d842b0a061fbc4e483b711ee288c3fb89e325b11f5645784bf092e1f5444388ff116621043f788b7885626ea459c8e711ba27242158cb50f024abc04788c88fab22bc88e84bf092e0dac1b688ed116622dc4e58a1f134610ac189833705560edc3ea8352916f125c25f83cb115e23b4459896d223a14941a8836b06da0b1445b842b076e1ffc3c9956d01ae09bcafa854705a60bbc80784790ec122de4e789c9137522ce45988a5139222da4b6d2510c7a1494989836b06da007423c843f083a52ec75f48eda6564b642c385f70dce458a457c4bf092e0ee41b5837106da271c4fb89c1115e23b4281932b08561a3c1db845710221fda47fcc6911dd23b64b688ec900f0e2c1c480072b751fd619d87f5100e058c24b892b121a224618682b71121201e4a387f50676125c1dc836b06e224fc49592af0fde0b1428188ff11820c3c99583570d1e201a509c389296a16343a348879612221a3fac7f5129a125c51249c1942627dc4e48a188feb12fc396849706d60dc41b6836f111a227448e894d1262142429183b70fea13642a38e2292db1fbc4fb4969938e273c9578972913b10ac48e478186d60db406283b70ff21e021ecc3d905ef0bdc22b480b8966239a3fec429086222721dcc36b06de247421483b90ffa25321dcc80b11820ccc1dc895319c64b642f0899512224cac2c38513123a194c1a8836b12d2251c9d489012686241c4988107043603ec7bb4969a30e504c83a43b9923a10a41b5836d067625a44a385bb27761f541dc4969923a058c486892b112f0c3415b84b31123038c620480b991e224440547d58faa1f7a405c80b138233a4647850b112e22cc44e84bd1611225e0b188bb112e0cec683480b991e202c448c4291139202e188850b06d60dbc4e0880b05de0cd44a685112192)) (q (ReplayFast.packedGroup 6 0x2f843ef8439104a209c83d907d10c60b6c18c8755170a50d416782c91085218e97c8d3b178d203e5f284ff0bb51f7e27f85210a72231421c8d948bb72dbc44f8be087b7202c0a2832514a208543ef899b17ca13fc1a281a5042a14845e38863085e2094413907b20fa0f6c5cc92790f462f8c31182bd078a2e142e38319253a19da1edc2152a7a176c1ed47df828a202c10a852116de1f7c10a83252a7a203a405cbdf10162944290888517c9222e2578d94910b2d5c6a78be090170514528880b06ce084c4428be516ae2dbc59e831d26120aec1578bc7170a2e6428b822910462f4c9cd84af142922161b3951e9017202c442852117c62f945ab831d076e2f4a442c2bd16ae2e1459e885d82b63e6c40ad21f1d59202e0a2880b102a1d44379900310872f8c3628b98902b05144058521101f22241edcbe317ca2e1425d84ff07b5202e19287f9aa7a2dbc3efcb9929062cf23c9c1812b9e22c23c5c6f112b51e0628c8c2e8edf4a0485692708e0f0cc447e46e98016114228ec32323ea0b24374816728350f6e3b787e2876f4a04861895686e30b3ca1a436f829a19d21b6d1630c7a1b3c9d486f111d2172433a42e182b6130c7da4137873e04ae009845081fb221441e4015842a54f2000c8cf06da03f41db80010a020dc41b78015129a1cac08e87890a3e24ac498927f05c103f60008015129a04dc50e8a04802b03f41b6812b01fa0db400083b70a02047400a837106de1e2471584c913fe1302095c351076e000428f812b0a76209c40088110a3a22dc1ed88a48a3b0edc3838000825714744a28793124903f61b6813700020edc2808a0501c203f440c88110f3e209c095853b1176023421c89f113d50ee6198939d071252d42c6874886db04dc1db836d077104de1db80010a020dc41b7872d023a148409b87888e7f190c48a470781c203f2375c23126b91b4636d86d109d5176e16494348a9f1134a0c426d8e621d8c13682ef111613dc2ed90c88a9b088c1538c8689b318c4179446b86725092000c001076d0fae15b88a280070ccc001934308d608ea1f0c0950136008a07ac5810afe34a2052c52f0a321cbc09080f526564b649d489070d4a1aac497890109ee114400c800b019a029411d43b9895e12ec4fd436d895e129450289ff13dd0dae2f5873e85c327fc4a34001800204de257892a800304dc1db80010a4213fc29b882b0ff60dac1b6888d24c62472000c3e1000224c216fd5ef028d000609b83b7118200044a6892b06a214841b5837109f64cac34784571022209c29a880f085e2232000c137076e00044da833b0a421cb4500837106de13ec462878910620b7c9f74001826e0edc29088c107c20ee406b83eb00021bac4528bff0e0d03f61b5837109f61162001c03f248e4aec694400181ae148400086eb13ad000627e85210a9e000c000854d0a6e282c1708829058a0aac3c886cd10ba1e2c07e811487d70ee406b8137076e148437589ae877323041db823b01021f7c1dc89b1113210e43c089a6877323041db81370772300419d823b0a321cbc290872d02420dac1b8836f09b214dc3c48827106220443f083eb1a521a3c22b880a87d70dac1b683f107d6383c9248e0c877304dc1db88c10a421cb41b5837106da0dbc1dc87bd0f120b847078e0d1bba11ec0858de88fbf230409b87df076d136627d84d88fbf148463e83b90f7a205226cc8a509b23004383c97d061e0cec1ac87df101214ec21a89ba8dd70dac1b884fb1086270a235d19b1a51057e2098494826f0edc469894707c2234c0af894d08d6230428c81371246254a09bc9171182254c16286eb127e04dc44646eba2c64cac35f868f10c911ae1f0893085cf14643fc415f9262254c44682e702be251c48b846b087224ac45488d682bf251c17382c509fe1cdc09b815f0fb21f6c3ef907d0ee22024abb853b0bc210944e091630c7a1afc33a85b70e0d057e189852d02be0d5c19a87610dd650cc4cf42e7802a0b9c45548d387c2254c469893113fe245a469c351119f00540a342e78162264417389f2916f275c4f789af0a5a2512454d1cd0a7518de31b880489b300541dc89f30a0627721dcc4fb09fa275a173c50507710b861b8836f0a6e0b9c41282e105be136244ec4ff12f61f8a40ac36b06e20dbc70b8e130f110f861f0892a85d31a3c85242e786e20dbc4c782e705d21e221dac6c30769203e49289172bde223421c893e90173d144be47fd8a5e25123fcc52f124d0f8600a83e1126d1fd6347932a8f7b0ccc28c89ab047600fc9c9838d0b1234a2249c71b0e950f861f08461002a0dac3de84930982383a249c3e10f7a118400a836d0982386c6e380552b76124a3dec4fb0a461cb41b8836f0f111e4e00a8937085a11ae747893e87c300541b5837106da0f84475851f09f63224412882710362044235845908ae03ec06b80e30d1e234c4678af702910f861f0894d12a6141400a837106da24dc28f83b91912243441288271036204423588d701ee03ec4a38b1b12210f861db895309f6147c1b5837106da4cac96c868f0b0e115c407881b08d603ec1848910876f24dc00ac7f9076e00544fc43b78fea24aa00ac3b712a624ac283811d002a0dac1b8836f0e5a136440789a4802b0edc00a89310a46254a1dbc7f90ab60054498891d13f2253444684a70a1a) (q (ReplayFast.packedGroup 6 0x20443b980cb24aa03c4018826711ae0dbc34784ab092e1c5c75e888b06f30de477d488b989a300c62a808f29d512ae1338ef3111612ac33180e90b6e0a24393488d841e0694507475f832a20841a2812b0a321d7a0bbc51902ed20860ca814102562944446834704ce146498385e1110a208244bc8d70a7122360ca812b14a214643af814117be4c1c2f0888510422f7a442c43917c1213e00c80cb249d210e88089889043574c5f08b6f252a2f9a1b7c36f1086368a3a2c51902420c9c39793072656161c2ff81c30e8a006c12786b88bb7235c2ed475f864e14bc49446d59b2e364c6d2469daa1247da098c42b0261065634e8147032a04ac293843f0a2213142a4469d8256051c0ca8bab02c6208434e419597c2050c5d5814702561b540ca8be314a24eec3ee87831772000c4d094fe832b0484293812b0a221cbc1e084f717fe10ec0b1932b25b24ee434786a50e2e000c2f0845121b2002c009808100ce06546b08ceb11a6325236acbe10256051c36a90cd17562944446875f163e0c446c4833b109d1d7e4428a510256051c5d586d5111a225c19d875e912f43345958da928961e5c9f6488594a204ac0a38bab0daa223486688971b120cec442489782c6238419d9425161a2c6444b8b2491c32cac686850b281122365e3888d17c60b141ad87dd0f061fec3b98bb9086216ec25e918729fe0f5c1dd488d8666338c0b1869d8d3a2e145e9889717711b5636a8be0910b058c67b8b1f1a0e141c6bc484f910a0d6236acbc70daa2eac4468a510ebf509457146d594a210c45d5812b028e144419990c90bc21b543af8be316de18a442793ba8ebf144419990c90bc210c40b1833b16de2e14314884f2af11b56095814717561b545f38be30666265428890c90bc22e64156835b0fba1dcc8c38bb88dab02945f3463f83a608ea139c3c1223e09ca179c63f05e64c4c26d918f0daa1b3c3af85f92429208631e943322c64ea417982ef0d9e20842fc8d528ebf20843af48dd861e12bc88a48d789f613f46bc402189760082469c0e3056e4b52466c0990045176e2ed8be682ef235c1a6833302421cbca3288cd26564b6435286ab0ef605dc0d6915f272a08d4ad9823a919b0ccc9959533119a1a9446948d79b16241caaa88d382ee1b543af48cf81c6045a45dc69b01c64b7a457c08f0bda06ea455c6110bfe13aa454cd970d111f0634d80e32afd17ee0a69486872b155c1ca40298e4600a4024872886db10f41b64005800a1f02233c4ff0a72430c96b41cb837e072c185436f887251620f6c20f0c8210fc33c85fb0cf504ae5f283db08ce04ac0f688af219a2d5c34e8f450fb241f44548be1115610ec29382070c820dbc49c48a98d3a22a2457ca5108ce07b45ab8837178d07b61ed8467025607b44e888af10cd22de39990f0915f1a7418988b706b108ae090832f013e3004185822b03c107b6233812b219a0d440f68143219a29445e3869d06260d643ee8783065e142461385e11a560204ab88bb883db2f1c0f6869d86762f9a0f6c31306b21f6483e92f917c104ae23383db0d3a22ec4678b6f21da01143eb87bb16ae068c1e085270672110428788af08062b8c460812101024e5c27b8d190c4617840f691f7015a2154310855702564242467c8bb08ce22345f08b57115322a4af946e98dd2215245dcb6f07b61a742338351028643b445bc7d920fa10eca3a88ab8bc255dc454c50517a5011644d90ec80030004022438380020e0a3b6c0010ed91f0600087c08aa300042a840058002001234ec3db08ce1a744548bc70a122234ab08c2691530d4411c8bc714a210fc57188a9065e2102454cbd319262ee234ec4670d3a0f6a446c33916dd22163ec879729c635e234eca5117c2149c18988850d3a1f6483e92f9178d22165e383130a1217a441c8c270c460cd43b14467910a223445d83db08ce084c45b84410a4e22aa233c8b707b622ec57188cf0882149c1e088a9115e2304233939691770f6c45b8ae3117629443f3878f17c22f4c5dc93e701c251f45ab829f1a3d22ee1ed88b711762b8a467cbe324fe2f4a45dca51115e230404093ab0f361e0c45d48c1a74e4aec86c48af8a4e001c57a88ae88cf5414ae4846691772f84a7f8bb88bf7084c6ff857f0646347c0d283e30c3217ec2d3940b09d61ccc13f48b795c62f1c45b8a50802b0c8c00a48b797a6159c5dc48ab8c82081c33d814d1271214e9d3885321b122a6220850f042a18349d3867d23ee02742e48854914b0854a7a48a38806104a44cc1a319f5159e046842b0966159a446c143110b0f6c0a08baa90a72bd495d48038a8e3bca3e8c54720851efe108899a8d3b43b441e8cc0889317c4047887310ea200c404885307bd09e619e8278818f000433f869d0d2e1efc3e087d1000a1b3422480c686e3083c1b842f785ee4222431d0c32bed210e21c842f1b050ad618c82b4901f08543f543db87b6051a3fcc22925311f7e04f899287b70f6c52887df04cd0f6e1ed87f9219a2f9a3fcc7df07b605145288be117ce0d1c3fc8367167a203ca1b8be3058e547a407cb3d16de2e64a4794a28ff32dbc21c8325167a1fe45f195f7058e16f441587830f621dcc061819d03ce428a405c15b1d091f7e1ed8e8f17cd0f6e1ed8bde8eab190430c43db9016051452883db101e2f940d2820f0a42) (ReplayFast.packedGroup 6 0x31bc4498c74934b30744498c229347088c06f95649087038c25788430a691dde1d88ec0847f12bc0718535047e1ddc41849a186de434a4cfc42d1125266e4ed88c4933314b498949978cf619e42e386f0932325a445f483b8a56458c31e847912f5057e41d815e931f230c1cc897a92ff1abc2e4872892fb2f2c5b5889f17a125ae21c896a895b12b4441461186621374226874b0c2243224bdc3c1087a10624bbc0392299247654b891c92e72f745c785d717f5247648e8abe92df103c924496d950e2ac44498aaa92d3048c92c49638782106489181d4911712bc5eb40979116025c011495b945e28d406f8a9292af164495d81e08c4f1cc40d2862692a724dc600494d95962afc2eb8a94928f077c0ee803d1171251629884431936416249bc517013e24c61e083f8833f24dc0cf89311a3517ce21c85f2926f067c49b493f820203fc0114937858a0adc66b422b920208aa498c2bf199d24ae1598c24925308d42af818e924f293c9458a44924b1374916491d95961a7c54a49178c464aa2488c5210569067e159819e921b08a414e49018c261804275488b9116008a47fc4ff09f62b02368ccc301d21c7438984908497300404f832f0242059c12581c7287a1b44a22849487f30fd49cf83f891fb323429d48f38d2e116a477cf631f0e042c80f48eb8e3e095c39348e9880652b2473cedf1a4e3b02470c6710885235e26e844f187d234e29888cd888622a664d8ee8912f12e42578d688baf038c2eb43fb8782100c27b844d089e43ac1fd86130c0213ac1cc8e570b5212421c0c3811f4922362a986ba911722e40f1488599363fca346c68d09d5213e018823a904303c4011809304751a36226868c90174e64ae6475f8f7e285a36ac09311991a161978121034a0d2445b932b25b2184630886b88bfb08bc37145db8de223a42e495be8ac3351c6a0928b19b912ae0d2821103b10fbe27d84fd17890fb6956930d0ac10956201827e83271a6c93886c5054e49f2077c53100120512065c8ad08724414afb40098256032c0ca8519260e4cac61795ef02820c9c5288193084a00241098d7101de0fb412a81090ebe57bc21786d51b090fb609580cb032a064c212800904260c9c6b880ef2656146461795ef0282294411d8dbf04ae130c25585fc81df4cac30b87190c7619ea004c193084a04ac06581950a3230bcaf7814114a20024ad9810901de2f8c1f686d517bd0fb65f1836717be57bc261868481df146498392130bee180c995814102420c9c39794650c2e171c1f6836706c20c2c07792548013064c212812b032a032c9958519185e57bc0a08a51047636fc00484c317c60fbc40584ab8bb612aa405c0b104ae1a121f7cdbf2bde0d9c1f786851a0a31846558d810576056c0478f128d0b10bc62682c7097640921f7c0b1086a10bc6ad4009825608ec06586170012171c1f6c6390cf5064e09581950196146461795ef0282064c09994d12b6604141f6810907de1a123afc0b11a0a31844058caa8d0b084c34246d5898612ec752468589861b5475243efa656146498383271ae209541098c2f28ca560c249871923360fbc6828c61195643545f443ef967a536c86395bd1ac233ac25780e31ec90fb60ca812b019657bc28c8c2f032656cca68810502664c1c0a083ed17c6042434284c31ad63a921f6c195032604ac06595ef0a3230bcad994d1020a04cc98394650c2e0fbc2e381090d0a560c1f6468586ce19c466c44ab9a0a318465584ab1b0117f66848cad18ca3614255c15b011e3c420c9c1950196050425584c303262f7c0ca82130bf912ae095819501964cac11d8327032635c412b82130a3230bc6df95ef27260504ac184930e32455c5ef8b3d29b6431cade95e31d49064e095823b032a05040c984ab09862f7c2fecbe30bb712ec7fc44ab832604ac0ca80cb265614646178dbf28ca185cac191570b8e0dbc1f6c18929b62cf21b7c013000e03c20c9c1950256032c28c9307028219c400484c317be365c82c400982561cbc0ca83270242032c28c93070bee30bc1b0884f2bde4e141b3932b0c060504a3280f1001206bc185939501df192c2608726819706540a08a5104ce22140ca8a510282099c07788a90256065428c930701de032c11d81931fe606b675683ed0211064e095932b0d4a03bc0ca8519260e161c528814104ce032c11d8081013e241c0e493a92ba6176c44b834519a2427c41540ef8256032c11d819502821464528836706c2099c98381d3032603bc21c8da72402318c16384c3204903be11d938b265604842c3872f09861b5482c83ed24b6156435480ee832706540958519260e032c11d938b03a60d9ca32836e81df130c36a91c11eca4094083810b1f11032e0ca80ef0196050452888a904cd03be0658195028204ac28c930710420c9c1b38193032a04ac28c93072702083c9958587068a0484193872f268a455c92d86b901de1a1400d81ef0955064e9c0932b09860484397824f0daa43748128fb51fa6064c59e40cb8ebe06544108133028204ac28c812114a25194995888d22ae3ab435293070b0e0c9c92983450e5e0d9c0d685fd001a032c9ca84aba1ba03a475e8c2b054a3062065c64b0d420614065829906ee03c21b7cb57167a50445c241ad8b0e099cae992530bc2035c1b788970ef6209c41581ad1002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd841b38063012e2bd420189af297a4c1402c88b913a5025e847803300da0d841b38063013e300428b8121078214ac10a80290ba624c4201816909ee25a40de844d012e0e6c98f901910aa4ccc38181cf11ea03a459b4169884a14ac9ce853108062744264836f297a0fec0c48b2105222392031c09f1802145c09083c10a560c8c398911d0ec21d8c324816707da1b843f48953090a08ac3098483288610349a181a700c60f941c3800e806700cc03f41658e5e0c8c0e781bf03221d24185816902ca551a019c1c1297600ca0c8c72f039e06fc1458f56806700cc8478029042a174a019c531028a423c1b3836103820934203842515ea048401992f30a5608541918191297a100c982805921ea44bc45c914f130e235c24a424da11e070429589d700664bcc10a8367297a269ca5e81908383423c10a80290ba601b42988145211e085401985312ace13cc27a84df00520c8c126842507fe0de40e99307095a07340e08cc303120a3c4e791d086f3137c10a8323027e0d841b384010e8a12b427984f51d7a52f40c4841b23a20a3c0df8378883713cc27a805d117110061b38361042a00f43a284ad06f23af2144c5d90b4219943284033806652ec1448eac8517271c3a4428980da00cc206824da11e085445441f788060c8c9fd8368838712ec2578d7c82cf0d1c39f413b868622da019c03300ff00a429884c928ba3fe2019d1f3211e0d84847852b024200a410a813b203247e40e18323006602040e6807f0312533c91a81f7051a0f1c246841b092e10944af407fa11e08541b38153134e0642019c121042a40648fc832302ce4b640f0840306160d9c0198189246a0a2414384f080670484201830b00fe45d480c852b006608a44748981049a42c409f839b283a1bf426e85f313ba125491494bc806705cc01994bd12e5059e10a86690e8a08ea09dc531028a190c295908f068e1d843738649223a0fb439881c3042a00a4191812111be0c2c0b381cd012604ec1b391932a3a272209dc1cd0052423c10a911d0a560d1c3b086e107da1cc416a823524be0a2c351813b01d225a44d3840119b1059e84783230e620d1c0e18121061614ac32186490ec2237c37386e1223a0fb410a80290f0e37cc0b382d5046a1a8ca5e880a8f0f070c8478323068e14ac32186490ec2237c88e83ed042a00a40f091ff06ce27220e1c1a9211e085429888a70f0e245480c9175028a423c0df81c3060200a419192d90d660d9c12f491583520bec48a94c9037e0c04847821500520d9ca3789c982a6202a453c189223a533a3c3c1c30352423c10a80290646229c32885a913920bec180908f0f0e06fc847821500520b544d689a713a1277e248848b22d2235a4e4d3450e9126b603680e8914f00a48478215037e14c488e82d5028a070c96c806d01d2202e4d384ac8f17060c3c589ac88170d14107832307c6229c20581831391082610788a703060822376c1850dd9076e10781a50646076a3c5c231030a1e2a256c4ad168513c60c491d1247e2c8480c9256891b14ac248848d10160a242d884f1298d1fa639887e893bb31cc6368893181512b64ee84ad167527765a08b3b16722d142f4955093b7516ca0d49d7a46a485c02c807a93a748d4837934e93a35754a7c8b430a72209c83e8b3126162d12376c6ed05311d3e83f92470e9d273e08089c9828a035636a813301fe03524bbd169194227220edc99312ee076a4e5c0e91dd2345464d41dfaa56077a4e4d5490205055e7d896171d65054e0a98157032e06647ca49c7849a0c2a4e0c93d037e23a24ddc14b1d79055e0ab8fb6936f083c0d283232546264a014c02923e5250675289411d3926d62a992048d1713c43454069834a537c0348033293126be60394f906e926a609190de91a7472427b4191ab860dd2014c02903224e74a768884832300a4a3292d903a608ec9ce94ed22ae234a0c4c191260a4ab40c4930d28ed00a684780290ae301b42b84937895e12e45db4925a03245d435d92750e4100a60149480919b13fc27d8bda86eb2d1c59788931681093e4d48b6c84970e6c2484029919a300406b908f06c2145c04f8375059e0dc409083230a560f04014849700da100c4a984f7249211dc212844508e2092c0c0824f01d2568c9568e56849f14ec4158773104e2044a7c8b3b08b2116c1bd868f26661c842f085b70cc62d02014cc010a2e027c090840300524d0c127912126651b4629c84af12a9180626e8925251a122a1bad08f0646233404f8c0106ea06941078d1f0b3707644d2859a86eb23346008517013e423c09089ff064614ac1e0836f136a100c49b84f7084a0f9422688d7266600f4300890106ea46a41cc953d0846434ca6786d1135d0dd630983c10a56100c27b844d06460d9c1b0837508ee492c23891d1038623d48d6868a86eb0dbc29583fb21a61b7c1ba49b59b1e2bd407849b3a11e083c442c531110926960ef858b03b12336298806d11990dd639187270b021aec2af8375285634e2442c443110925cea0e89a712e6269459d49b1a23e539a4d7cb3b29f226944b949ab830604048d6468b89de1a2c185491196f22ddc5b18b7312222daa4b9cb3b1812175c60644e1a83a26a44be897309c2224c4138b8913fa2fca45cc0ff11720a324d4cbdd11262f5a4d3c439085e313a4d2c9a50bae) (ReplayFast.packedGroup 6 0x1c044ff87452b221d241b9874fa6122fea3a4c08d0e8a564402c894910561e0c39f95688e8b14ec4158783104e41f4847870113fe016404687450dca1cfc5af8b5116aa2c441be8b4b059e567c0368ece8e8b023402c853b0e07209c83e94228e0351748478e8f00b2023427e853b104e20ac414907d0f061fec3c887030dca091c39f870105051cfe984808f2ae22f02380c6bf16ba2d7c5a8930b1696060407b8b5502320df438083ba8e07016404695d11482205c52c428396ba0a0c5a646eb811e5612372cbfb25ae2d82370cbf325ae2d6a369c4bb17e119a666692d718f1192625d8cca8c772fec5c7954317e918465f98b890b5b175c5eb442797f22fec3f18b8e81eb0c7c07a41898b5a50aa07ac31915ad025e2f485ed16bd023604b908f011a47cc96c86170c7203d20c3d08f25b2185c1a092a90c4603d62e3852b073203d40c49583030e19c403d440b86ce03a204bd45d012e109c2178a4a812f47cc96c8531099241644708ff8811b184427e808d1116225c4cf84b9095e32da046cc9b012e1844298853b104e1e5c02c8443128a389420584fd014e02347998649112618ea324cb010c91102e295872f0a324b64995877b0d4a24bc205924920e50236053808d1e65025ea2e80968ca310b42178a548c9328dc9aa8a7e8c7f2d6c9aa8ae6811b18fc046808f15f918fe9b48a2c8c772c1451e80911509184684789230a3247ca2f9c03f0e9d176e16287c08bb30adc3b5413ba2ea04ea179c3171345096612c88e882ef0bcc0bb45cb893232222cdc343130d15b624f88a088670cfc2194287850e31aa2a5c05901dd13d636986ea89e3013c8d344ad841e50d2255c34911f5123629588e4890b1634a9043838aee0e0a241c4a522fd10ce07d898a8837149c9da440b8c2e240a200c5010a6900865e68adf00422f421ffcbc10f0a2eda1fec33916e90fb619c8b7280fb01f40d743e5865a15b43a5437994ea2a241bc8a8c878b12bc25d8da08773119c96b85f109a649aa00bc2ab002d0de62908466851b0c3c43042838a420ff213dc4b92ae213f43bf8783100220ac976424d956a2aec3148a888457525c35784ea83af07043d4417582ea00f401c823a838300bc42741918a564a2209dd01912150166298908f00b2083c191834506d204ec0afc20f034a0c8c0c8413ba11e0164298820f06460d141b4822b02be00549b9813b0499057e02c822b211e14c49b9820f06460d141b481a5005219040a287812ab60f142af815f03ae0b520afd08f00b2083c3208619034a0d142988145078a169c33d84250f0200a44cc95d1057a057c29c413b816e02e40e0813a845726cc02c4167834a1e2a031ca57148a4c2c52c405980c6423c02c8215005214c40b3888904562ab40a2878111fe059452d422ba11e016410a88890a620c8c4079497059e0be417d8145287655aca6a88c3292e06242ed85c70a95059e298814500520164847878111fe018cae881670a6e057e413907d02bd059e014959082cb295c9a38a4682bf249c52c4063a11e3a3c02cc0630a62423c02c815f03120d0c191816506d20a440a2416583120b2430881890a5648d414182810929057e02c8029211e018c0c48343223a14c49b9832311fe0de40af816502ce568c20194930519059e031908f064614c49b98189068608a4a1e88a7223a48d401483ff0839059630e894d152e0b1c819415fa11e018c0c483430a5648d4298937306460a0c140827b092a50f427788a704fe43d49cc405980c6062488e92350a6200a402c939d1b16568403683b91936110c4b6938711cd01660318189211e0b34191953d0a624dcc201816503121b7c88e852b246a057c4928e5700b246748b2818d111a1c820b2c2cd0dbe0d0c9b98987030205140d381bf0ab20174471415f83121b7c88e852b246a110c49294870832107427683c902bd025e298822a80c714c404b8063099200a45568ff880c7025c847836700c60d84298937302ca26b40b34291a73a0d8496c87450c7d059e9ce852b0052423c53783ed223a1d8c4918a6102ce29a428c82b3299201bc5178f5c80c7423c1b38361012e00a484785310ba601b455694bd07ca0a4426480631289025e04b8401273a2212200c097005223fc84789ff0a6222140a2895307ff10940fb409780da025a1fdd2d90289025e1fd908f06460d841b3853126e6025c4e58443180205121fdd08f13fe00a41bcca6909f60de21f6ca6d14be299c53984fd133d0f96a7c8378870f18a4506437994ca29b452f8a730866224a148ca6514e229b45348a290866252a145c78f0f22204441492cd0a6908ae64d8443099241620fbca551486224c52d41698dca478207ac6db0b6900ce07a85ca8053423c019820f1bfe0c8c1a28d1f02d206940148531045605140eb82d504aa423c019875502d1075e68f8345041e069419193d503ee075c84986350956247c201908a849b0f8c31d8345041e0694191822b08161bc416a840327f508ae45b940505a905a684780331a3e083c0d283230a6205a40c8c1451802027c2cd413b8646069409d8345041e0c2c13f81910c32269432341c1841e38020c8c14501321b544ba822f05a905a64d9803280ff062c95685a70ced00ce019807e812f52f44e080e8806714c40a2806d211e085401485d300664e7419185310242)) (q (ReplayFast.packedGroup 6 0x293425d84390a76209c3cb907d26821a5456f8187179d1ade02c808d017614848f98bcb179a2d4c52684bb1a9e10e45e7853b0ca3091459c448996a60bd45e2408d891202344cc863f81762f4229cc15b1d15122604680bb0a72016415e8213091114e629c83ef017617b229cc08d0426222429c45ed979a259c5ca453981760164244cb531702217459c43c595be46845c043bd863a1dba1dcc48908f61c7a176c2a5119d0aa62f682a884d709ac176434d9456468453b42a9861e42741728576847f16242c695f882cb51940a240bb8a62051c11f842f011a02ec1a6852d00b214c44ff9313077a059404b82a9011e0ee41e2949b12310aa62988059017608fc0b2808d0a5a4c4c1de89ff085e13f45ae95f7104e41f45ae809716be0aa439c43bd93fe10bc3698b5b0a76023c41383b90f2e2fcc0c3863e847f02ec0468531028e14b402c89ff2626295c52a842d2bee209c3cb907d2b0e061ca114165830e0512060c9ff028d02ee0b286510182059402c80bb16c2296c0478bdd095e257a05dc05909fa148429c882b0f0608fc05d83bd011e55c488b8ba4877b148429c88310fc22d3c9f28b2c8177016411f84fd0a4214e4415878327a6016427e85210a7220ac3c1823f06f213f4290853910561dcc3c18059165a031437580bb0cc616fc5a840bb8bc202ec04b423f89fa148429c882720fa1ed43cb8a552b0e2904a1185ed28ca293c522823f147d03060b2870102ca016427e8531104e20ac40087830ee60ef421786b716c203045fa46b7877a10bc41587730f06209c400816509fa14c435b80c10d6e023402c882b0f061ec43b988290f221dc41de842f03ca0f7a35bc05902ca20ac3c183bd085e0de21efcb5d2bba000459643bd90561dcc0b2805914aa290452b842d0bda4a7c51f40c1811e17b41ef80c10cbe0ef405686232acd0916414877110561dcc94f85bd058e17843a4416589fa0594368842f2ba205ee4628a4e82cb05948f98059011a14c4415878302f6051c21784fd057a06469e98b6116962cb45aa8521108505ee413907d0a62508c199932b028e35c4ac8871b04263fe20b2c4fd0eda14c40a388290ee2209c83e91f300b20234109832502ca10942178aad14ae508c320867b265635c42db868f02f505968f9808d042620a43b8879110561e0c413907d0f86016427e86b726561a3c0b28191048a0a0e9e98b60848b016427e93d32bba0a0a0c8c4fd23e6209c3e188290ee20234109907d10561e0c3c886b70a324c1c995868f02ca180c2f0880102420164444819116c214841224191811e06441ef424580b22d2c596884316a9059602c8aad1482296c52b8165111228fc522824501c6293a35bc05909fa1b94a1186b70a421ea43b58283268e205c5fb47a98a420d143cec79d059208a43c793d316aa2d745af82c724ca4fda3cec4fd27a62d745af87e316951e3e5a2846716591e2e1a491448da31b4429d4787944e0244520476d8eda574421789508edb13f429b8539085e2ab2380c4fd0e022544290842d17e91dae5a6846717411d8e1558b9e8eab553411d474f86762fe211fc31502b60aec0db82eb047d1d264b28d288e8b146496c877b07c9059e20181668e7f0b2c917470189fa4f3c36985368d6f0f1496b95dc8a37146c15d86b68dff12bc25d8d008d2749c45ec4669972e4d1c5ec4649859212b2316d26d0fc507a619e817903d11006862840083230ef40c84577a6aa0244a1644b1823a1e7499a4379a7a62d6a112c47b2359061e28c8922811b02345b583ef011a423c0c391f3044a0de44ff8bd086f3070c526837917a20b9c5e7437980b22d4c5e5824d8872220c34a4225830e02343a88225095e25f4559422586821d44954897d0499061e046908f1d1e2f4404684b1044a0de48f9808d030e2f3a112c379011a0894258c4af1789089652686fb0ca6016423085210a6e209c83e8341255218b431582470e6e2d4c4908bc50dfe2ed424386930fda10d42bb83830aa2257c6548857010a022405786cd018f031c112876c86f302340e1908f011a47cc747837900b214c45e68bcf25b217dc5e284c91ff2246c5da8b3900da12c21bccbd106f20c74224c521179a0edc5e2437980b22d4a0bdc29f0e1102360bd842d085e29540bd842f211e02341b9ce8f14b502361b9817b085e023452c831d0be256443f6437382f610bc02c8a4084f757a4576417b811a0dcc0bd844906f2023c1dc8cc70bda09ec65d43b989fa0ee21bcc44902f60164046908f15160de44ff8668889305ec02c8b4882f70dcc046908f089205ec32489ff0e9e27fc02c8b608c93423c046837302f6192498483c50a7620ac3c1873e8c9301645af95dd0a76209c83e8b5b16ba17a489482a98d2e2d520bdc44900b20aa432489ff15922b3c54295d102f5192602c86490cd22b2c38195f68cd34b5c43a8809155a14ea324c05915062a04afb882720fa44a434b8a7c8893016427e8521112614e4413907d0dc10dce02c808d09fa423c1b987450c9227fc3808ccd0cd2112463c4701a11e023402c83730e8a2524413907d16924b5c5bb464986e60164046908f0e023a3c32488830cd11d1674783788e030dcc02c808d09fa148429c882720fa1c0425d808d00b20dcc2908b49102e2dda380ccc925ae31da1bcc37915150dce02c808d211e) (ReplayFast.packedGroup 6 0x41418063011a14c40e284a505ca47cca3284c30612041c7c4834d81f6291a184d32b0d624b64090832123ea22242ee87450cce243a141c0630506423c000808d14a20b9c172c4fd0a3e129438185368507018c27e808d14a2029c28f84a50a6e2094413879710220d349aa806f12b628d46f18f0d1bbe111c1e78458837f06fc2ac424f855e3e0a11ece8f0001018e5248001219a018c000808d14a20d1c0838a43148e28fca4780fb082d018e52480630652000416481c5114a08f40d3868f05ce13f4252851f0a6e209c83e8a55252629620d3c34b0e620ca411481210616069ca1e82c9294a1474007818100ba43ba11ec00100c6071411e94c9061108f619482c909fa129428f8537104e08a411e4209858e082211ed599144d018e04691f314a229240009437000213f4252851f0a6e209c83e82e700c50826414877110561dcc2de90a328aa49ba0e2c08d14a106464d480f08003423c00091f3011a00240c88a5b094a10bc27e851f0a6a20ac3c18282832302348f9800909fa064452d82e5041207145a384fd0a3e129429b88290f2208f20e2c371059e0234172832502420d0c11494a5287650f4325818111620174a679155020a097400c8d8f080625e491a81c5294d082625284fd0a3e14dc4148791049e10bc27e83790a32560c983932b0d1e08221bcc4fd0a3e129429b882720fa18ea172c009002a147c2528537056b20a43c8824f968e08f60fb8ba283232d1c11e808d23e6002452d8191085e13f428f84a50a6e20a43c8882b0ee607dc1278d331a62091494f85e91a69093e0468009094a14c416484c317f20b1c812423d811a47cc52d8009032213f4252851f0a6e10bc5a3882720fa109c5fc824517e9064627e8b470322085428f84a50a6e20a43c8853103ee2fe45d182c900d107de07d816483231e04252851f0a6e209c83e842680d30b1c2638fde800347cc11e81f7129220ac3c1842f00d213f4000824f28ca0642127c08d001213f44a4882520f610b44158783049e4a9416d82e5129220a43b8879110561dcc3d88783104e1ed42178379115e0f7a127c42f27a62d72000c23d011a00240fb8949104a41ec93d842f00d2146427e800128ca4c1c995868f0412560c2994209841e074c11d80d70906093a000c0091292209483d927b10521dc43c8882b0ee61ec43c1842f09fa12942168209173a2e7c0008b3284131cbc00482b50187030c10442b5885a12945b98b7500020dd211ec08d001207dc4a4882510561e0c2178069094a14c43c0823d28ca0ad2299cb7b09c32e5c1f1c0e309050ad621784fd032108f63c0800920f608f41098688847b4f4c11e41f7811a13f400484a500d2148429b800926561a3c4148771104e204451f81f714ae1b0c163870483ef5194522956f149d066e365881c80d301a40fb842f011a002427e8521094a14dc412907b24f620a43c8882720fa0c9409085310ed60d0c0cd85550dc2224c04b83e3059a138415a822922b6232c95f899d04be035c12c81ab001e4b24233c0f702290ad621784fd0a6e20ac3c182b527a62d7a15ac467056a2d2a270cb4908ce2dda1f1c4c320c5066e27e808d001214842528537104a41ec93d81f7085e01a43b5882b0f060c941f182cd1ae21e3c9e98b5f16920d0412387570d7e066c5a58229030222c41bb805d22aa05c20cdc537104e41f40cd43e389fa02340048521094a14dc412907b24f607dc21780690ed60d0c41487710f2220ac3c1882720fa1e7211ec6b716b9066e18c819b0e7901a60fb808d001215c4034823d06e210bc27e852107c62e345ed884316890f8e21784fd0a42023400484a50a6e20ac3c1882720fa209483d861125f20b6c3ab862307c6030e05680c2847b15c40fb842f011a002427e8521094a14dc412907b24f608f45ce889316c908f6046800903ee15c4034842f09fa14842528537104e41f4192812106860b3411e8b7316ee24442f482290e7250f4a1d868f0c9632140c088b100ba041211ec2cd0a42023400484a50a6e209440d907b064a04841a0889f048e1d5c35f862309c206044588bd701ee01744dc810522aa0e446c7946b0806522c2cd81c5027d01a627e8521094a14dc412907b085a08f41078345064a01a4756423d904e41f4412907b16e62ddc11e8b74885b227ca588bf083ef023400484fd0a42129429b882720fa07dca11842d001212942998a5483ef13f4290808d0012129429b882720fa508c046800909fa14842528537104a41ec93d8a47011a002425285330a4213f452c8a5503ee0ad43248a448a67002427e85210a6e209483d927b148e13f42908537002a209c83e882520f6295c03194b10c92290a11ec73b25f1079e1f1861903b60614455419b8a6620a43c8882b0f62262415d8ca9047a079c0cd473b85b64a92380d4a9104906de18a82bb02b606e40db808105d61d52372d27b16ca52c45cf46d38e4e0a5c14a85c728551adea588b48895712a4361824682d71b7c1a4812106560b2c2558229292e1cfc4d5915b09d603fc465873b02d6008c12f81ab04b118fe187830d18fd0236298808d028d00860108ba682cb0abc08c408d811a1adc4ff863e811b1adc02c808d017614c42908bcb07de2d4c5268d4f08722f3c0b28bc50da32e044218b388d6f1adc02c808d01762f2c5e88bcd16a6))) (q (q (ReplayFast.packedGroup 6 0x14ec1228b2e8d6f035ca8646ad89760932344c06f128119467408ebd021639c2324c6af03a918fe223846d81f61b2423645fd81f61b243bc8824893f05e424f44f3925630ea251c6c91541078e25185fc818f14841db408985665372042c081011202140f180230086031a233c721245656e21e1c4ff0d1e4afc06b8466877f12bc126414f8bd625aa097c6c30d962a7208fc4f30785047621c8ac32681021e0d1831b0df61184280811d0e5a14841a0945d2552091c9a385370c561b0441288270f9e1e5c097812d010e03643b4814f077e1e2417a811e8c7713ec65f4611a9e200022fec6c3276117b6196944c805f00bc8ac45158a2a4dda25cc4b9193d0e561ca845086f70dec61c45cd86f645722b8ceb31d6e0ebc75745618ae215822bbc2f123cd15c62b887771dbd15c61d683b31d89158e76f8edd07563b422b0d5df1db912262448b588ab3017c082455596b212245c3454f8b0e4c92148d4b5052114d618d8576893f3f24986900288674af41fb85630ec10bb621980fb093e0bb2299c2c9045256742e694b70b4622c228ec5070452483c12f80d70d1e282227ec801262208ea266c013000e563a263c4f7089a191a244c15b167d086624f821888930aac224417586661464970817488930cec41943ef8c86231c0ea86e70a9d0f6e22388f2879f168401943c5829a107a1dac5c90c0e19f2184c8c3132d092635485f8846b08a413241e786064c3c2c383270a221cbc1a2820f034a347c6ff86e300360504124864703ce08d4005954b136d0b9e0458f068523439c0f0427985b21e2c16b423d834a0d242fe41c3994654420dfd00d1e560f4c80f419b8b0a0992034c4bf0dae311c00ec6d7003900060df819b00d20004046853123e651940e184c3020e00240618f88837f14c404683db00d200045ca8bcf09fe06fa0cdc0210a62066c11e82e7028d08f6847808d0336002425280690042000408380c3170208f47c48b95054a3e0c38a8d9c837f12941418b39079e20a20cdc069011a041c0008bc7018601bc0cd8f4c818703ec5ca406980d20ed48f98001011a06fca328bc7174e0fbc5e6851f018506fe03483b523e604840108731000202341e28bc7174e2f3ca0e8bcb0506209c418907d0fc21a548768b530fa62daa034c3b5059247cc01083c5286e01a418482910f4d01a601083b523e60cac09091f5078a50dc1648001011a14c413c84a5179a2f3c5e5941d2bda209c408907d0d2a2d4c0d3868f178a425459c80d7037e01a21dac3b5211d0f16a3c8020876b0ed48f982e700410ed60468001004204aca1b823d89fa2e020cdc19b1616038c58e419b81be038467a40fd9d1e0082061c4bb058a3122010c00100422f42025c4a50a420cfc365819b099a4ec2010c021009600045d383ef050620c43f093e51671012e010808d03290086000808d00422f1c00084a50a42012c266819b1729012e141870117290086010804b018603f40008bcb07de129429080010506293421c8bc50ca22f34a3286d081fb14cc061c04b000208f45e5959715be0a0c412882720f61e5c45683c516d619242444021a83a00040258021076a2f2c5e780c301fa2e9a061c0010506209483d88ad16d62f3c413907d0d2a2d4c93d8b9510561e0c52684390806030a1dac08d00120086591804b00020ed456f828317962f3c412882720f61e5c83e927b115a0f144068b9516d62d4c3248329088600821dac5210002023458f84c71b0d012e1f7804a833749ec07d819a809714748f9804b00020ed42249465047a12941418a0b10621b0c3f093e518a111261da833b0a420004a76863f122614ca1dac333000202341da946500120a0c412907b174e17b45e682c9296235c45b543b5800202341998519001212941418ba7170220a43c08d250ee21d2c5ca868f0a6a0ed45e6404b80022f442248001011a2f1c252804b179d14ce04680088893112428ec00117a111268f9851d000202342248009094a0a0c412882720f641f493d853288cf129414188290f22091c35f8467247d14ce0468ba7179e2e5415e801516d62d4c12395d90d7e1a3c0c088b12b9e2bda224d1f3000202340048283104a41ec5e78bcd254a0b6c224451d80020234004851d17020a0c412907b24f62e54141882720fa14cc29acba716a60b3459c82bb02b63a5c7d24533802a158228ec00117020004046800909fb2f3c44e8bcc882f518c20b44c7933635e2221c2cb0ff106268af89f503122c6a217c323114910b6471813e884f08a41a586d90596463c26086d2882f0cb435693af059608a479a42ed8f1a0bb21efc69f2add0f3e3c881f686f307dc5a242838a3e322a000c151000109e6046812a812f03ec13c40638592483a000c0630a62051c000853106f2025a11ec08d01dd025e141842f09fa0234298812b0a3e129429a882720fa08f42aa86e1012e110c82e428380020a0c1e6c53106f30b9c0a2428380020a0c27e854b094a10bc28f853510521e441e680010506152c74784fd094a10bca1b92f306f2188c2f48918879b2d140fb943717410de6252851f0a6a20a43c882e5973a07dc5a0428380023a3c27e854b094a10bc28f8535068e14bc14180011d1e152c252842f05ca17a4a5c891885cb152c2178bf1079a2f5a141cbf317ee08261048b44838b07dc5b24063a11e) (ReplayFast.packedGroup 6 0x21a063c283104e2044412881b08c214c42618001094a147c0838f8901f64e445cb83b707b6057418e80d7180209d2043c4610a62130c2528187034e0b2404384ff050607a48128825058e41eca588b46810f061c00084a5010e071c141814f018e07a4412882720f61e5c40894b117ba0bd4a6c82e916c1021e0c381a70002129406584fb010e07a49ce811e83d32fc41c38bf8823f04841a1822900020c8408f85cb10561dcc3c1882520f652c45fa8a5b087210220d3c1a717ba012c5cb41a7894a147c2e58447104a41ec40d86e517f211b45d1418780021294190851f03d213fc14188271052204483e87910ee2061c17b822905924a6412c81a715ce2b84574869725fa2b420d3c4a51802069c06b868f26522f64a868b3a84b308a439b8b5516ba2b4c1ed81210a2e035c12c91f485ef13fc14188251036118429884c30002129408382f702ba2e5c07d8f8882bb129428f844702ba2ba42368ad885ef147c25284ff0506209440d882720fa061c13a88290f22204460080d705ee2f646878b9685ef13fc25283db27223e2213acb5516ba18fc5a641878d2a0c740c341e988c214c42618001094a0c840f482c90ffa2fcc5fb8533168a0b1c8104259827e48c42b2920283d30004252851f0ffa23345fb8bdb17420a0c22385fc81df1304391402b805603ba05dc1e915d900ae01583cb017507a65698aeb15d22b841de8ad8829f2bb4573937f070d04761e0843d0a5625ec9cb8399011b15bc9cd408597e629645af811d15d500ae8478189005602142988145126e023428b814f0a2a23341908a0d0c4614ac21e83c1272e0fe409f414f8a6205144ff8a5b011a0b3c090851717ba12bc21e83c1178610d40a78b4700da3b747598dc508ee4cb415783612b4646b45d1414f9fe237f475194bb26590216046851513fe0b3c46680870a62051402c86fb011a145c0de81e9010a222cab4814f2b2102162908059011a0e1c1238a0d0a6e24ec52a8b5b17ae1664315882710560c7483e87830fda14ac1e0873d0bc217bc2018bbd0d1e19fc1c1855112d210d442b80c519521b3404080ad13b602120f4cbf517ba2d842578274810f2fcc52c889f17f500ae8478189010e00aa0c0cae90a42266c5ec40eb863a57641db868f15c20bdc5cb408780b20234af781891d1e2334a2e808714ae2d745fc8bf7063a148450687ed267a188c2f0825915d1021e0c4808d2bde3a3c298805926e651744668321010e2d844b38247141a03ac5a64087831202347478181063a13fc25d8059064207a411482c9084e14843f68a0d010e0edc2f0862304b22b82213cbdd168e49fc9408aed10e206f43c886b702e107a6747808d030212ec29881e90c4650e457a91d509923bca0f4c31d09fe28345ee8b4717464a0443681e8830312ec74780592bde0c8452c8b5f17f6148499e8aeb024223344b38247141a2e84075c6bf0c460d0c11488b12872100ca4a40c797ee12ec104402ba3e6060402c802b018e2d6c5af8a4101d62d82063c8cd28ba032c104831d04ea2fc40638bf484eb0e1c1268a5a84132fcc1c38bfa8057060402c911d00562d6c5af8b5d14822d3421c84bb056614ec414877116aa2d4434b94568057023488e852d0302145c09083c10fd2111410488cd063a1caca2e81a3084e2fc452a8bd7173a4a041db8697067a0acc435887110ea13543e792730f22204c3b888090d8e09d422b845b0e1212e4a7d802b0ae5109e18e945d034617ac34a824d10e221cc43a8a57149e204c3dc88090d2e06ecafb8457010210942e64209a8ba0d1c5f98bf714b210e4104853a830f2fc41db8bd68303061c06584fb0301032e5eb8bd917ba032c5274181a8ba1cbc0468517024214c429583c109ee109c1a0838727624aa45f886bf0d8a188c5ce859b030222c42648101090243d4246807a884f02341e0818717ea296c5fc84392bee20ac3c187730813000c5e194ff0b760204204866286f714845fc422ba92e1b5c31b88050c6208ac27585c90e3d09661e0843d0a56145caa2424f887a47da0e3c50109f62b820c5d4e3144d03f6af780fc83132d8c31d908f0002062428a853116ee071c5bc852104b214545bb84ff059e0c8409081bd0a2e062c5b784a50506012c4138b6510220d0c1148015023e208c0b88b4916da035c18e844708b20dec3f6418b8242148427f82cf064201645b68b49095e2314413907d090e1a3c0c5834304521b7c877923f04be348c390418b80b20b3c5b2833f27621afc39084670b8e48ac3f5806d0316102c59741c7859e27fc2138b6f16ca041c59780fb049d06260c48b790a42000428a8b77038e096656a899b16d9071e290851516ee2dcc16783210242290c3568d4f1692152c600809f00962db406b80e716ca120c1a182290d1e50ec12f943d0806071c0e582590c96251c2b591e2838b13047c44189800214544ff8b7716de13fc252828310521e4459781890389109e88e84268d5b290c21c8b728c77423c31d853116ea03f40a295ef16ee1ab4a788b488d5b0c747478b790a420edc5b6463b800247cc3608b750d5a152c60084bb0a3e18ec06b8537104e20445bb83db16d918ee27f863a8d5b2ddc5218b730d5a2d22361c76715891b065ba8a4316e612ec21c853b104e1e5c3608ad526824e745a446c196ea12ec5b98a430872)) (q (ReplayFast.packedGroup 6 0x47478b8d148a2e2c5c484bb0872093429d8b4b104e20ac2a588110ee6147c2dc8059000a300406b82e91705001625d84390a76209c3cb890909fe2b5c07a86612a5e04b49d585e70bc61a4406e80d90106001202cc0af11f900960008e8f0a62009402c812b094a021427f856d050620a43c881451802035c4c48b3a810b016409589c5094a29645f98aeb168a10e460082bb0a76035c8814025868e02144ff812b0a3e12941ef84ff0ada293c14188250f960fe40128b490a5e50dc3b0809716990fe614188250f963a3c1a38b730a5e50dc3b0809717390f7e04289ff025612941a383df14b210e429d88250f962ddc29794370ec22e8404bc6bf012d0f7e7478bf2810b3a3c04283df0b5a0fe421c85d708022f621fcc0010a2e04841fc85d7157d0fe698588711026071422288bb149d0f7e0428e8f17e629645fb84392bee209c40880010a2e04840e2844511762f6a042ce8f07be02141fc843908022d749f38ae88803218c98543f987f22a0451c87530d290fe6a8d8a26810b2fdc25d808487bf3a3c5f98ae72a362fc21edc43d0c7a458c9d495030d9e15ba1e5c40128bd09ce20385b482d705ac13943c382b650440368c3c827f1af4933813e877f128c56643bd8f321e444c443b7834612c21c3c27516590e0e10885d486f72fdc5ed83798a3e231427d869b239a55ba1aecbdb0b962f9217bc3492605060628281808523494414842e98a0a0f6a172c50729b1072e20181ca85bf14141ef42b5a63a23da145c3271ae108f6091823c810f08dc043402b846e00aa13dc98500dd09d627d884284db13ec145426b89b61802123c52f12c50906136875c80371ccc00d423f978209345de41e5abde08fc1c440eb81d62e5a0c9cbfb17b62fdc0c98ba0830f0c540ad8186838f200440884d68387281c2e541ab97b222745c14187854609020c0c69f251644dc22f416b887a34ba09dd20b02761df20afcb0306b9009621c802482bb14ac263931e81f31bac9fc8b5281d71a4c5ee40bb8a62051c05d8237010e0004298815f0959032ea68823a817702ec00040c78a620b7a05dd08f01f208dc04382bd28ba03e411b80870426222405d80cb01f208dc04382bd01d6031c52d8bf902ba21d440484b91785031e27f8999018e00220aecbdd267e2d82075c0cb09fe03e411b8087057a0f2c32981e50a4214dc412882720f641f40758bd916ba250c5cf831d2bb20cfc3f692a9276217942cc818681d749c45cb933f169902ee07c8237010e0af4a2e80cb01f257bc07c8237010e084c15e80bb04d208a43d082c901d606045fc40eb89fe0c8413d85210a6e209c3cb907d253203ac56940bb81f208dc0438345057a50cc05d81c724fe0dec4cd40cb81f257bc11b808704260af45fb815d13321e845f2810701962e820aec0f92bde08dc04382bd17ee084c4448bfb174223344b340f9800214c40a391f3037a091c0e18237010e05745f98b5b09fe05ac5f084a5050620944138829103641f43c880f905c905ae18e84ff12760f2c11b808703ca27fc0b58bf511162f5c5ce852113861fb419f88270bca4aa49d8907d0b32121c0c3c3830c5d05768f981bd048e070c11b808702ba13fc0d58009094a0a0c41288271052206c83e87910d2a03e40c381f7165903e628f8345059e0cac090822922b603e40d341ab89fe06f428b8237010e27fc0b581ab16c229045a6843904d506ae0d595d1077e25520d5c69510ea20246a7817a82bb06f411b808714b210e413a8be50a3e129429d88251052206c3c8815d06f22e820aecbe5068a0b3c19581210452456c5ed80f991962bdc0ae8c850f2606ac01186bf01f24b2213aca59087206f428b8237010e27fc0b588cd17f62e84135c7a30c460f04295840302e225a4a03931f0045091e123800084b30f0445f83990a56191c21142478a2a070a104c31b285a575a0e3c1c70cd22f720f4c06d0ca1070e29884c928ba57f20b8c52b078226420aec4030f15053ea8881c30f4a12da08fcef11cf611a476940e78c8e083206dc00725f5021e000908f031200ac04382cf0642118429880db0452039c0ae81450a2e06f441181710f261d349cd40e7a86e08a41a180010a2a0b3c252832108c223341418209104a209c94c907b01ce047c576947f15cd047e11482cf28760d0c1908121180250f4325879281cf0a0c413907d01ce2fd434a8b6081cf0a0c413907d104a41eca3f8b5b0786576206dc001211e062401580870a2a0b3c29880e7029e047c06d815d842a203c17d956b0289036e27f8283104e41f42308107094a14c406d8b4d17465764123868f0d7e03ba06dc4ff0506209440d88270e56147c19e804b01f62f745b080db1bda3e0c0d1831d04d5053e5d0804b17f5047e08f84a5119a0a0c1c382b481cf3a3c29881450002021c28a834722121184090851702ba053c60080e708a20716398852f0841053e0008515119a0a0c413907d08c2041c2528531029e061a0d3cbd70d2a2d520c3cb9d0d2a2d320aec461020e12942988ba1029f03ec0e2411f973a012c5fa40cb81f60acc7bd83671f05021e00084a50642021caf788cd05062094413907b102241f406581a7068608a4164811f2532053c5748bf907865764a788b5c829f147ca58827b17ba0edc1ed831d01ae30045b0411f97f612ac5fb40cb9d1e) (q (ReplayFast.packedGroup 6 0x9d60008c2c84db00045b8426780022f5212cc001177509360008ae4848b00045e4423f80022e6a107c00117d507be0008a5283c7000464141c3800233f20dbc001196106ce0008b588357000460241a780022cfa0c9c001161d06260008c5682f7000457c41738002310a0b3c00117d905460008bee825f0004676412d8002325a08ec41d009e241207fc4bf277102163038dff010903f6885803f118103d62bf91dc81df1ccc39a84ea81d74bfc1578a9881cf144448340d985de488a063c411249102ee0008b86816300042aa40af815e317434c8c16815f1a5c34d8c2081530004689402b800200aa04bc00104cd020e28295f280b3149c27b402b98ce099a012c001016100861a88058801b04bc1df40058d061142000d1f300020014010800d0f7e009405d802b171e2e0c5a58521067613ec46e402b8002003401280bb16fa084ca40400d8a62482400080bb004a003404b802b0a4200140108b8916fa353c0638b4a801b14c4904800c80970f048cb400d804a02ec5c6800500420f0404b8083004a145c05d8121000214c4397808d02ea012c295896909ee11340a380af001a03bc16695832a6606141cc82590dda070423b8003081602a460940af8a42009405d86ff01b203aa025c001000a0084290802501760024252804b01d62df45bd80af01cd03ae01280bb118a14ec21c8cfe81cf129406cc0bb004a2e245c58439048a2cc204bc02501762912041c025017600ae0028b8e804b054401585d7211e00040128213000a00843df83250a2e02ec5aa813f19a62cea015c001004a00140108029211e009407e80d9001234945d0908f0002009410983252a7a002407e837a80530484320802a804b036429080250052175c04184a50a96222c6a78b548107423c06c80290002001401083190fda17843ef84ff0a4214dc413907d0bae069a014c93701b21484014808317ad00a6012809701ce03ac21c853b10521e44014908f01760014010800101de2f6c5d08b5f01c60a94a3e823e81df14ac1e08325068a145c090872f001a54cc27b89690abe1b6c326839904b21a2c7a1809b03e2277c249836881d700140c984390a76209483d80eb000a00841e0852b01dd03ae00280ea81df0014010851702421cbc27b84450a76209c40884fb01c61fd422d40e7804a10e404b80d90a4203bc21c853b10561dcc84780050042145c000872f01ce1b7c00693070c9a0e640c285e125b616d2073c0050042145c09083c10a5613dc22284390a76209c408882b0052036429080e701ea2f640d98b3a81eb09d445d8b4281cf2d5445d8b5c812f423c06c80091a4a025c0048005004200045f98bd7173a02bc1bc8bf0812f03640048d25004a10e404b84e10fea2e8204bc025211e10e40008005004202ec06380e701b2148404b80af01df2f6c13a8b44815f0b3400695332b06157c2ae86dd030a1a840f780ae812f423c0048325000a008428b80bb027e025c5a183791675039e06c8521070e2d52012d591211e036400280210002039c2eb8319157a1fb42f085eb0fbe0092073c0e7211e036429080050042145c5278a591482231498388270bc21ed43e181b7147d039e84780bb000a0084063800081bb124c14c40d981b2175c0028bdc81b3001406c80dd01fa2fea06ec00501b2008463e8d5681b30364002908f01ba10e421a8d7481bb001406e8bfb000a4cac3478ba317ba0a9425780e304da046a06ec00517f602ec0028021000202340ba80e70012037400682cd2656061437689ab0d1e03dc07f806d112e0f84074823b18be035c136811481bb00145fa800517f2253c06e95f681cf00041a2800500421184073800d2b060b34a99855f030a1b740f78295015f08bc05740e7800a2fd4252853b000a2fe406ec245168d03660028a5a818f0cbc0d28c01013e083c0ec89a5007a05ca057c2990692089c07340978a62365c170408d813e1d7c30a8992810f0cbc0434085834a0d2445b86350109021e5358641010b08441a48167070500ae2959439017225ec28b83c1080625a41cc84f707c211340464001800206240428b770bae2db2000d1f3024202bc1a080c70002145c043800909fe00ac04b8937122d021e0578341018e13fc0f184610056184400080870a62012c25282832762209c41886bf20fa1f8487680d901ba03d45a58b7b2bb20b3434780ee81eb021c01581c316aa10f467083c3167503760d585d7171503665be81c31751031e01580af0002145c1a08121018e002449b908f2bde23349548623012d031e0158001010e118484795ef171a36645ed835d01c620a43c88989168902be0028087171e02145fd85d717b9025e1e0852b080655d408e40858002031c015c02b17ae00145fa852101762e24445808381c62314414879113122d02015c083087200140158521015e10e44568881101224dc29d402b810a00ac0418439000a2f745c784fb095e038c29d88290f2226241ba40858176020c042851f0872001404b80af83122db413a84fb06e9025e21c88ad110220249d940858a3e10e40028bdd171e12640e183cb17f62bb43fa83e281070014ae88a551486296c9608881101205ea02cc36d219a0f6a012c5d714f9001684790cd079a021c012800513fe04ac28f84a5171a13fc29b88290f222cc40fb943716f500160128189010e) (ReplayFast.packedGroup 6 0x24ca0f5cb93020e0abc73941e581f60aac10c41c392e20c0a0c9c4dd09c905ce4ae85fb276d05261c494b50985041607c87871499032e39b8653019606e42888105029205cc18141498292050a0bac0a709623c320b9c71b12b9052608287370ca6032c0dc85110666124c4ae4105820a1cdc32980cb09f103ae0758a62820b041400181e50285041606587370ca606e42448107029201b4957816303261cbc37d8105025e050c0908333265605d430b87170b2a19ec10b81c3272a43740a98a3f166e05cc7d88e930ae23b7c73c857502fd070e10b817506660484036872f04763364ad9925521ba054c51f8b3702e710ac2088570820b1cdc32980cb0372052424492af02c6156c98783032bde05bc38b8141020e01b4053806f02e6101c42d8153020a314c60a8c4b189a0bb4614417380de029c08391eb126612c478241498e6e194c06588b5037104beaf789e8820b13a40828b3301f62cf2096c2bb055e333a082c8bd1e9103762bb80dc819704b428880cb12b9033e0c2921304fd032e0a486090c16033c0c986030bee192c09684170c2e171c097823b2b66032c9958141097e1c6c2a3810502e504be20b81490c16033c30185f7025a185c2e380cb0282192c0c9812f0e4e12fc2a3915502e719ec14c8185042d04be09681490c06033c99586a50a22207c4ae40cf882e01bc0a486030bee04b40e186090c16192c20b817326b6029c39384bf296a01b4097958306c2151c0678407096224cc78640cfa46a0a6414a805f019e04120b9c1730426050a0e1c1490bee182c304938502e7560c0a1413195ba2a8c53c8aa703d62a1a097d4b50e421c9c03785e102de01b4097895b1ce104be036806f025e04c42748e628263029c0a98c1b1c7e216cae084b0825f04bc16082bb19b62c1c66e856719bd04be0978c1515e2305c2b38c12825f0adc6188af317fa30cc0988c34825b05140a48147059a180c2fb864b2b0619bc39086a50bf21d0c39384170c1605bc33883270c12064c37c80cb253613040e185b3080e04b4097853902e5070e11285b482930524957801529c905260a490c90a220fea0a4c193038619d496c8327087e05220e1c4f303864b640c985c90ce6171c27584df042e0524183851123e2177c38b84e70a91137e2e485c709e613ac0e18193260e57e41098361059a137c38b870b0da60c042ef44f38d4a13d426e874683874b64ac18149032610fc33c419389e60fec39b865309e606e43339583028d000600081c3032513ce279932b0606050a27cc43f037113ce35286ab118512c62588afe89c34b64afc91f102910ad625f8d3682ef0b143c28d6482cb12fc4e691eb092e0c4c5c982ab066e0d4c3ed879102ca2cda08bc9cd17260aac19b84e1092e12fc00480fb056a05dc56387db0f22045c06b8c0101072edc0418b5082ef0ad432989cd1726138425f800901f60aac1a88107178205dc2bd939d04363dd215ac2b5177913864c184e089af27345c983371782135c5de44e1814a2ef49dc89cd17260cdc26dcbc109af01945da44d58ab6050a264c5912bb5131e4ea8bb689871aac8f844b9824e24cc8448cf0893f2f049e58bb682ff05fc0cb85c287bb08a41a186c2849b1b1424f40638642018a0dcc1b9028d032e63e836f019506e60b383db097206e43c08c7b185e1a3c27c823f049a02ec18ad0bb05e506e60d9823f017612e40f795ef0372090e04782448373130c18a82a5097257bc193872f049a048496c932b0bc217dc0dc95b324aa090c136920303464b7418587b306be0d846fc8dfb07b9090e126932b0d1e048418a82a504460c9c39783450616068426387b70f8a090c0718266898f093496c85e1062a06ea0dcc24d26561a3c96c85e1062a0a94111823b01ae090c3e387b90372069a261c127028912e604b8a5488f3084486844678ac6119c23c8ed2815f02bc25c8c70897702ec15d81a689731cdc0578c5b0d3e307a02cc50f07820162258c1b1096228c40458b14896f16748e144019712037c20044b18dd628c2250cee909423b3a257c61d00de256c48e8f6a895b1874037895b123a3d6a255c51119490ee61c4858d07711296197955e89470d6c84c85da893354a433e448d8c0a263c2b741c381c2070a1f9d44b0556472a1dac60f0c4904ee1e0813b07e50dd6071837486130ed418444898a4e12fc44a448786722cba241c655090640b432d9028890719542418659204d120e32b865488f3119c1d48eea88db3ec43ac8e9288cf158c1d983a71da9102e20584f2846b0ca411a446384c6117e132822905ad116e16b8d4d05b111662319014880f101c4738d2711a9115e1cd84c4888b11e49bd44399cca39a41d78e6c886b0b0416382af1a35109e804901b07a63ca2210d2492aad030e0618bc68823104416082af1a2d104661982ab1851102e1628762804f1c8c013872888131414589440791ce3b141d08ed488032e240718b2887f3144450143e3ac2a3a921efc16301e10ef606f83bd21110f6e01281ee87b310c429e43cd828254121e5d24908a10f0e21d850f0d3a4e9a1dfd5c921221f921c3c50f23ed04467398e7b0222396a1bdc0fb17390de600d86b882c3070401286a3021205821bac2a504461a7c3a0436d8bd20e121aec9b526e10ba628183d88003000435a42e180021222141c00121a9))))) (q (q (q (ReplayFast.packedGroup 6 0x194c904804509ae482408b8045977e020c02283390275020e01080830ca648241a885110136125c05f81b1066215a49ce90c925662e4c34788670a8e41d415587db0ee202945df8129056255ec0e7823b0be6342c80681bf070102fe1a8814324120084041865306a2086c04d80bf022e04a690489ed0136125c094875b20060d2c5c992d92656161c1a88bbf225a1b247f3819507de0b4a094d20926561a3c4f6834b0a520d44052875d177e1afc8968864817f4b64995858713da0d2c28885290c361dec6968241014a1d7423886f48137482429480210106194c1a889d9084a026c5df886713da4cac96c834b0d1e161c2f0912d06b61f743ed87730ee2197c311875d0d7e1c1405f821b1fce0b4c68581ad04dd02fe2ff86e70952065204dd209014a1352022c08316d100860418b692412026c05f87ff00422efc022833902ed01165de8045017e31f45e04045813600845df835115ba04a40228165067205ac88e81311acd05ae0b2833900422efc0bb8045013602fc1ab920882cb011456e809b00422efc0418351223a32dc6598131a25a2582022c045017e482404d8083026232e2022c09b241201143ff80be8277131c5e0404582522b7405f9209008a35ca094c129177a02fc904809b026300841fd412980422efc04d911d17260ab40418cb315ba0c441a987d90f2e04a455580bf273a32643cb93c11ac904a6904809b15ba0c4405f8021088251342f6860912b213641778933268a04a4219409b817e00840418017241232f46ba8ab1067204c456e809b255e32742f6808b0bb233ca04dc09b177d04c605f80171aea00845df8c7d013502fe5de8021177e02fc56e8a4b058a020c5b48bb506720ffc0418b6924124abc96c8b510bc20c3c0d1808f0cba0a3205fc0bf02622abc0418a8700422efc19c89d5155104c604180bf150e0ce49048a55154e049c0108bbf06a214449578a7902624f342f082b921920cb454840bf817e2e4c041813b02ca11aca3c8cb882cb020c00b846b197904ee05f8b93002e357ca3c8bca817f0c4419b8021177e0ab41a987d90f2e0a82010c08324120d4405f89cd172632cc09d8add062200841558165097e06540f28aa928a235620b2d209017e059498e87ee82cb008409d8add0622020c90480bf139a32cc5c98aab07e62f2a010c13b15ba0c4490480bf139a2e4c1a88021277212fc6b281e5032904ee05f92090a262ef4052895d02ca2f0205fc0171785026e0418017197a35dc6b4833913a9020e00b90cd1785005e00b8b510276292c1a880bf15ba026c041833b106e3d140b587d70fb22ef45da8bbf20f641f40148195176e2cdc036927b25160b045c9815d16fd04ee1a892090136005c041833b02763d143eb907b177a10fc0b58bbf056a06545db85230a0a1d5c6138623198905ae261809a8277005c5a840bf802e026c525833b0a1a41dc5a8409b81362f0200bc09b1782482400b8add017e027c09d81bd118102fe05f8b7f2412005c56e832f107a1f5c83d816b172649ec5da85092b3621049048351032a01b42618bb7177e12fc77984531d9d05ae0368b37058205742618bbe82bb0b2c75e413b817e2dfa00bc13b1726005c525830d0fb21f9c904413b949648240ae816b065208a409d8bbf13c21f643cb907d275642249bc90830102035c2f0868f04ca0c342c88cf8827704ec0b5c313017e026c19d83590fb21e5c25c415d810605745df8c4501060cec2048d6482bb02fc0418b8902770ca4189833b0886510205fc09b17820fac5db409b81360c3c0418bbd24124abc5a8409b81062ef4904809b044a2efc288872f06764abc4ae849714962ed45a8808f1e8a50943ec87db15ba1ed43e1877102420ccc99592d90d1e178404481bb1a322e4c0d082eb16d22edc2ed878b16fd026e904809b017e4abc220860909c62564288852702d502fe0418bbc8137020c63e8bbc812b10ec1e191d7077e4f1a041ca4b02760cec904809b15ba02540418bc0812b025409d409b81360cec18883590fb21e5c3eb907b027648240ae95a729ee0cec1888359241204ec04d815d0876149c3ee87830c46468c05680be82bb020404593a70c2a2d4204dc33b06220d643ec813b0136482209dc33b149604ec1768adc82772ed459b8a4b24124f943ee87730f0601b42898653067610c426d80c5044a0ccc0408bbf0ba608ec2de929f0be60f5c762409b8fce2f0204ad39d16a20cec7a287d90f6a1f5c3dd907b061e194c90481210a1e100c3a883510a4e10ec02c809516d20d8c0568003027502561e083330242100c001958907ea17843078081013602540dd81a1073a2e4c93d819502e225a40ae83e0873b0d2418588b7045e0e741da40838876254c04144c38676131a258c2b30d8a022443f885f099653ba1fdc4c513050d5e41d8982861b0cec176c311024e0d643ec879715ba0a86a258bb4844b0fec258833b044a0c3415b83570fba1dcc3ec88110f860bb4995868f25b217845da8bb716a2292c28180e32ade039c218866305422ee436d83990cbe16dc5c984bf2356188c39382810b6912c60658bbc882f2b7411283171496032c5de83d917690fee56e833b044a1f5415b89611ab10bb696c932b0d1e02945e182250bc22ed419d830d056e0d5c3ec8bb701c64b440478a4a844b058c5bf42198282) (ReplayFast.packedGroup 6 0x2f14600809f01fa43620cec0ff1752061c59d8bd727ca1f743b9817916aa285c5e292d90bc20bca00ec17916aa061c19780ff04ce04845d48b3b0a520074383856919c60bec5cb8d3d16da0874a0f845b029e0b4200ec0ff17522cec0c382c102f22d545eb8bdb06264f943ec87db20fa1e4497c8bc51802035c08d801d05622f6200ec01d054e2f4a0c3c17916aa2f5c5278b3b01fe2ea41338ae106220f645e2939d17b6226c9f2417981fe06c410f948081ff2cec07f8bd9058e2c9a07fc267030e17849878bdb02f22e5c0a080ff16aa17ac2f88bd7178a0554287809481ff099c0a08ae1139a2f7416685e1261e2f6c19180151a3e2f5c5b685e9178a03fc43e87970886535c5c140ff84ce51fc07f8bd282f32cec18682cf033a2d541b88b6d02f209a4a44419d861a099c0c385e1261e2f6c2f582bd17ad061e1338b3b149e0bf45ed80cb029e0c0c9878bd717061a3c1848b9705460ab415c8663109621343e187af030e06745aa81790c2a079c5b64309829e2e0c13382cd028201bc57080df05763d7217ec26706122e5c4e682cd02822f74570831f061e2d5468f801516da2f5c1a0862905f90c3e9d28a4e8613099c1848bdd0a52446c133814115c24de418f84cf0c460d1c29482691676293ca1990cd03aa2f5c5b68765107205e419e92e71fae2f143098b548613099c527830d057a2f5c1848b6d06e22d540a093e715c10c2619f82670c520bf418f8308857b0b3c134826716760af421f8b6d28e2528a186cb8304ce0504570806f00da037c738430982822b8217eca4f10920ab432f42f58b56572a179c1ad0572198a176c31f063a2b4a088c09b002e04443fb42eb8eea0d6a16fc33111564f7a165c21904162d0200bc3bb002d0ae62df8016856f0ec400b42b58856005a158c4bd002d0ab621b801685570ebc00b42a7894e005a150c3ab002d0a361d4801684df0e9c00b426b874a005a12cc3a3002d09061d0801684570e4c00b42258766005a10cc5c1002d082e2dd801682ff165c0bf4085842202120fbc52b0919066e4f28dfe808f011c25b40f58cca03d20bac17507c9058e1fc83da829f058c1ed40c181de1a1a052c2c100d30adc1558c0e803b07dc0528017018214b425f81f70a26152410582fd003a27340cd86d700d2263410c840522d212144d89127029d088e1d680168433030425f89cd033627fc36b82d10e4507de4ff814283370f6c36b84bf033623ac00b801d0b4208ac98d89cd0a5a27fc10e85cf04d6160c2a48069080a51ec1f1419b8dae12fc115820b05f20bbc00e949703ee16842e786af033507de324871e83d712cc00b41e5871204520f1c0572645071e2c294148273069419183450615040e06481030dbe4552088c503038d043e09c80a6821b04340878110818f150c06341cb8b4a070e063839e82773acc09d8e50823b4cac08e85a522d9047696c932b0e2e072c2a3811d0385072e33283ce8387151c00b87bd0941013602687aa8263005c28d82d900da04c2086c1111d6a043473141bf8b66169c08a41bb8ac2005a0dbc50b0629001620980c7000906b62148016821f042c0878e6a83430f548024177802e10e442888da82eb14441ed416b95a606ac0f183bd036d00360068a5082d318142b780ef2ae9059621a840a827702f471f41319d664cc4757412988ce005a08bc4271e4a0f447934115880e005a05fc14f002d026e1be801681070cac2164021867e12c200bc021002d012630684411f5d0086024802115ba127c024802115ba2edc07082f516a24e745da8e7f149501260418b7f04b2012428887990f22008456e9377177e2edc07084b52a1a2cda024c049177e008456e8bc124fe2eda024c08316fe02fc3cc88130f22008456e8bc1063e026c024849702620b3c59b8129166e2edc223802115ba0384190806d022e04541148af70a3a03dc266936508062b1486e83dc82632edc22382cf0642008456e8b37025201b408b834304522bdc28e9365039504a644481f7172501263cc881301360b3c391872900920b3c190897f00da2cdc08b8229002a505a08bc46123d207aa04dc02115ba1a3c04d40bf825602fc0418b7e817f096425f879b0f72525c5e080bf02aa0af45da8b69149622645a88215087e0c2205fc02115ba2f0418f879f10ee4ee409440838f32204c08b8bc1010602fc5dc411781061e64409825900422b74181868f1772026e1728bb6810709640108add0f321f1404d8b9301062efc2a68bbf1726008456e82f30d1e1a641818d668107026c5c982590106008456e83170f3e21dc3cc87c5022e0bcc347830302532ef45da92f91781045e07f825881370964041809b097e4ee425f82cd0dbe1c9c3918581068608dc9c384bf0dbe1c9c391858102d2008420b86ba813708dc12c8219177e1e643c88bb7096a262459b40838106026c39b812b01361e6440980bf85be2eda041c237004201bc12c8219010602fc00a815502e902fe0108add01361e7c43b90a1177d026e5e08237004201bc12c8219255e57bc0ba40838106026c0658bc08137020c5c9822300422b7418b82370f321f1412c8bbf054e153410c81c31acd020e0108add1726088c15292d3176d01161e0843b0a4e193c87f8939083e02e423f40218042005e00b8ba48043050412c4017802e2f0c43380830042)) (q (ReplayFast.packedGroup 6 0x1e60d780792171057e42d815e81d74bfc07540a5814a0422110c2ad056a2f2a016ce59005a3a6a10fd0e92b9501ae10a8802808f151c812402d9d7a3bfc7808ecf1d16011c016806a842b3b6c12c8ece84273b0476882591db9082623a9194840f1a6431641cb97960ad452a41c7813640f20dac415022906ce282836a8363117c16c41ab9cda0a3473341a39d663abc1558eb683433b4c1158e551d2a3bbc4378e4483233b6c1208ece83130aac77241878a4a431c6a188d082f7157c2a9877b1901045e21381a1022d05ce07080e315ad05b67798ecf04463ba20b5c2b103d62afa0b3c01f0ba5057e56291bd1161008625a8020812f007c04b415b834a0d243e9819082b310ec293850f03da081c320821312ba02e46d883c30cf625ec3028355039505561a481a529bd04fe29284bf2bcd04ce099810c825b39cc38e8e7a823f254c0a14109825a30941528c1081ff43644da40fd9df60adc76740f381363d8206fcef31df60a8476d40ad8492058a03bc5270c4201dc89f404d8b3e013204ac2c70ba6086475b4091926a0244808846920450246232845880fb0a9c08f401f80fa07bc21f8141042a084c00f95ef0a1e0f041b380f30122037c33393a7012a02b40aa958c81bf07bc29380df266d0246287843f0cde19ac1e1921d0129007e03e81ef087e050410a80a7012219bc03680fd01b628cc53d801f1566038473881c71d15036e03680db01fe3b041ea8ec681ff0f4c1eb8ee081b701b406d8e4307a2390207ed0fd0121036e0368e488123085403e81ef0282029c06d8a5d1452299c04880fd261e3cdc53840fd80fa299c0f781411452085452e821314be068c2f0853481b701f40f7843f0a4e085410980fd0cea01b408493670fe60d9c07f923501b6054c97d858b15ea20b2084c0fd00fa07bc21f867500da36c42938215042614441938303019617dc2a480ff06c2006c2fc8399098903fe03d8115000e41fa06dd235073e036c0a940fd80da01f40f78667261e03f403e8ab9042a2a0c0f78141147602440538ac10136038408940fd80fa2934036821500fa07bc0a081090cce029c21f80fd1dea3b7c1ea8e4681fb085403e81ef02822b4c053843f04322a0407f8a7d0136038408983d51cd203f476041139c82442c71c41098cce085403e81ef0282029c2f8806d0212086407f815f1c9103fe333862300fa07bc21f80ff044a0a341558eed1d8e3b5c25f8806821317c477a40ff80da3b8c3338ee081f301b40dd40ada5de572443d8e8280fb03e4056807d00021104af782150426050429383c123461f941b380f30cce19ac91a93a725de572400e8e8321222d14568815524fe03fa07cc001028201f400095ef042a084c7478367021211041e080f30a4e468c07c86670cd62cb49d392ef1c99042603e8001042a084c06f40f988820f0407985272346188c333866b274e4bbc7268b2f168a2b445a383410f2903ce91091ed27161f2206fd50510a50006084821505c20854084800100fa145c1928367046e04fc9f081a6800303e40848215000205ec0d593e90f3e21dc945818880030004084823702b601bc10a8ad3021203e415d811301ee08dc03e95ef02d6125c036836702190006084823700fa08540ac8ce102ce4bbc35180f301be0aec0008f6c81bf05ec0d580df05cd059e0848215187a3a1c15d823702f606ac06f808b1cba477c71d4159887a01f206fc0df02f504261ed80ba81f301f4af7816680fb01f407c814480fb10fc036821500fa03e437580a7056a390a07cc21502820f6c058821502820d9c1ed81b3048612ec0b68f1302123a1a03ec0f900fa091207cc21316d501f60a08adf1d1e2f440a0821500fa4c3c2f0801d0a0e04145a981a3041101f60a0821506ca0d9c56f8bcf05da03e428683410e5a4eac3cd87b916722d4c1db81b5044205640ad8b812862097a00dd11f00fa006a07fc0ff0882143c10a821302821f949e3836725de48d4333866b23ee48847418b4281ff085410983cc81b32adc54085f11595012611f826d293e069a01bc2cf042a1fac17c943b06460f6c0a080490a86151c26480ff006e036433d81730d4e242c0bcc06d022905ce167832307b6132425f854702820984390806d22fa16a40aec39f0229036638b87110b8e09844ce86f12a2e506201bc2f901b219f401b871704c103fe30691f680930f6c00a82cf042a1fac17c82fb0646050403680ff01b21324024815c81ff01b430680ff02e6494c0ae81d882e71ca4391866d0cca23640b940ff84c2043435380ff020d05764bb8037021903fe46c93610de10076527826701fe2f14036801d087e0ad477440ff81fe2ea459d8267030e0b0400e817917b60c4c0d88bdd067620f43eb907b02ba2f649528bd30a4a4f1424b8c4100da035c7568c010052085a0aec0ff04ce06c45ee801d1a6e03fc5d4817917b60c4c59d8267030e00740aa8bd308922e5c19d82c10882125c620806d01ae05746008b8319c214e45aa41b181fe2ea459d8267030e0b040bc8bdb06260074422898316da125c19c83530fb61e4408d80d7108a30040cec2172901061e07f814282f30074133817911da2f120bcc267003a4abc5aa8a4f011e2cec07f8ba901962f6416182b505d5007600e819d17b5007600e80ff1752099c0c38bd717ba0cec0bc8b5500ca) (ReplayFast.packedGroup 6 0x43ac01e81e123fa01a428d8056811b0cbc0d2827a81030b640d2830b0a36382a03ec1a50b62063c201828e8083008c19781210016004c22780c90082000429285b10b661252020c145031d009e8cf810c8047008c03680411376009c4d08041004601b4034cef301ca3af2020c02700920b42018cd370001008e000854729020004036802700920b4401184bf020e1944013802300920294168806d034a0dbc0198031034500ce1978291007e027c4ab4031800212fc1c788510221008e10885d30002012401380a505a208440368031065e069401984030082073c0e683f72bea045c1b79563007a2f2c011848303f626a2019c61d028100c60368001004e012401882d3033e023495787bd00d200cc0d185471d6e3ad415b8eae80d30cbc255800080af151c0d140318062075c0008049004e4abc04680e70f7a00c402b8513065e124c2d292d900d6068c0349559147e08847514069839e0424741806880d7151c00040578b5e1694168872680630004073808d0f7a144c3978027009200c403680bf0b42168c02b81070a4a1fc44b4950f0845015e248807d032900c600080e7256a1c3438b864d0b69009e000832f034a144c1a48027011a08f401880e70f7a015c0e084a504f601ac10685a10b5604542a380be80d7000407392b5047a07f4040822709120e6403540818002149c36e80dd0532225438c827280af0004018802701ce1b7404687bd25b208f41a4832f034a144c1ef88212bea074c102820321b605542d0805701ba02fa018c685004f000419780272bea04840248513094a024c01882d90a3643340d28349116e020405491271d7902a61a482990ca21bbc8ea80b0810324fc0f440318002009c19795f50126144c252803101aa24fc25f86df049500c600089cd065e009c60095f5010206941a48049006203fca9682110152051c110813e828f293452a8a4914b2352c52d413f818a1dfc3c1907d0fba4f945d88b7d174e550c5d640a9815228fc11080c481ff223c07a8204806301b401840f9967210c45a040a98efe41f459c8b35168a33545a04031865e009c60081a5052200c203fc22102ee2932018c001004e300419795f50062151c05f8001065e0694afa8c0100620d242028680806300041978093006204840d28349116e144c07c81150a7e01fc0e680a90026016c228820d0c8e103c2c984f70e361c342fa40a986920cbc0d281210daa0216117857c80ff4e3c1024031869206949c5808503a60814101816123ba105420685890229009e0008121034a0d2419788b70152051c0058007013200f4018803f00fe078461b8027027e06a422881510342151c08a80ff073d068638f86dd03410546000851302421c4c38e857f053a0c140db854102a2234a0dbc0010a92139c1fa835c8353000425f86df0922490438f413f80020ddc142827d097e0c2c277813f0e3e040e2bf8354804f000401f8031000e009c1bb8103097e1c8a013c007053246b436e802702bb00042a3871102b9069e49e92530e5106861cf80be82a30004289812107ce126a0a3c32f02420516201815a8153000409081a506920cbc45b80490152026401e8031007e01fc0f090d90c3a0b644da851b23fa050674180af1d7102ee86c8000816316a410640a980920b641a4832f0242056c8a88305052501fe1c186350c0e34aa024c141000300040f74025878214ac0b4400990a2001c8f2400184ea051c00480250002012413a8147001200940008814809302c47cd402ba46a43dc20e4015a5421262004c14704ea002400a8025028a00ac00080a88013051c01282750002002416a842f047e0124136820f034e09340a84049828e009400482d51a3d00260a28275001218342f082750ca606e4012823f0176091400e83190a120dd2004c009028e09d41918025000201b4024807f0b8e1724389871903be0c040d4868c80ff051c13a80010cee19040a381a7047e09d4000807f297e09b2024c14700da0c8c13a80011ae201fc0244009820e0a0c0044161a27a13c40ec4009801201b415384c11cf5025e15680c48057050413a802b2bde025c0b08eac805714640a0802a80e302f40384177835a072a091c123004503f607e8ef2829309bc1118ebe824f37246e182251b9504460c88ee881b7036c0888a5506da2932088c373020b041418f8111148e1b141599273003904460218a56820b041452a801f0086049c44484ae820b2934079c5e9070a036e070801c808707bc526804314aa036c093895b042a01bc079801c81b7010c52a8a4d029e007407082148087052400f80431112291a021c0cb0292049c526895b00862a6c5478a9f03d6026c34f845d10321e7ca6b404383de007c093895b002a010c06d843f0cf9036e0538a4d0b6e43f406d8425003a04140f5811081b7036c526404383de007c093895b2a7a0bc400a80a7059a0d0c03780cb029252d42a78043097e151c0bb872106fe05e20bbc71100da0a5c14a805d02ed010e00f953d002a0b34394872300da46c433686df06fe0434528817721ae0a9c02180570341052600e8127149a05240a780e1036e00dc52a821586da29620dbc2cf014e28fc15781051e1645ec71f41498292291410a81b714990526093806f145e07bc52680f3829203ca10ac69f14b106be06f8ef321fa085200bc455002d))) (q (q (ReplayFast.packedGroup 6 0x10c03580030f5a43f488581f30355000e0358043000607ec01a81b680070104021838f02fa00ec0a18003180204cc69080d48087010c04c880700a6001c95d80b3880604da029c099100e015c1cf90910abe154c07886e91145010e9ba8041813201ac107806d0082007c029885b043e057c2c888070086012411381030e42098c05a844502ae02cc00392bb0256376409b4227900e015c840883f2122002c20180f11b6200120afc21f00da083c035815f0381010e2c88042843f014c020801f00da083c03580990e2205344288d9d043e01248be421f80923364115807e82bf01b4107806b0256040c0a787170346042c0af820d99b239941558e6c82bf0124037412b8082007c036806b013204ac05a837b069a0ab477440b58132014c42d8041003e01b4107806b068601240af8299052602d40378305045e33648f7820c80a701b4035811100da083c029838f0ca1014e2c8806d041e01ac0d58043a48e01240379143064251a2020c06d041e01ac0248043008206ac08a806f248e1644b064041808601f4029806d00d602640208807043e1c84840883f1bfe42440058403000a468a10fc807088a004c8f7821e808301b4021809910b65564024820f00d607040d1810b008216bc1cf917d1cc101060d181c1053201041388b3280870124036806b01321c446ce8227029a2144003817d045632847278043149a28d404d8e9e8457001c0be814701e207a4ae48d1f0511089e38b810300da01ac088805302fa43f4098803b15ea03541e084191a3e19048a9420f8132438c04c806b03e6041c1a1820f0221055e274840112b60ab40ab41f381320ddc0be81f2843f373c10f41f380d6017a0d5c1ab03e633640858e7d051a39da111c0930831084e00f951883a30fa4a5a405f80be474c0fd847b2b960bd4403855301e22154005822680bf443408a90e101a211ecae5936300be0bd410984c5020e455438d82cd02864cac11181d11dd1088e02c82219b8a37341558dbc843f100c02c41d180fe19ec33a87f303a6074407f4213822a4384068847b2b9615742a9936300be0bd426281070ab24554117840326021a8402c82ef0686050c07f95b30426265c10ac07f1dd1084e8fd821c841f1564083822f2601083602c807e840b57bc61780a684070b1c1608aa483fb007c33d41fb9dd23bec1468eda83e73acc758828d1d6d07be0f78ea2822f045c5a941ef9d3e090475041ed8a363f9a082ca5b14b2041451341a987a606a20f4c057011a47da0f3c46f00b104de06a8059007621542ab8553026d06ae0d58e6883c307ac00e40818b4a020410f41df85b2243416b41d79de63b6c1378ee8839706b40e341c38a360b640d141c19cf239d41558e7c83133bdc0c48eca837f016c0e141b9a90e04320dbd1d502610526109814904263b0c1208ed2835302f452641a7856e414a0d0c26b04b24182092c2a12089048e52b8ae9284a2eba025c09f024a048c025412580ae0494853417f8af205fa000c3870001067e8658000808f011c000415982b2000203bc0770001064e4018000831f211c0004045808a0002063c0c70001047608e8000830f47b400041858326000202cc0590001060e1e1800082ef27b40004161912a00020aec7070001056e0f3800082ab07b400041518fa200020a3c8c1000105164ca80008283338c000413f90820002099c939000104c63f28000821b2574000410988360002081c303000103feafa800081e34f1c00040e7a76e0002072d3c5000103769dc800081ab4e9c00040c9a61e000205fd2b5000102c69578000815315a400040a58ab6000204fc5250001026625f80008127149c0004091887e0002046c43b000102162a4800081031514000407d8a860002034c51300010176288800080af143c00040538a7e0002020cecd1dce0aac77c403d8e6a1cbca62403380020e3c443817c804f0ad4ac940238002144c09081a5065e0124011802700824a6c01995f51802129436a803d0692021201ec001031e0b4408385530266151c1c681be80670004024803305b20104289832f2536146c75e40338046012401982d1065e06940908254806701041978023009206940908053014a0d2445b81850066100c14789a90daa00f40d381e0807b00040738c370e4500ce00080230092014c05281850692009c02091550a260cbc94d81a5006600f4182815d052d00f60008023004e216c1a48513065e010494d81a50242056c4d48099007a02340f0854727120452029c0010a260cbc020929b0046069402980331b72015c0c78547037d015e00083490a260cbc020929b0046069409089a902b61b54046803d03c2151c9c481a280a7009c0209155065e01240ca8023034a048442d80910b62063c1478e031c0e11946f3404186de008c029805d0092060c1688650804f00040118049065e144c02095f5180212948ed805700d2060c02e82d1004e12fc2a3838b026101a600080570daa0354227818f030e154c2d3854703c9015e863806101a901061b7804101e20004090832f0092008c020851325361b54046821103e6149403e8057097e069401e81e100d2437437184ef0e66061c247848b186e0a04081872480d300040d281e1097e01f41088305125208c413f818505be30dc9c4872480af00040d282d9010224a4143818501e2) (ReplayFast.packedGroup 6 0x2162c285d080ef0e44012d0fd0321000677d80731b9e3ba420180010322160c042400180e6000c77d85d31b9e100c01282090001004e2d385a50b46013c74d8edb1e0609dc2348012804b015c00185a500ee08240df91a28003169402b80010782199401283c4810b000c09980590ba604dc46140778006174c02b8665247a475a004c1d702da00247798efb044a3ba2004c009013e021402b90fc80130374004407383c23bca026c06d1d0100ae50d82e4803302440884013809a4602008c02b137e006404e85a70cca485c3208ea928e248d4a15818d031e00440098007000601dc0a180bf013a08a4195807304ba0e348c981171c9e080a03bc343009222241b48323064e01dc72780d9058e12b2015c9bf003202742d3802b0cf215fc6ff80ef013202ac863810d021201a40ff81430b361a2204cc57f005606e420e8223295e02640a1815505160b7204cc57f010e047416e407384525474ace832b01d9018600184c480ab02440fe404f9b6203740018019011a013c099806123fe01549b585890b223a0c236809900b204dc4618647106a04aa030c0dd0006131402781310032023402b91d703d213c4017923d0b22232402f8e8308da0b6404c805908e2077c8cf94b280ab04c4046805722ba13c408a404f80ae0f04046801901ba000c22b804f00aa07a48ae81d30176024c262938302a60e640b491b880ab000c8c58445098a017c2c8924902a60bfc1b381de809f037400184570782015c0278061237636d402a406181ba000c22b808d00ae52ac8ae404f81ba1a8c6da812d00b10066039808d0126015c6ff8085009e018400c91bb00e648d41e080571b6a49240a64019809e015c0468061014e16cc069915d014636c41e08019072e492442d40a3a34e06ea00cc1e90c26161c2ab808d00ae457402780a700c2028c00180e50032002c050804911e20b62072cdb1011a015c8ae804f00e601841e091a71b6a0f2c02c40d381ba48e4943857f03d1029e02785b300ae029c069858324c202ac08640d3814e013c2d981e90afe0374055c0030ba1029e0518073009e01840468057013a46ec8d3915c8147164405d409d9d3a3e6c0cc8ea680e7013c91a8061011a024c6888b2103ea4872027c131242e04ca01dc2b1023100de00180e4805f01cc024802f014e3aec05194e9029e056c01d81db136a00dc30c8d1f1ba236c40d2832304fe502a01bc0f5036900be024809d0156034c027802f229e193401b40d38156105404e83f1022a19940a480030ba502ae04e83c100ae01240498133272e05646d880ab22b2002c09c857f06aa104c06981848273015c04e83f10266012404983c1272e05646d880ab005e456400581bb0806034e0638413000a040c1ca40ab868a016c0e481d321b600da04ec3c10092024c0f48183007602749cb8049030607a401d809d229e013c2018dcf0092060c0f4803b013a016401d818500061314238923d042621546ce9018813b36c420188bf0272034c02c4037868a0c8c04e80ab120208cc45f4015803e0c8c0aa80ab006e2bd400a81d8829f0124053815529d104a60dd8807025102ee0f4938b0175053642d8131040204ca09ec05d142500d68b7803523aa04c43d6413780061134262412d8006113c262412b8b22536a08bc1dd1f2e045a092c07d12dd02be30e80af2065044e9c88be2817b3ba405e8e4a8217050c0018069021903c6879808481d7000c06e40e981d241440d3903881d30684092904281ab2bbc9b640cd81360ba2056c0ad033d01c6001816080830b140d9400380d601c4036800300823ba2001c07100061c7482280030e3a01b407480030e3a01ac82d407180d6000c38e806d00e207ea04ccdcd051a3702038c06d0132100c04988071b9e015c09b813d25760744005800708410156210805880830aac767402d863e3242013c1fb226605e2001c06b008200b438b80032656050a001c02d004e000c0f4809900a602ec02093a11a41014e1e08093078a04ca016c0270006010404c802d022a068c02f81c1021608841069375017601648b980cd2aad00b6013802d00aa013c098402da34e000c013805722b9009e03e806b004e085402980d5004e00b2021c37b17c100b602a807f235223ba013c653004e100c06a80430132014c42d800300821bec016870d053616bc04981a3073e042c009805b031247bc9ba84f7081e08348b980711d823a4c0bf8ede80e30354021810b0132014c42d800301d23b1476481131ca63a440cb807081d30aac77d402d90b60a640618195069a007415a81c6804f035404c805310b6000c38b8711223205342d288510126009c1e2920b078e00b42759419017f0dbc328402d8b0a03a401640278e2e02fc04c805310b60354388829910a2446402180030082009a05fc0bf23621382013c0c301ea19448b98195004e0d3206ac053016b01ac87d805e8087014c04c80eb223201f46d68dab01d601ac04c805310b61c4414c91190082125c05a8cd9008604b205ac09901d6014c049806b10a2004c2d2814d22321c4438b80d5016a45f48b9836f026a03c422884f7078e13ac2e4807f1f0d03c6116941904be482c43480f51c9e3bf452683d107ae3c3a075c06b01aa3e1c1558f8a81ab000c7c240b5829e4cac0374053800601ac03681108087104415a80ea8007)) (q (ReplayFast.packedGroup 6 0xd44201800f26ea018404683c100ae00e4924932d089a011402694bb000e453a007c06108060f0402b800f024211dc009400f801a0d440078a4100363d143ec87970315003e046811e801b0034524800b14ae003c5288049003a289c93f8a59273a040c0398a40801f0374201806b0026040423d847303360162006c00d1492003c52d8001012629546ce91110b52002c02b820b0ba60f0406e864300a22944a018107069a37ac06040519b3a012e23e8012801f002c52b400d9492002c3a8800d002645a4007839b0902100c025400fa2d204c4417840300a10036006800e801300240fd923d0221002600480b50025009e030801308f601ac013405580ba05ea025c0570095014e00080f880a3015c0b8404d811a091a007c00b001d010e0058166807f0004165403d80d2096a01cc057038900de0008b4080630004637402f80022bea015c00118b100a69ce815a804b00042e9401f8002087200dca4900330cec52d4015a7d63352008c25702c5001e003844d028e004491e808d03f5004600183c1011a061c08a81f70ba5003e379800f022600445cc82b3206a0d9c8014011801e044c07d8ba3009203ec56c801102061a3c00e850701c200ac16d849c8023012407d8ad9069a2e8400880010085004691280c3009e2cca007c1070099001605e8e58800300440188001000a050c0148060800b01240ac40018022190404880010422001417b8478800b00440008155016e02e40028143002206940aa8211016200c40018641012201a4043802305ae24b44719093001e19e412d8014800b004400082110c820062000c0110c82000402a81430022006c05c80b70c82000402a80310006007c002802f0a3600949338011017246a403481210c8200c400180910cf619d409a81f903e207d474180af0c060de49954025802202e405b802f0c8200c40018091047602bc33d867503ea05bc0a94005803e01a409080110036190400080550062000c04884f1216a04540e195b3080600142e2401f8242004400d80b9016e190400080550062000c04882d9005e238c19586f70cf619d401c81f1036200f413c401b8022190400080550062000c0498091083e10741e4845700da19d403094b50732070c0a180ad005e238c19591712716118a000c03100221904048806d0036000420e401b8062004400d80b9016e00dc00d93750022050c018801f017202dc001864101220b5c16c83490452238c195802f004a09942c091710d6619e40f888b6806f050c001951f0a36059411488e3065600bc3228ca6803f04740a1401b806202440088641003e19e42bf801b051648e403694b503dd006e00886410122007c33c803100a6006a018c03100da01da018c09301220044320803100aa03c2018c0930122058400886410062007c0aa867900a615fc2e8402f80d2020a00ac8590c390046048809300ce004402b83c10c1a53c412791d7272e00541098142802b18e4049803723110046008801f29010046085948100ce050c00a801100da19ac0178051065e52f466182d9039a094c07f402f80ce050c197806d012248d409f81148033024433d401580f2019c048803f0032017c00f867901ce181c01785d10372016c00a405f80620066048803f00da0064000d0fb0001006603c803f000646240368018807f024401f805f002500fe02a806700da02440dd838b012200fc57a87cd00f501e603680910aa618e403c81e507320184094407b894a050a03cc0930b46169420c841d00f613b457a81e323ca01840a440538c72157c048801f03fa19e43f981f700a5019e036819d003e3ab2028c01d168a2d0c59a848713a9006e2bf80aa802301b405880cb003601440568011042e07b2008c05d016202b46578091025e007c0248011040a01bc06a84e91e11014600d80930122058409780cb0162157c2a9863900a2007c02481fd02060c9c1b485a50d720be4266807a80a302c4048807c8037024c0488161025e02c4028801b0abe154c2ae807900ce01f610b8143023a19ea033c0cb0e5e007c081832706be37fc89286b88037032c058805d012602b416c801f0192040c193835f0bee006a028c0cb0162017404986330c7205d416c801f0192040c193835f003717e46ff801a806b019c02880128017000c03e800b010200d40744081800601f406f800b801601b4042400b8102002c0468806810b01f400180fc8017000c042805700fa01b409381bb010202641f883e9012622cc0a3800b000e555a04cc081010a01b403e80030376049c0594085800601f403681bb100e020603e800301ba01b407e83b9002501f603e806d0006037420180131b9e02040d7407d80da000c0044077800602440044017858a0d6c3ee87db0ff61e443b884b5055a082c08d80170e1101ce18d868f00550096128940c802701b4039806b000301cc20180010b6e07ec7748dcf05563b3c009807d00061314a5a896f0cea01fa009cdcf0b6e07ec001840303ce1312000c04d1dd23bec00085a500260092000c07300c23bec03980030ba600043378eac80033bec0008ee900e601dc76d8dcf080604940398efb0002026477480030ba601dc76d82091b9e19e400f8085013a107c225865105b245b416b81b1046a043a04ec403018d026677480771db643f47678dcf0806392c0d480c71cb1) (q (ReplayFast.packedGroup 6 0x9401f8018800b001c1a1800d0092003c00880130592018ca9b8015001a01b44dd806b000900560e695c880270074006806d002a005c731801106ce001a007c00f0023004400e8017001a01b4738400f801e001c0098367003a005c006806d1cc5005e003804902e5004e001800b001e007425a800706860034036832115ee0b241148403002653f497a8297116250ac6db90dc8027001c0068af700c6163c164840304520c84024806d01921aa40e78013002e166c00d808100d63ad200dc64500ea028200bc06d000e23e4011806b0101004e0058343232236c48e0400f8026003a00ac003057e0b1c598401380060afc00e8007001a0124036801315ae03847384013853e0034036800706422bdc907858f0296010c013400f853e001c1a18cef0022000c15f801d000e012400740119112001a006c00d00de0124003400d800e0124006806100210036005800300da0ac40098257011a009401b803f0019004e005801100260094001804b0df9004e0058007020601b414f80251df6000c158820b043200bc018802d0055004600182b12bf9003e5c6927f15ad00360458018800f000c11c8007003a00340088017001e01340338039002a048419589d500f608a419d8083009e189c02f40118006003400e84b5000e004c5d88b7d174e038c04d8180801b001c006801d0022004e007806707d60142008c003000e003400e84b517622df402d8505057e082c103400d80060074003823900360044575800d15b500460de80110006007425a91b3084a00d4014401180260ca4008401b80060b1400bc00f00b5004e001801d000e08e40098ad315d62b6c020804c8027000c009801d096a3bcc0de8034802b000c033805b137a0172009c32b002306f40358061002611ec8938111006607ea007c00301160ac40368028801b548c9d64007803a00340a18015065a001c96c932b0bc21a3c008800f002e007c00d8b94803f000c162932b0d1e007425a801f17a21b14432401f8036007200bc003096a2e9c02d8bb30a0606b45c882b30d8a0cfc010808910fe035c42f84d309f9003e005932b0d524b642c38121065a1cbc3c5800f00aa0c1a008c00302864cac34792d90bc2007425a800d000e00445d3805b16ce2ecc0d6929509a613440664011800600540a1932b0d521a3c96c801d096a00340038121065a1cbc162835b0fb61dc438485b7008e004401e88ab002e0bec00f803b1fce07647cd80cf0c3e014a008c00b26561aa496c8045010e015401d8fe7125e109400880790475011e99592d902420cb4397834f002e01140428fe70bba449200bd32b25b2161c6818027204900360018143002a0cb4003932b028a050400e868f0d521ac425a8017058a219435f800c802f000c96c8ba700b62e440d682b3002e00ec02281d3002208ea00bc047203d00560a18003002a007402b801700a1015e0018015058a007402b82e30945015e00184b51121005600e8007174e0ccc00d4007800e005411c8ada802b000c162835b0fb61e4400a403b9ff201ac7f9401b8002006a014c1931dd1005600180150025008e6ff83671c09006676f806b1dd5005607b803a801b0754a0040078e5e048402c83c100ae4cac06e807701a2004a001c00b00320054001800700162e7c5e6800d15d20cdc0328bf70666008a003c00b179a003457480070656000c011c1ad00360072006c00b0006005403e82a901e60cd43a78b5d02ba2fda003c029001600540018351179a06b40118bf701521d3c09180070019008e00580150006019407983fd00462ba2014c00b000600545e68b5d055201ec0148ae917ee0cd40bb874e8053000c0d680151e8a01cc3ee878300e1001e001808b000e1eb47744007802600541a891d300d604840348403005243a40d74005800a001a00bc017000d014e02980068003000403f405580020152046c0010129022e1568006810f0004696408580021d12041c00107d9020609d800680fb5094003407b906e001a03cc093272d01de049911e80e7023c0034071818a001a033c00117e5017e0008bf480bb00045ce405b80022eb2028c0011711013e0008b5a809b000457340458002086a01cc0011795000e00a8003007100a6009819521c60a9c0c9400381d60d440a18093000e00045e5801d00522fcc41b8b5b00060d4419780f1084a006a014c09300e21094014403980022fc200ac001002a002c5f84015802a01240058bae80531ef4006c00d0039006e09f800c802b050c005801500360294064939d005217840038ae917f22f3443c8b748037001c0058ae917ee48945e68019809e2d0a00ac00700162ba45ae808b002a1e6c3c18096802b0c6ca70801c801f048401c400d83d6003a003c0151492001c02480190ea20414003800b003a04f4006401994b6006400380a50092296406d8a268033292400ac01d0032001c5268015000604f400d4015802a295a006c001000e293403f809b02d6003200dc09b03d6410a00cc0450032296419d801a808b0054022801b066e291ca1b8a56808b00540058aca80332b3c00c801b8002001c526806514a900560008007149a295400d801480731f4c0114015802a00e200dc7370036007201ccac10037219c52c8001000e1ef425a8a4d14aa026c0a881ca801f026c006c1512079001e06e801d001a) (ReplayFast.packedGroup 1 0x42128002800300340368001000e1942000c009000a01b48b48ee9028e0002003c70f000d002603680088007002c001806d0562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31877 : (runProg 6 (evenMask 217) (s31877,get4 s31877 0) p31877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h12 h15 h24 h64 h72 h76 h79 h80 h84 h100 h103 h106 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31877 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3666,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1193,(R Z4667 u106 106),Z1193,Z1193⟩,⟨(R u103 Z2006 103),(R Z5318 u84 84),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2770,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1394,(R Z4810 u72 72),Z1394,Z1394⟩,⟨Z2230,(R Z5436 u106 106),Z2230,Z2230⟩,⟨(R u113 Z2921 113),(R (R (R Z6778 u4 4) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,(R (R Z4196 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1493 93),Z5098,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z5635 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3061,(R (R (R Z6882 u4 4) u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z962,Z4356,Z962,Z962⟩,⟨Z1735,(R (R Z5238 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z5802,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3394,Z7351,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7712,(R u65 Z32 65)⟩,⟨Z1254,Z4727,Z1254,Z1254⟩,⟨(R u103 Z2028 103),(R Z5350 u84 84),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2786,(R (R Z6600 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R Z294 u72 72),(R Z4016 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1414,(R Z4848 u72 72),Z1414,Z1414⟩,⟨Z2247,Z5477,Z2247,Z2247⟩,⟨Z2969,(R (R Z6820 u4 4) u24 24),Z2969,Z2969⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4217 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5162,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),(R Z5667 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3100 u128 128),(R Z6979 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1042,Z4502,Z1042,Z1042⟩,⟨Z1819,(R (R Z5256 u15 15) u79 79),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z5850 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,Z7515,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,Z7751,(R u65 Z71 65)⟩,⟨Z1329,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1329,Z1329⟩,⟨Z2070,(R (R Z5376 u84 84) u100 100),Z2070,Z2070⟩,⟨(R u103 Z2823 103),(R Z6721 u4 4),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4123 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u12 Z1430 12),(R (R Z4887 u72 72) u106 106),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5576,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3000,(R Z6840 u4 4),Z3000,Z3000⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4240 u15 15) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5204 u15 15) u79 79) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R Z5718 u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3183,(R (R Z7136 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z1124,(R Z4567 u100 100),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2648,(R Z5996 u4 4),Z2648,Z2648⟩,⟨Z3561,(R Z7568 u24 24),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R (R Z7822 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1356,(R (R Z4787 u72 72) u84 84),Z1356,Z1356⟩,⟨Z2189,(R Z5403 u84 84),Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6752 u4 4) u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4155,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1472 29),(R (R (R Z5066 u15 15) u79 79) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z5603,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,(R Z6858 u4 4),Z3037,Z3037⟩⟩,⟨⟨Z907,(R Z4306 u84 84),Z907,Z907⟩,⟨(R u80 Z1640 80),(R (R Z5221 u15 15) u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),(R (R Z5768 u100 100) u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),(R (R Z7256 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1146,Z4608,Z1146,Z1146⟩,⟨Z1949,(R (R Z5299 u15 15) u79 79),Z1949,Z1949⟩,⟨Z2734,(R (R Z6230 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3619,(R Z7637 u24 24),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7692,(R u65 Z20 65)⟩,⟨Z1198,Z4680,Z1198,Z1198⟩,⟨(R u103 Z2011 103),(R Z5327 u84 84),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2774,(R (R Z6530 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z259,(R Z3980 u72 72),Z259,Z259⟩,⟨Z1401,(R Z4817 u72 72),Z1401,Z1401⟩,⟨Z2235,(R Z5454 u100 100),Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z6803 u4 4),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4201 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),(R Z5117 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5640,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3078 u64 64),(R Z6905 u24 24),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4418,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5243 u15 15) u79 79),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2554 113),Z5806,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3403,(R (R Z7382 u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7719,(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R (R Z4752 u72 72) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,(R Z5354 u84 84),Z2042,Z2042⟩,⟨Z2796,(R (R Z6650 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z298,(R Z4028 u72 72),Z298,Z298⟩,⟨Z1418,(R (R (R Z4861 u72 72) u100 100) u106 106),Z1418,Z1418⟩,⟨(R u12 Z2252 12),(R Z5493 u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2979,(R (R Z6824 u4 4) u24 24),Z2979,Z2979⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4226 u15 15) u79 79) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5174 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),(R Z5691 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3104 u128 128),Z6987,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4519,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z5861,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3501,Z7526,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R (R Z7765 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1337,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1337,Z1337⟩,⟨(R u45 Z2090 45),(R (R Z5381 u84 84) u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2830 103),(R Z6726 u4 4),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,(R Z4900 u72 72),Z1440,Z1440⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5584,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3009,(R Z6844 u4 4),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4244 u15 15) u79 79),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u128 128),(R Z5734 u106 106),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3206 u128 128),Z7180,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1131,(R Z4576 u100 100),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5280 u15 15) u79 79),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2665,(R Z6002 u4 4),Z2665,Z2665⟩,⟨Z3570,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3868,(R (R Z7841 u64 64) u128 128),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1360,(R (R (R Z4792 u72 72) u84 84) u106 106),Z1360,Z1360⟩,⟨Z2209,(R Z5409 u84 84),Z2209,Z2209⟩,⟨Z2872,(R Z6756 u4 4),Z2872,Z2872⟩⟩,⟨⟨Z502,(R Z4164 u106 106),Z502,Z502⟩,⟨(R u29 Z1476 29),(R (R Z5070 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),(R (R Z5610 u100 100) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,(R (R (R Z6862 u4 4) u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z928,Z4319,Z928,Z928⟩,⟨(R Z1654 u128 128),(R (R (R Z5225 u15 15) u79 79) u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,Z7290,Z3325,Z3325⟩⟩,⟨⟨(R Z1170 u24 24),Z4616,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,(R (R Z5303 u15 15) u79 79),Z1956,Z1956⟩,⟨Z2748,Z6253,Z2748,Z2748⟩,⟨Z3635,(R Z7647 u24 24),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7698,(R u65 Z24 65)⟩,⟨Z1231,Z4710,Z1231,Z1231⟩,⟨(R u103 Z2016 103),(R Z5341 u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2778,Z6552,Z2778,Z2778⟩⟩,⟨⟨Z267,(R Z3991 u72 72),Z267,Z267⟩,⟨Z1406,(R (R Z4828 u72 72) u100 100),Z1406,Z1406⟩,⟨Z2239,Z5460,Z2239,Z2239⟩,⟨Z2947,(R Z6808 u4 4),Z2947,Z2947⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4207 u15 15) u79 79),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1503 29),(R Z5138 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z5644,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3086,(R Z6947 u24 24),Z3086,Z3086⟩⟩,⟨⟨Z988,Z4451,Z988,Z988⟩,⟨Z1765,(R (R Z5247 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5811,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,(R (R Z7396 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R (R Z7729 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R (R Z4758 u72 72) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,(R (R Z5363 u84 84) u100 100),Z2046,Z2046⟩,⟨Z2815,(R (R Z6670 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4036 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1422,(R (R Z4867 u72 72) u100 100),Z1422,Z1422⟩,⟨Z2256,Z5501,Z2256,Z2256⟩,⟨Z2990,(R Z6830 u4 4),Z2990,Z2990⟩⟩,⟨⟨Z696,(R (R Z4231 u15 15) u79 79),Z696,Z696⟩,⟨(R u93 Z1535 93),(R (R (R Z5195 u15 15) u79 79) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z5704,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7008 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1095,Z4539,Z1095,Z1095⟩,⟨Z1832,(R (R Z5266 u15 15) u79 79),Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z5978 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3512,(R (R Z7545 u64 64) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R (R Z7781 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1344,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1344,Z1344⟩,⟨(R Z2133 u106 106),(R Z5387 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2835,(R Z6737 u4 4),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5057 u15 15) u79 79) u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2302 45),(R Z5588 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3028,(R Z6848 u4 4),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4250 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z5744,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,Z7210,Z3211,Z3211⟩⟩,⟨⟨Z1136,(R Z4584 u100 100),Z1136,Z1136⟩,⟨Z1936,(R (R Z5284 u15 15) u79 79),Z1936,Z1936⟩,⟨(R (R Z2678 u84 84) u100 100),(R (R (R Z6028 u4 4) u64 64) u128 128),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,⟨Z3591,(R (R Z7604 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,(R (R Z7852 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1370,(R (R Z4797 u72 72) u84 84),Z1370,Z1370⟩,⟨Z2218,(R Z5415 u84 84),Z2218,Z2218⟩,⟨Z2882,(R (R (R Z6763 u4 4) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4180,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1485 93),(R Z5075 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z5615 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,(R Z6867 u4 4),Z3047,Z3047⟩⟩,⟨⟨(R Z932 u84 84),(R Z4330 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5230 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z5780 u100 100),Z2522,Z2522⟩,⟨Z3333,(R Z7320 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z1177,(R Z4652 u106 106),Z1177,Z1177⟩,⟨Z1969,(R (R Z5307 u15 15) u79 79),Z1969,Z1969⟩,⟨Z2754,Z6350,Z2754,Z2754⟩,⟨Z3644,(R Z7660 u24 24),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7706,(R u65 Z28 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4715,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2024 103),(R Z5346 u84 84),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2782,(R (R Z6568 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z290,(R Z4007 u72 72),Z290,Z290⟩,⟨Z1410,(R Z4838 u72 72),Z1410,Z1410⟩,⟨Z2243,(R Z5469 u100 100),Z2243,Z2243⟩,⟨Z2959,(R Z6815 u4 4),Z2959,Z2959⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R Z4212 u15 15) u79 79),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5151 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5659,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3093,(R Z6959 u24 24),Z3093,Z3093⟩⟩,⟨⟨Z1004,Z4470,Z1004,Z1004⟩,⟨(R u103 Z1808 103),(R (R Z5252 u15 15) u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),(R Z5841 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3454,(R Z7506 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R (R Z7740 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1321,(R Z4765 u72 72),Z1321,Z1321⟩,⟨Z2050,(R Z5369 u84 84),Z2050,Z2050⟩,⟨(R u103 Z2819 103),(R Z6714 u4 4),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4044 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1426,(R Z4874 u72 72),Z1426,Z1426⟩,⟨(R u12 Z2260 12),(R Z5547 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2996 u106 106),(R Z6836 u4 4),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4236 u15 15) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5199 u15 15) u79 79) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5710 u100 100) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7036 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4556 u100 100),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1841 u4 4),(R (R (R Z5271 u15 15) u79 79) u100 100),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2633,(R Z5988 u4 4),Z2633,Z2633⟩,⟨Z3531,(R (R Z7560 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R (R Z7802 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1350,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1350,Z1350⟩,⟨Z2158,(R (R Z5399 u84 84) u106 106),Z2158,Z2158⟩,⟨Z2846,(R (R (R Z6747 u4 4) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z460 12),Z4148,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5061 u15 15) u79 79),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2312 45),Z5596,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3032,(R Z6853 u4 4),Z3032,Z3032⟩⟩,⟨⟨Z883,(R Z4262 u84 84),Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5217 u15 15) u79 79),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z5754 u100 100) u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,Z7239,Z3237,Z3237⟩⟩,⟨⟨Z1142,(R Z4596 u106 106),Z1142,Z1142⟩,⟨Z1945,(R (R (R Z5295 u15 15) u79 79) u106 106),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6170,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,(R (R Z7629 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R Z4803 u72 72) u100 100),Z1383,Z1383⟩,⟨Z2223,Z5430,Z2223,Z2223⟩,⟨(R Z2890 u128 128),(R Z6771 u4 4),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z515 12),Z4188,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1489 93),(R Z5083 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5620,Z2329,Z2329⟩,⟨Z3051,(R Z6872 u4 4),Z3051,Z3051⟩⟩,⟨⟨Z941,Z4336,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5234 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5796 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3341,(R Z7341 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z1182,(R Z4660 u106 106),Z1182,Z1182⟩,⟨Z1974,(R (R Z5311 u15 15) u79 79),Z1974,Z1974⟩,⟨Z2763,(R Z6449 u24 24),Z2763,Z2763⟩,⟨Z3654,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z1195,(R Z4668 u106 106),Z1195,Z1195⟩,⟨(R u103 Z2008 103),(R Z5321 u84 84),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2771,Z6500,Z2771,Z2771⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨Z1395,(R Z4811 u72 72),Z1395,Z1395⟩,⟨Z2231,Z5438,Z2231,Z2231⟩,⟨(R u113 Z2927 113),(R Z6793 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4198 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1494 93),Z5099,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R Z5636 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,(R (R (R Z6883 u4 4) u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z979,Z4362,Z979,Z979⟩,⟨Z1736,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z5803,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3395,(R (R Z7352 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7716,(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),Z4731,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),(R Z5351 u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,(R (R Z6625 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4022 u72 72) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1415,(R (R Z4849 u72 72) u100 100),Z1415,Z1415⟩,⟨Z2248,Z5478,Z2248,Z2248⟩,⟨Z2972,(R (R Z6821 u4 4) u24 24),Z2972,Z2972⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4218 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5163,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R Z5670 u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4503,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R (R Z5257 u15 15) u79 79),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z5853,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3493,Z7519,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R (R Z7753 u64 64) u128 128),Z88⟩,⟨Z1330,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1330,Z1330⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5377 u84 84) u100 100),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u103 Z2827 103),(R Z6723 u4 4),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u24 24),(R (R Z4124 u15 15) u79 79),(R (R (R Z378 u4 4) u16 16) u24 24),(R (R (R Z378 u4 4) u16 16) u24 24)⟩,⟨Z1431,(R Z4892 u72 72),Z1431,Z1431⟩,⟨(R (R Z2291 u76 76) u106 106),Z5578,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3005,(R Z6841 u4 4),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4241 u15 15) u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5205 u15 15) u79 79) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2474 80),Z5720,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3201,(R (R Z7166 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z1125,(R Z4568 u100 100),Z1125,Z1125⟩,⟨(R u109 Z1905 109),(R (R (R Z5276 u15 15) u79 79) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2650,(R Z5998 u4 4),Z2650,Z2650⟩,⟨Z3564,(R Z7572 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R (R Z7826 u64 64) u128 128),Z139⟩,⟨Z1357,(R (R Z4788 u72 72) u84 84),Z1357,Z1357⟩,⟨Z2197,(R Z5404 u84 84),Z2197,Z2197⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6753 u4 4),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4156,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1473 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5604,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,(R Z6859 u4 4),Z3038,Z3038⟩⟩,⟨⟨Z908,(R Z4307 u84 84),Z908,Z908⟩,⟨(R u80 Z1644 80),(R (R Z5222 u15 15) u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),(R (R Z5769 u100 100) u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3261 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1147,Z4610,Z1147,Z1147⟩,⟨Z1950,(R (R Z5300 u15 15) u79 79),Z1950,Z1950⟩,⟨Z2736,(R (R Z6231 u64 64) u128 128),Z2736,Z2736⟩,⟨Z3620,(R Z7638 u24 24),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,Z7694,(R u65 Z21 65)⟩,⟨Z1199,Z4684,Z1199,Z1199⟩,⟨(R u103 Z2012 103),(R Z5337 u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2775,(R (R Z6532 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z261,(R (R (R Z3982 u15 15) u72 72) u79 79),Z261,Z261⟩,⟨Z1402,(R Z4824 u72 72),Z1402,Z1402⟩,⟨Z2236,Z5455,Z2236,Z2236⟩,⟨(R u113 Z2939 113),(R (R (R Z6805 u4 4) u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4202 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1499 93),Z5118,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z5641,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3080,Z6906,Z3080,Z3080⟩⟩,⟨⟨(R Z984 u84 84),(R Z4430 u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5244 u15 15) u79 79),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2555 113),Z5807,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3430,(R (R Z7387 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R (R Z7722 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),(R Z4753 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,(R Z5357 u84 84),Z2043,Z2043⟩,⟨Z2802,(R (R Z6651 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z299 u72 72),(R Z4031 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u12 Z1419 12),(R (R Z4864 u72 72) u100 100),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2253,Z5494,Z2253,Z2253⟩,⟨Z2983,(R (R Z6826 u4 4) u24 24),Z2983,Z2983⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),Z5182,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5698,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1082 93),Z4520,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R (R Z5262 u15 15) u79 79),Z1826,Z1826⟩,⟨(R u113 Z2613 113),(R Z5966 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3505,(R (R Z7530 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R (R Z7767 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1341,(R (R (R (R Z4774 u15 15) u72 72) u79 79) u100 100),Z1341,Z1341⟩,⟨Z2107,(R (R Z5383 u84 84) u106 106),Z2107,Z2107⟩,⟨Z2831,(R (R (R Z6730 u4 4) u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z440 65),Z4136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1443,(R Z4901 u72 72),Z1443,Z1443⟩,⟨(R u45 Z2297 45),Z5585,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,(R Z6845 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4246 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z5739,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3207 u128 128),Z7185,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1132,(R Z4579 u100 100),Z1132,Z1132⟩,⟨Z1924,(R (R Z5281 u15 15) u79 79),Z1924,Z1924⟩,⟨(R Z2675 u100 100),(R Z6006 u4 4),(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3572,(R (R Z7587 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3873,(R (R Z7842 u64 64) u128 128),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1364,(R (R Z4794 u72 72) u84 84),Z1364,Z1364⟩,⟨Z2211,(R Z5410 u84 84),Z2211,Z2211⟩,⟨Z2873,(R Z6757 u4 4),Z2873,Z2873⟩⟩,⟨⟨(R Z506 u76 76),Z4171,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5071 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z5611 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,(R Z6863 u4 4),Z3044,Z3044⟩⟩,⟨⟨Z929,Z4322,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5226 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5774 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R (R Z7291 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R Z1171 u24 24),Z4619,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1960,(R (R Z5304 u15 15) u79 79),Z1960,Z1960⟩,⟨Z2749,Z6270,Z2749,Z2749⟩,⟨Z3637,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7702,(R u65 Z25 65)⟩,⟨Z1236,Z4711,Z1236,Z1236⟩,⟨(R u103 Z2021 103),(R (R Z5342 u84 84) u100 100),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2779,(R (R Z6565 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z281,(R Z3992 u72 72),Z281,Z281⟩,⟨Z1407,(R (R Z4831 u72 72) u106 106),Z1407,Z1407⟩,⟨Z2240,(R Z5464 u100 100),Z2240,Z2240⟩,⟨Z2952,(R Z6810 u4 4),Z2952,Z2952⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R Z4208 u15 15) u79 79),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u29 Z1504 29),(R Z5141 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z5645,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3087,Z6948,Z3087,Z3087⟩⟩,⟨⟨Z991,Z4452,Z991,Z991⟩,⟨Z1773,(R (R (R Z5248 u15 15) u79 79) u100 100),Z1773,Z1773⟩,⟨Z2574,(R Z5838 u106 106),Z2574,Z2574⟩,⟨Z3439,(R Z7489 u24 24),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R (R Z7731 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),(R Z4759 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2047,(R Z5364 u84 84),Z2047,Z2047⟩,⟨(R u103 Z2816 103),(R (R Z6688 u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4039 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u12 Z1423 12),(R (R Z4869 u72 72) u106 106),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u12 Z2257 12),(R Z5522 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2993 u106 106),(R Z6831 u4 4),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4232 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z5196 u15 15) u79 79) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2456 u64 64),Z5706,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1114,Z4543,Z1114,Z1114⟩,⟨Z1835,(R (R Z5267 u15 15) u79 79),Z1835,Z1835⟩,⟨(R u113 Z2617 113),(R (R Z5982 u4 4) u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3527,Z7547,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R (R Z7786 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1347,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1347,Z1347⟩,⟨Z2150,(R Z5389 u84 84),Z2150,Z2150⟩,⟨Z2840,(R Z6738 u4 4),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1462 u76 76),(R (R Z5058 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2303 45),Z5593,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3029,(R Z6849 u4 4),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4251 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5213 u15 15) u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),Z5745,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3233 u64 64),Z7224,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1137,(R Z4587 u100 100),Z1137,Z1137⟩,⟨Z1937,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1937,Z1937⟩,⟨(R (R Z2679 u84 84) u100 100),Z6062,(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,⟨Z3595,(R (R Z7617 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,(R (R Z4798 u72 72) u84 84),Z1375,Z1375⟩,⟨Z2219,(R Z5416 u84 84),Z2219,Z2219⟩,⟨Z2885,(R Z6768 u4 4),Z2885,Z2885⟩⟩,⟨⟨(R Z510 u106 106),Z4183,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1486 93),(R Z5077 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z5616 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3048,(R (R (R Z6868 u4 4) u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R Z933 u84 84),(R Z4331 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5231 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5784 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,(R (R Z7331 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1179,(R Z4655 u106 106),Z1179,Z1179⟩,⟨Z1971,(R (R Z5308 u15 15) u79 79),Z1971,Z1971⟩,⟨Z2755,(R Z6353 u24 24),Z2755,Z2755⟩,⟨Z3649,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,Z7707,(R u65 Z29 65)⟩,⟨(R Z1251 u72 72),Z4716,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2025 103),(R Z5347 u84 84),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2783,Z6573,Z2783,Z2783⟩⟩,⟨⟨Z291,(R (R Z4010 u72 72) u100 100),Z291,Z291⟩,⟨Z1411,(R (R Z4842 u72 72) u106 106),Z1411,Z1411⟩,⟨Z2244,(R Z5471 u100 100),Z2244,Z2244⟩,⟨Z2962,(R (R (R Z6817 u4 4) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R (R Z4214 u15 15) u79 79) u100 100),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1508 29),(R Z5153 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2381 u106 106),Z5660,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3094,Z6966,Z3094,Z3094⟩⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z4478,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u103 Z1809 103),(R (R Z5253 u15 15) u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R Z5844 u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3455,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,Z7743,(R u65 Z68 65)⟩,⟨Z1322,(R Z4766 u72 72),Z1322,Z1322⟩,⟨(R u103 Z2058 103),(R Z5370 u84 84),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2820,(R Z6717 u4 4),Z2820,Z2820⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4047 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u12 Z1427 12),(R Z4875 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2261 12),(R Z5549 u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2997 u106 106),(R Z6837 u4 4),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4237 u15 15) u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5201 u15 15) u79 79) u84 84) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5711 u100 100),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4563 u100 100) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1844 u4 4),(R (R (R Z5272 u15 15) u79 79) u100 100),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2645,(R Z5990 u4 4),Z2645,Z2645⟩,⟨Z3536,(R (R Z7563 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,(R (R Z7807 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1353,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1353,Z1353⟩,⟨Z2159,(R (R Z5400 u84 84) u106 106),Z2159,Z2159⟩,⟨Z2852,(R Z6748 u4 4),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z463 12),(R Z4150 u100 100),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1468 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z5598 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3033,(R (R (R Z6855 u4 4) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z894,(R Z4266 u84 84),Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5218 u15 15) u79 79),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5755 u100 100),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3255,Z7245,Z3255,Z3255⟩⟩,⟨⟨Z1143,Z4600,Z1143,Z1143⟩,⟨Z1946,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z6182,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R (R Z7631 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z4804 u72 72),Z1388,Z1388⟩,⟨Z2224,Z5432,Z2224,Z2224⟩,⟨(R Z2891 u128 128),(R Z6772 u4 4),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),(R Z5084 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5621,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,(R (R (R Z6873 u4 4) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z945,(R Z4342 u106 106),Z945,Z945⟩,⟨Z1712,(R (R Z5235 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z5798 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z1183,(R Z4663 u106 106),Z1183,Z1183⟩,⟨Z1975,(R (R Z5312 u15 15) u79 79),Z1975,Z1975⟩,⟨Z2764,(R Z6451 u24 24),Z2764,Z2764⟩,⟨Z3656,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3674,Z7689,(R u1 Z18 1)⟩,⟨Z1196,(R Z4671 u106 106),Z1196,Z1196⟩,⟨(R u103 Z2009 103),(R Z5322 u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2772,Z6506,Z2772,Z2772⟩⟩,⟨⟨Z250,(R Z3978 u72 72),Z250,Z250⟩,⟨Z1396,(R Z4812 u72 72),Z1396,Z1396⟩,⟨Z2232,Z5441,Z2232,Z2232⟩,⟨(R u113 Z2928 113),(R (R Z6794 u4 4) u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4199 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5101,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z5638,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3075 u64 64),Z6901,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z980,Z4364,Z980,Z980⟩,⟨Z1737,(R (R Z5241 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z5804,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3397,(R (R Z7361 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R (R Z7717 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u29 Z1266 29),Z4732,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,(R Z5352 u84 84),Z2030,Z2030⟩,⟨Z2792,(R (R Z6626 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4023 u72 72) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u12 Z1416 12),(R Z4856 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2249 12),(R Z5489 u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2973,(R (R Z6822 u4 4) u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4219 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5172 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R Z5671 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3102,Z6982,Z3102,Z3102⟩⟩,⟨⟨(R u93 Z1070 93),Z4510,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R (R (R Z5258 u15 15) u79 79) u100 100),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z5854,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,(R (R Z7521 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R (R Z7758 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1333,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1333,Z1333⟩,⟨Z2083,(R (R Z5378 u84 84) u100 100),Z2083,Z2083⟩,⟨Z2828,(R Z6724 u4 4),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u24 24),(R Z4126 u84 84),(R (R (R Z379 u4 4) u16 16) u24 24),(R (R (R Z379 u4 4) u16 16) u24 24)⟩,⟨(R u12 Z1432 12),(R Z4896 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5580,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3006,(R Z6842 u4 4),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4242 u15 15) u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5206 u15 15) u79 79) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5721,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3202,(R (R Z7169 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z1127,(R Z4574 u100 100),Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R (R (R Z5278 u15 15) u79 79) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2651,(R Z6000 u4 4),Z2651,Z2651⟩,⟨Z3566,(R Z7573 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3864,(R (R Z7829 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1358,(R (R (R Z4789 u72 72) u84 84) u100 100),Z1358,Z1358⟩,⟨Z2198,(R Z5405 u84 84),Z2198,Z2198⟩,⟨Z2867,(R Z6754 u4 4),Z2867,Z2867⟩⟩,⟨⟨Z478,(R Z4162 u106 106),Z478,Z478⟩,⟨(R u29 Z1474 29),(R (R Z5068 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5605,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,(R Z6860 u4 4),Z3041,Z3041⟩⟩,⟨⟨Z926,(R Z4310 u84 84),Z926,Z926⟩,⟨(R u80 Z1646 80),(R (R Z5223 u15 15) u79 79),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2515 113),(R (R Z5770 u100 100) u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,(R (R Z7277 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1148,Z4612,Z1148,Z1148⟩,⟨Z1951,(R (R Z5301 u15 15) u79 79),Z1951,Z1951⟩,⟨Z2743,Z6238,Z2743,Z2743⟩,⟨Z3632,(R Z7641 u24 24),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R (R Z7696 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1200,Z4692,Z1200,Z1200⟩,⟨(R u103 Z2013 103),(R Z5338 u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2776,Z6533,Z2776,Z2776⟩⟩,⟨⟨Z262,(R (R (R Z3983 u15 15) u72 72) u79 79),Z262,Z262⟩,⟨Z1403,(R Z4825 u72 72),Z1403,Z1403⟩,⟨Z2237,(R Z5457 u106 106),Z2237,Z2237⟩,⟨Z2942,(R (R Z6806 u4 4) u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4203 u15 15) u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1501 29),Z5121,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z5642,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3081,(R (R Z6916 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨(R Z985 u84 84),Z4434,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z5245 u15 15) u79 79),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2556 113),Z5808,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3432,(R (R Z7391 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7723,(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R Z4754 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,(R Z5358 u84 84),Z2044,Z2044⟩,⟨Z2805,(R (R Z6652 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z300,(R Z4032 u72 72),Z300,Z300⟩,⟨Z1420,(R (R Z4865 u72 72) u100 100),Z1420,Z1420⟩,⟨Z2254,Z5496,Z2254,Z2254⟩,⟨Z2985,(R (R (R (R Z6828 u4 4) u24 24) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4228 u15 15) u79 79) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5193 u15 15) u79 79) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z5699,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6994,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4526 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,(R (R Z5264 u15 15) u79 79),Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R Z5968 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3506,Z7536,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,Z7770,(R u1 Z104 1)⟩,⟨Z1342,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1342,Z1342⟩,⟨(R u109 Z2121 109),(R Z5384 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),(R Z6734 u4 4),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1446,(R Z4902 u72 72),Z1446,Z1446⟩,⟨(R u45 Z2298 45),Z5586,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3023,(R Z6846 u4 4),Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4247 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z5741,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3208 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1133,(R Z4580 u100 100),Z1133,Z1133⟩,⟨Z1930,(R (R Z5282 u15 15) u79 79),Z1930,Z1930⟩,⟨(R Z2676 u84 84),(R Z6008 u4 4),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3575,(R (R Z7596 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3874,(R (R Z7847 u64 64) u128 128),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1368,(R (R Z4795 u72 72) u84 84),Z1368,Z1368⟩,⟨Z2212,(R Z5412 u84 84),Z2212,Z2212⟩,⟨Z2878,(R Z6758 u4 4),Z2878,Z2878⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4175,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),(R (R Z5072 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z5612 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,(R Z6864 u4 4),Z3045,Z3045⟩⟩,⟨⟨(R Z930 u84 84),Z4323,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5777 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3327,(R Z7308 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R Z1172 u24 24),Z4620,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1966,(R (R Z5305 u15 15) u79 79),Z1966,Z1966⟩,⟨Z2750,(R (R Z6289 u64 64) u128 128),Z2750,Z2750⟩,⟨Z3639,(R Z7655 u24 24),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,Z7703,(R u65 Z26 65)⟩,⟨Z1242,Z4712,Z1242,Z1242⟩,⟨(R u103 Z2022 103),(R Z5343 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,(R (R Z6566 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z282,(R Z3998 u72 72),Z282,Z282⟩,⟨Z1408,(R Z4835 u72 72),Z1408,Z1408⟩,⟨Z2241,(R Z5467 u100 100),Z2241,Z2241⟩,⟨Z2953,(R Z6811 u4 4),Z2953,Z2953⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R Z4210 u15 15) u79 79),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5148 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R Z5653 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3088,Z6954,Z3088,Z3088⟩⟩,⟨⟨Z993,Z4454,Z993,Z993⟩,⟨(R Z1788 u39 39),(R (R Z5249 u15 15) u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R Z5839 u106 106),Z2575,Z2575⟩,⟨Z3451,(R (R Z7500 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R (R Z7732 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1304,(R (R Z4761 u72 72) u106 106),Z1304,Z1304⟩,⟨Z2048,(R (R Z5366 u84 84) u106 106),Z2048,Z2048⟩,⟨Z2817,(R (R Z6706 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z4042 u72 72),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1424,(R Z4872 u72 72),Z1424,Z1424⟩,⟨(R u12 Z2258 12),Z5527,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2994,(R Z6832 u4 4),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4234 u15 15) u79 79),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1553,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z5707,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7022,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1116 u24 24),Z4547,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1839,(R (R (R Z5268 u15 15) u79 79) u100 100),Z1839,Z1839⟩,⟨Z2626,(R (R Z5984 u4 4) u24 24),Z2626,Z2626⟩,⟨Z3528,(R (R Z7551 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R (R Z7790 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1348,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1348,Z1348⟩,⟨Z2156,(R (R Z5397 u84 84) u106 106),Z2156,Z2156⟩,⟨Z2841,(R Z6741 u4 4),Z2841,Z2841⟩⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5059 u15 15) u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2305 45),Z5594,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3030,(R Z6850 u4 4),Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4252 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5215 u15 15) u79 79) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z5748,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z7227 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1139,(R Z4588 u100 100),Z1139,Z1139⟩,⟨Z1940,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1940,Z1940⟩,⟨(R (R Z2680 u84 84) u100 100),Z6064,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,⟨Z3613,(R (R Z7622 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1376,(R Z4799 u72 72),Z1376,Z1376⟩,⟨Z2220,(R Z5417 u84 84),Z2220,Z2220⟩,⟨(R Z2887 u128 128),(R Z6769 u4 4),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4184,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1487 93),(R Z5079 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z5618 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3049,(R Z6869 u4 4),Z3049,Z3049⟩⟩,⟨⟨Z934,(R Z4332 u100 100),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5232 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5785 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R Z7332 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z1180,(R Z4656 u106 106),Z1180,Z1180⟩,⟨Z1972,(R (R Z5309 u15 15) u79 79),Z1972,Z1972⟩,⟨Z2757,(R (R Z6446 u64 64) u128 128),Z2757,Z2757⟩,⟨Z3652,(R Z7668 u24 24),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,Z7708,(R u65 Z30 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4719,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2026 103),(R Z5348 u84 84),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2784,Z6584,Z2784,Z2784⟩⟩,⟨⟨Z292,(R (R Z4011 u72 72) u100 100),Z292,Z292⟩,⟨Z1412,(R Z4846 u72 72),Z1412,Z1412⟩,⟨Z2245,(R Z5472 u100 100),Z2245,Z2245⟩,⟨Z2963,(R (R Z6818 u4 4) u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4215 u15 15) u79 79) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5158 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5661,Z2382,Z2382⟩,⟨Z3098,(R Z6971 u24 24),Z3098,Z3098⟩⟩,⟨⟨(R (R Z1014 u4 4) u24 24),Z4496,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u103 Z1810 103),(R (R Z5254 u15 15) u79 79),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),(R Z5845 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3456,Z7512,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R (R Z7747 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1327,(R Z4767 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2059 103),(R (R Z5373 u84 84) u100 100),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2821 103),(R (R Z6719 u4 4) u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z357,(R Z4048 u72 72),Z357,Z357⟩,⟨Z1428,(R (R Z4885 u72 72) u106 106),Z1428,Z1428⟩,⟨(R u12 Z2262 12),(R Z5550 u100 100),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2998 u106 106),(R (R (R Z6838 u4 4) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z714,(R (R Z4238 u15 15) u79 79),Z714,Z714⟩,⟨(R u29 Z1564 29),(R (R (R Z5202 u15 15) u79 79) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5713 u100 100),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R (R (R Z7117 u24 24) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4564 u100 100) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,(R (R (R Z5273 u15 15) u79 79) u100 100),Z1871,Z1871⟩,⟨Z2646,(R Z5992 u4 4),Z2646,Z2646⟩,⟨Z3538,(R (R Z7565 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R (R Z7811 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1354,(R (R Z4784 u72 72) u84 84),Z1354,Z1354⟩,⟨Z2160,(R (R Z5401 u84 84) u106 106),Z2160,Z2160⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6750 u4 4),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4151 u100 100),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1470 29),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z5599,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,(R Z6856 u4 4),Z3034,Z3034⟩⟩,⟨⟨Z895,(R (R Z4274 u84 84) u100 100),Z895,Z895⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5219 u15 15) u79 79),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z5757 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3258 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1144,Z4603,Z1144,Z1144⟩,⟨Z1947,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6193,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3617,(R Z7633 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,(R (R Z4806 u72 72) u106 106),Z1389,Z1389⟩,⟨Z2225,(R Z5433 u100 100),Z2225,Z2225⟩,⟨(R Z2892 u128 128),(R Z6773 u4 4),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4194 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1491 93),Z5088,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R Z5633 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3054,(R (R (R Z6877 u4 4) u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z959,(R Z4343 u106 106),Z959,Z959⟩,⟨Z1723,(R (R Z5236 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R Z5799 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,Z7344,Z3385,Z3385⟩⟩,⟨⟨Z1184,(R Z4664 u106 106),Z1184,Z1184⟩,⟨Z1976,(R Z5316 u84 84),Z1976,Z1976⟩,⟨Z2768,(R Z6464 u24 24),Z2768,Z2768⟩,⟨Z3658,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7690,(R u65 Z19 65)⟩,⟨Z1197,(R Z4672 u106 106),Z1197,Z1197⟩,⟨(R u103 Z2010 103),(R Z5323 u84 84),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2773,Z6508,Z2773,Z2773⟩⟩,⟨⟨Z255,(R Z3979 u72 72),Z255,Z255⟩,⟨Z1400,(R (R Z4816 u72 72) u100 100),Z1400,Z1400⟩,⟨Z2234,Z5449,Z2234,Z2234⟩,⟨(R u113 Z2933 113),(R Z6795 u4 4),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4200 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),Z5116,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z5639,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3077 u64 64),Z6903,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z982,Z4380,Z982,Z982⟩,⟨Z1757,(R (R Z5242 u15 15) u79 79),Z1757,Z1757⟩,⟨(R u113 Z2553 113),Z5805,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3399,(R (R Z7376 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7718,(R u1 Z41 1)⟩,⟨Z1278,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1278,Z1278⟩,⟨Z2041,(R (R Z5353 u84 84) u100 100),Z2041,Z2041⟩,⟨Z2794,(R (R Z6628 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4024 u72 72) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1417,(R (R Z4859 u72 72) u100 100),Z1417,Z1417⟩,⟨(R u12 Z2251 12),(R Z5490 u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2976,(R (R Z6823 u4 4) u24 24),Z2976,Z2976⟩⟩,⟨⟨Z671,(R (R Z4220 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1530 93),(R Z5173 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5689 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3103 u128 128),Z6984,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4515 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,(R (R Z5259 u15 15) u79 79),Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z5857,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,Z7524,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R (R Z7762 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1335,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R (R Z5380 u84 84) u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R Z6725 u4 4),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z429,Z4130,Z429,Z429⟩,⟨(R u12 Z1433 12),(R Z4899 u72 72),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5582,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3008,(R Z6843 u4 4),Z3008,Z3008⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4243 u15 15) u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5207 u15 15) u79 79) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2479 80),Z5723,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3205 u128 128),Z7178,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1128,(R Z4575 u100 100),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5279 u15 15) u79 79),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2659,(R Z6001 u4 4),Z2659,Z2659⟩,⟨Z3568,(R Z7576 u24 24),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3866,(R (R Z7831 u64 64) u128 128),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1359,(R (R Z4790 u72 72) u84 84),Z1359,Z1359⟩,⟨Z2199,(R Z5408 u84 84),Z2199,Z2199⟩,⟨Z2870,(R Z6755 u4 4),Z2870,Z2870⟩⟩,⟨⟨Z491,(R Z4163 u106 106),Z491,Z491⟩,⟨(R u29 Z1475 29),(R (R Z5069 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),(R Z5608 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,(R Z6861 u4 4),Z3042,Z3042⟩⟩,⟨⟨Z927,Z4318,Z927,Z927⟩,⟨(R u80 Z1649 80),(R (R Z5224 u15 15) u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2516 113),(R (R Z5772 u100 100) u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R (R Z7289 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z1167,Z4615,Z1167,Z1167⟩,⟨Z1953,(R (R Z5302 u15 15) u79 79),Z1953,Z1953⟩,⟨Z2745,Z6252,Z2745,Z2745⟩,⟨Z3633,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7697,(R u65 Z23 65)⟩,⟨Z1229,Z4702,Z1229,Z1229⟩,⟨(R u103 Z2015 103),(R Z5340 u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,Z6541,Z2777,Z2777⟩⟩,⟨⟨Z263,(R (R (R Z3984 u15 15) u72 72) u79 79),Z263,Z263⟩,⟨Z1404,(R Z4826 u72 72),Z1404,Z1404⟩,⟨Z2238,Z5459,Z2238,Z2238⟩,⟨Z2946,(R Z6807 u4 4),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4206 u15 15) u79 79),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1502 29),Z5122,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5643,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3082,Z6924,Z3082,Z3082⟩⟩,⟨⟨(R Z986 u84 84),(R Z4442 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5246 u15 15) u79 79),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2557 113),Z5809,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,(R (R Z7394 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R (R Z7726 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R Z4755 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R Z5359 u84 84),Z2045,Z2045⟩,⟨(R Z2810 u39 39),Z6656,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z306,(R Z4035 u72 72),Z306,Z306⟩,⟨(R u12 Z1421 12),(R (R Z4866 u72 72) u100 100),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2255 12),Z5499,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2987,(R Z6829 u4 4),Z2987,Z2987⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4230 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5194 u15 15) u79 79) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5701,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7000 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1091,(R Z4527 u106 106),Z1091,Z1091⟩,⟨Z1830,(R (R Z5265 u15 15) u79 79),Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z5974 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3510,(R (R Z7538 u64 64) u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R (R Z7775 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1343,(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106),Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R Z5386 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),(R (R Z6736 u4 4) u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R Z4903 u72 72),Z1452,Z1452⟩,⟨(R u45 Z2299 45),Z5587,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3026,(R (R (R Z6847 u4 4) u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4248 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u79 79),(R (R Z5211 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2502 49),Z5743,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3209,Z7204,Z3209,Z3209⟩⟩,⟨⟨Z1134,(R Z4583 u100 100),Z1134,Z1134⟩,⟨Z1931,(R (R Z5283 u15 15) u79 79),Z1931,Z1931⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R (R Z6026 u4 4) u64 64) u128 128),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3589,Z7602,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3875,(R (R Z7851 u64 64) u128 128),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1369,(R (R Z4796 u72 72) u84 84),Z1369,Z1369⟩,⟨Z2217,(R Z5413 u84 84),Z2217,Z2217⟩,⟨Z2879,(R Z6761 u4 4),Z2879,Z2879⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4179,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),(R Z5073 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z5613 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,(R Z6865 u4 4),Z3046,Z3046⟩⟩,⟨⟨(R Z931 u84 84),Z4327,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5229 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R Z5778 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,(R (R Z7319 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z1175,(R Z4651 u106 106),Z1175,Z1175⟩,⟨Z1967,(R (R Z5306 u15 15) u79 79),Z1967,Z1967⟩,⟨Z2752,(R (R Z6290 u64 64) u128 128),Z2752,Z2752⟩,⟨Z3642,(R Z7657 u24 24),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R (R Z7704 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4714,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2023 103),(R (R Z5345 u84 84) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2781,(R (R Z6567 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z283,(R Z3999 u72 72),Z283,Z283⟩,⟨Z1409,(R Z4836 u72 72),Z1409,Z1409⟩,⟨Z2242,(R Z5468 u100 100),Z2242,Z2242⟩,⟨Z2958,(R Z6812 u4 4),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4211 u15 15) u79 79),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5150 u100 100) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z5654,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3092,(R (R Z6958 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z998,Z4462,Z998,Z998⟩,⟨(R Z1791 u39 39),(R (R (R Z5251 u15 15) u79 79) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),(R Z5840 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,(R Z7501 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,Z7733,(R u65 Z66 65)⟩,⟨Z1307,(R Z4764 u72 72),Z1307,Z1307⟩,⟨Z2049,(R Z5368 u84 84),Z2049,Z2049⟩,⟨Z2818,(R (R Z6708 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u103 Z342 103),(R Z4043 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1425 12),(R Z4873 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2259,(R (R Z5544 u100 100) u106 106),Z2259,Z2259⟩,⟨(R Z2995 u106 106),(R Z6833 u4 4),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4235 u15 15) u79 79),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5198 u15 15) u79 79) u84 84) u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5708 u100 100),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7030 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4555 u100 100),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1840 u4 4),(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2628,(R Z5986 u4 4),Z2628,Z2628⟩,⟨Z3530,(R (R Z7556 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3852,(R (R Z7795 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1349,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1349,Z1349⟩,⟨Z2157,(R (R Z5398 u84 84) u106 106),Z2157,Z2157⟩,⟨Z2843,(R Z6742 u4 4),Z2843,Z2843⟩⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5060 u15 15) u79 79),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2306 45),Z5595,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3031,(R Z6851 u4 4),Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4254 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5216 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z5752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R Z7235 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1140,(R Z4595 u106 106),Z1140,Z1140⟩,⟨Z1943,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3614,(R (R Z7626 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R Z4800 u72 72),Z1380,Z1380⟩,⟨Z2222,Z5428,Z2222,Z2222⟩,⟨(R Z2888 u128 128),(R Z6770 u4 4),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z512,Z4187,Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5081 u84 84) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z5619,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3050,(R Z6871 u4 4),Z3050,Z3050⟩⟩,⟨⟨Z936,Z4335,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5233 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5788 u100 100),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R Z7333 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z1181,(R Z4659 u106 106),Z1181,Z1181⟩,⟨Z1973,(R (R Z5310 u15 15) u79 79),Z1973,Z1973⟩,⟨Z2762,(R (R Z6448 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3653,(R Z7670 u24 24),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z7711 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4723,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2027 103),(R Z5349 u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2785,(R (R Z6598 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z293,(R (R Z4012 u72 72) u100 100),Z293,Z293⟩,⟨Z1413,(R Z4847 u72 72),Z1413,Z1413⟩,⟨(R u12 Z2246 12),Z5476,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2965,(R (R Z6819 u4 4) u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4216 u15 15) u79 79) u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1510 29),Z5159,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R Z5666 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3099 u128 128),(R Z6972 u24 24),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z1015 u4 4) u24 24),Z4499,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R Z1815 u100 100),(R (R Z5255 u15 15) u79 79),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2591 49),(R Z5848 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3458,Z7513,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7749,(R u65 Z70 65)⟩,⟨Z1328,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z1328,Z1328⟩,⟨(R u103 Z2064 103),(R (R (R Z5375 u84 84) u100 100) u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2822,(R Z6720 u4 4),Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),(R (R Z4122 u15 15) u79 79),(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨(R u12 Z1429 12),(R (R Z4886 u72 72) u106 106),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2274,(R Z5570 u106 106),Z2274,Z2274⟩,⟨Z2999,(R Z6839 u4 4),Z2999,Z2999⟩⟩,⟨⟨Z722,(R (R Z4239 u15 15) u79 79),Z722,Z722⟩,⟨(R u29 Z1566 29),(R (R (R Z5203 u15 15) u79 79) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2468 80),(R Z5715 u100 100),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3182 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1122,(R Z4565 u100 100),Z1122,Z1122⟩,⟨(R Z1894 u39 39),(R (R (R Z5274 u15 15) u79 79) u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2647,(R Z5994 u4 4),Z2647,Z2647⟩,⟨Z3559,(R Z7567 u24 24),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R (R Z7816 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1355,(R (R Z4785 u72 72) u84 84),Z1355,Z1355⟩,⟨Z2162,(R (R Z5402 u84 84) u106 106),Z2162,Z2162⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6751 u4 4),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4152 u100 100),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1471 29),(R (R Z5064 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R Z5601 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,(R Z6857 u4 4),Z3035,Z3035⟩⟩,⟨⟨Z906,(R (R Z4286 u84 84) u106 106),Z906,Z906⟩,⟨(R u80 Z1638 80),(R (R Z5220 u15 15) u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),(R Z5760 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3259 u128 128),Z7250,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1145,Z4607,Z1145,Z1145⟩,⟨Z1948,(R (R Z5298 u15 15) u79 79),Z1948,Z1948⟩,⟨Z2731,(R (R Z6229 u64 64) u128 128),Z2731,Z2731⟩,⟨Z3618,(R Z7636 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1391,(R Z4809 u72 72),Z1391,Z1391⟩,⟨Z2229,Z5434,Z2229,Z2229⟩,⟨(R u49 Z2895 49),(R Z6777 u4 4),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R (R Z4195 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1492 93),(R Z5092 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z5634 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,(R (R (R Z6880 u4 4) u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z960,Z4355,Z960,Z960⟩,⟨Z1733,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1733,Z1733⟩,⟨(R u113 Z2549 113),(R Z5800 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3393,Z7346,Z3393,Z3393⟩⟩,⟨⟨Z1186,(R Z4666 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2004 103),(R (R Z5317 u84 84) u100 100),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2769,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2769,Z2769⟩,⟨Z3660,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31877 ok31877)
