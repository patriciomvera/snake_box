import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s32188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980385985) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 1008918479804039244) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 9298113871936450363438) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 129751768203276) (lf 778333) (lf 778333))) (node (node (lf 2751537159) (lf 3408175) (lf 2751537159) (lf 2751537159)) (node (lf 11745468587) (lf 9297942723055982067736) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 117660629778496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827427) (lf 101165136543766) (lf 827427) (lf 827427))) (node (node (lf 18253709320) (lf 3408225) (lf 18253709320) (lf 18253709320)) (node (lf 12282388627) (lf 98966650126366) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 972862741059141644) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 13960249412) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 117659019165736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 7969669054559328321544) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 8560262118987189125158) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 1008922877850550356) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564855) (lf 7896125296833490157620) (lf 1564855) (lf 1564855)) (node (lf 1663131) (lf 13959806990) (lf 1663131) (lf 1663131))) (node (node (lf 900812293645844612) (lf 3350935) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218155) (lf 109961363914776) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964745) (lf 8265096220299510841420) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 8560036930209727168534) (lf 1990851) (lf 1990851))) (node (node (lf 3556941829) (lf 3244397) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740197) (lf 8265060166213724373022) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 13154607172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 15839395948) (lf 7315742763) (lf 7315742763))) (node (node (lf 119307280507029) (lf 819749701120606252) (lf 119307280507029) (lf 119307280507029)) (node (lf 11511025036863824265240) (lf 8265006130714777223212) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748119) (lf 6789140484234552836104) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676543674628493180980) (lf 8560262128882793775160) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 16912769148) (lf 57728185999399) (lf 57728185999399)) (node (lf 1597507) (lf 105565330604086) (lf 1597507) (lf 1597507)) (node (lf 16980353237) (lf 8707908115977032499214) (lf 16980353237) (lf 16980353237))) (node (node (lf 368653) (lf 3227975) (lf 368653) (lf 368653)) (node (lf 11142328842320922066958) (lf 117657945423896) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125705) (lf 138546787516494) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 8560262110191096102934) (lf 16443580645) (lf 16443580645))) (node (node (lf 1237015) (lf 3309943) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 10604118046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 1044925283906158628) (lf 5839151123) (lf 5839151123)) (node (lf 110016824868412175078228012) (lf 6789149506826970382372) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269899) (lf 878307492533633076) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 117659287601196) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 7969876220142187741192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65427854778423) (lf 9002983993249698086980) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 4764852231) (lf 4764852231)) (node (lf 12416524453) (lf 6420241640352802766872) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 7231952420594004721684) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5301854223) (lf 3359063) (lf 5301854223) (lf 5301854223)) (node (lf 11745468585) (lf 7084324430306089467934) (lf 11745468585) (lf 11745468585)) (node (lf 8560262142083443769480) (lf 16912449648) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 118758396592166) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834823) (lf 954852741401444376) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 819747498674798632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 76974940848136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856700463) (lf 936849888703348774) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 864786791201767470) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 8707836055084459556872) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050138345532) (lf 1062968273274765400) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 13690830915) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 123156980039726) (lf 4362592311) (lf 4362592311)) (node (lf 778315) (lf 7969885229540465754124) (lf 778315) (lf 778315))) (node (node (lf 4899151881) (lf 3277107) (lf 4899151881) (lf 4899151881)) (node (lf 15772016811) (lf 7084369463003828371480) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 112163608428616) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 118757322850326) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 100066161770526) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301381) (lf 828747553117241358) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960348811304) (lf 130855037943876) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 31337759301641) (lf 10603749406) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 7822203208151649861676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 91268592222216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 7305793459875714990136) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1089541) (lf 3260681) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 14228676692) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 98963563331636) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 130851414065166) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 8265060162915189489688) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 123158993305676) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 8560117995003019984918) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 1008893184392675358) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879339945998) (lf 14496784472) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943819) (lf 127557845188696) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 94568939372588) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974313) (lf 8265060173910305767468) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 9076536749378697986056) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 7969885260326791331908) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 7084261376612771282968) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 8265060179407863906358) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 108861583835156) (lf 6510338127) (lf 6510338127))) (node (node (lf 112711552835723) (lf 3457353) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452175) (lf 10201464856) (lf 11745452175) (lf 11745452175)) (node (lf 114912455598217) (lf 1008922872280514644) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 91270471270436) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 7822194198753371848744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 114360350629926) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 8707610890496253411364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 156136825651212) (lf 12080930868) (lf 156136825651212) (lf 156136825651212)) (node (lf 516139) (lf 11543642156) (lf 516139) (lf 516139)) (node (lf 53332287348809) (lf 9076680864566774104072) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 1044949476047650886) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 7822194189957278826520) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 109964048269376) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556818520) (lf 7305793440084505690132) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 96217938911371) (lf 3211609) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564794618024) (lf 8264916051025648255006) (lf 105564794618024) (lf 105564794618024)) (node (lf 7181295691) (lf 738675560167014408) (lf 7181295691) (lf 7181295691)) (node (lf 6912794663) (lf 134151559610406) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 10201096216) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 900812291967615016) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530389) (lf 6124958618387998687240) (lf 119311307530389) (lf 119311307530389)) (node (lf 13503516619794991923246) (lf 7305793449980110340134) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 7896125293534955274286) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509721) (lf 9003074032256896827400) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980484317) (lf 1071986467645800556) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 117653516173379) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 81373390077966) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3424567) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403964965) (lf 8264961083723387158552) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 123158724870216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 134150485868566) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3260771) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 7822284265248361283614) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306960629957) (lf 738675560972320788) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 118760544075846) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 48929945329673) (lf 783718705078321192) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 810742498443296812) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254343) (lf 13959757832) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 8560181064089500958776) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 14362894422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 175926223028284) (lf 8265105214304626065460) (lf 175926223028284) (lf 175926223028284)) (node (lf 761941) (lf 8560027918612425900046) (lf 761941) (lf 761941))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 963853888912998424) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 116555749425230) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 7969876227838769135638) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136316053) (lf 3506545) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859493557) (lf 8265096195010743402526) (lf 134702859493557) (lf 134702859493557)) (node (lf 15034097868) (lf 16375832692) (lf 15034097868) (lf 15034097868)) (node (lf 59930564993069) (lf 135254426697816) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 828746454143238280) (lf 11544059948) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703145) (lf 94565516820524) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164759) (lf 8560036922513145774088) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980628) (lf 9076689904751377694788) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 8264852997332330070040) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 1008906378532208694) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 129752305074196) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828891447050372) (lf 3490125) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452263) (lf 7084306415907579953182) (lf 16040452263) (lf 16040452263)) (node (lf 128107668971721) (lf 1008923971792142422) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 13959987236) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832446984199) (lf 3441021) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772698647) (lf 7822203205952626606120) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 891820488761327684) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135037413930598604) (lf 7305793448880598712356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1288081174635470870) (lf 1008913531129298998) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564861) (lf 98967723868206) (lf 1564861) (lf 1564861)) (node (lf 53332287332377) (lf 9002902895471056437256) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 1107999870830952518) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 10134610055) (lf 10134610055)) (node (lf 15637749897) (lf 94568200896536) (lf 15637749897) (lf 15637749897)) (node (lf 8412634141899923931268) (lf 963875879145553984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321425) (lf 8781541973183208931348) (lf 15101321425) (lf 15101321425))) (node (node (lf 95667109314694) (lf 3359067) (lf 95667109314694) (lf 95667109314694)) (node (lf 12886311080) (lf 7084333437505344225310) (lf 12886311080) (lf 12886311080)) (node (lf 15772246155) (lf 114359612276744) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 13960151096) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 878296495940796446) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 8265060171711282511912) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007239381) (lf 7969660047360073564168) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946281) (lf 8560181054193896308774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1466531) (lf 13422362659) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 963865983540903982) (lf 4094074925) (lf 4094074925)) (node (lf 119311307448473) (lf 90169349013516) (lf 119311307448473) (lf 119311307448473)) (node (lf 2023647) (lf 9076843038133824847960) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1335374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 91268994875406) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111941) (lf 3359035) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856059404) (lf 7896071238244798824472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964805) (lf 963882476215320652) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 7305649325995941199894) (lf 1892515) (lf 1892515))) (node (node (lf 1677893637) (lf 3211625) (lf 1677893637) (lf 1677893637)) (node (lf 64325524299813) (lf 7527172388865490616350) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117504253868195217548) (lf 11007123492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108541313192) (lf 134153707094086) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10330573028832560988180) (lf 1008913530189774888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 7527091331768779194412) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151174) (lf 130851011411976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329300565) (lf 1062963873617641528) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 1335408) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581247) (lf 138550545711156) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 8781532962685419290638) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 7896161310237346398232) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013063) (lf 14362001486) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564549) (lf 8560181045397803286550) (lf 7852564549) (lf 7852564549))) (node (node (lf 954862087250813074) (lf 3309941) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996881045) (lf 117658348077086) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 828752501791981604) (lf 5839167571) (lf 5839167571)) (node (lf 62129722466349) (lf 135255768875116) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972878684850667656) (lf 864786796906020910) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992488) (lf 8265096202707324796972) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8191327264458147414166) (lf 8560117987306438590472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298262528114529304756) (lf 1071971073677705284) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 1543577607) (lf 1543577607)) (node (lf 15637749927) (lf 6346436649659320827928) (lf 15637749927) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 963870383332311094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 7305649324896429572116) (lf 1827031) (lf 1827031))) (node (node (lf 2080497675) (lf 3539279) (lf 2080497675) (lf 2080497675)) (node (lf 96218744414351) (lf 92369580261406) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 138552827412566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 101166210285606) (lf 7986815079) (lf 7986815079))) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 7527091329569755938856) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 972886381565771846) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 8707836070477622345764) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 855771350710796430) (lf 1135007172595253302) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565912) (lf 1071971069651173384) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1024123) (lf 9002983994349209714758) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 7895990173451506008088) (lf 3154485291) (lf 3154485291)) (node (lf 47834058006599) (lf 8265096213702441074752) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101272273) (lf 8707836061681529323540) (lf 15101272273) (lf 15101272273))) (node (node (lf 1006739465) (lf 3490139) (lf 1006739465) (lf 1006739465)) (node (lf 92487031301390908245950482) (lf 95668115193886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12249052438445024641036) (lf 1107970729612066824) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781927) (lf 130854232637496) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026205551489900690) (lf 918823944785068062) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 1134999473396236328) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 6051207670890045292552) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 1062963872409681958) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414891845003001860) (lf 112155421147203) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 1135002771931119662) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638552) (lf 108861046964236) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 135255903944894))))) (node (node (node (node (node (lf 155653) (lf 16913268928) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 112163273179212) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 8265105211006091182126) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 134149814779916) (lf 761931) (lf 761931))) (node (node (lf 4899020807) (lf 3457327) (lf 4899020807) (lf 4899020807)) (node (lf 11611234443) (lf 7896017195049270280216) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 107762206408726) (lf 876647) (lf 876647))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 7822239229252087496734) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 1044920335097200652) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040680) (lf 118760409858116) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13745439023113) (lf 107212987826206) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 123156577386536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 8559964864919107715080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 8707836071577133973542) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 116561319690324) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 112162266251316) (lf 12819226783) (lf 12819226783)) (node (lf 999920077649821850) (lf 118756785979406) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 918817892102406168) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 116561923440716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 7305739397988488773654) (lf 1990819) (lf 1990819))) (node (node (lf 5704687637) (lf 3162479) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740181) (lf 918821192918990878) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028197523471) (lf 13288824902) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 15973613678) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462601) (lf 864785697394393132) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511056563710617518104) (lf 105564659515436) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 122610110881991) (lf 7969732104954111623176) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 9076770962947600744504) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 16912449603) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 82473304375316) (lf 16980353229) (lf 16980353229))) (node (node (lf 630797) (lf 3293511) (lf 630797) (lf 630797)) (node (lf 11142328850567594852366) (lf 9298122867041077215256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147913) (lf 16912449614) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 8707836062781040951318) (lf 15638241477) (lf 15638241477))) (node (node (lf 30238650343447) (lf 3342711) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 1134993975838375966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 828753601303609382) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639757) (lf 7305658340891777351716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 156134677839884) (lf 954862087988478004) (lf 156134677839884) (lf 156134677839884)) (node (lf 499763) (lf 1008900882047959084) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 8560172030501967134728) (lf 1777753) (lf 1777753)) (node (lf 1684411689229664342) (lf 9076770969544670511172) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (node (lf 11342749833) (lf 6715389545532692463640) (lf 11342749833) (lf 11342749833)) (node (lf 112713432342661) (lf 12214730806) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 7305739396888977145876) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5301985295) (lf 3408215) (lf 5301985295) (lf 5301985295)) (node (lf 12953444525) (lf 7379472335485979164702) (lf 12953444525) (lf 12953444525)) (node (lf 8560262142083443753096) (lf 698139315229851656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 127554489745446) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879239) (lf 1008913529116033048) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957927) (lf 100066832859176) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 8707493781512778776584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 61030076637231) (lf 7969822193439333613606) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 7822284274044454305838) (lf 1400987) (lf 1400987)) (node (lf 119311441764553) (lf 9002983960264349253640) (lf 119311441764553) (lf 119311441764553)) (node (lf 16980549869) (lf 1071975472529522776) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 13691805772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 9298167915131978907694) (lf 4362592303) (lf 4362592303)) (node (lf 1007711) (lf 972891878117277708) (lf 1007711) (lf 1007711))) (node (node (lf 4899282953) (lf 3391797) (lf 4899282953) (lf 4899282953)) (node (lf 15771984011) (lf 7379517368183718068248) (lf 15771984011) (lf 15771984011)) (node (lf 118210990497927) (lf 13422411848) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 127553416003606) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3539297) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 7379562407478526738462) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 114359612325902) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960214593576) (lf 134153572876356) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 48929945346057) (lf 13087522846) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 101164197019656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 936856486981173304) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (node (lf 127005338427527) (lf 1135023665269669972) (lf 127005338427527) (lf 127005338427527)) (node (lf 1441187619047702584) (lf 12080234548) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794717) (lf 134149948997646) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 12684992653) (lf 918817894384107544) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745161) (lf 13691125836) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 9076626829067826954262) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 86868935426078) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879339913230) (lf 15570526312) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1071986469458493610) (lf 129756868477016) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307280490633) (lf 954870334929666092) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107974297) (lf 112161729380396) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415255) (lf 6789149491433807593480) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 8560181070686570725444) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 7526983234382605828120) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 112162400469046) (lf 1614019) (lf 1614019)) (node (lf 6510338079) (lf 13959856148) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 3244363) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 1134990677303492632) (lf 16040452267) (lf 16040452267)) (node (lf 128107668906181) (lf 123159530176596) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 101166076067876) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836371475) (lf 3375485) (lf 47830836371475) (lf 47830836371475)) (node (lf 1499191) (lf 7895981175048344272936) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 972868789379727398) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 7305739405685070168100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302559) (lf 13087703092) (lf 1302559) (lf 1302559)) (node (lf 1007679) (lf 138550008840236) (lf 1007679) (lf 1007679)) (node (lf 53332287348761) (lf 936857583271591944) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 1062963874557165638) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 7895981166252251250712) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 918839882334961728) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556802136) (lf 936857584076898324) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 96217938911367) (lf 3277145) (lf 96217938911367) (lf 96217938911367)) (node (lf 11678351528) (lf 774706004842872862) (lf 11678351528) (lf 11678351528)) (node (lf 99740291179273090748661770) (lf 747682759421771784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 135251071254566) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145171) (lf 13087473688) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 109962437656616) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319301) (lf 8559928836122088685576) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040943791) (lf 936856485773213734) (lf 16040943791) (lf 16040943791))) (node (node (lf 1351843) (lf 12885450816) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 8265060175009817395246) (lf 4362575917) (lf 4362575917)) (node (lf 119311441666201) (lf 81373255860236) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980484285) (lf 1099008065410072684) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 123158389325902) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 100067638165556) (lf 4228243487) (lf 4228243487)) (node (lf 1810635) (lf 82472901722126) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3178809) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 13422690376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 135249997512726) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 864777997390446622) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793800333) (lf 747682760227078164) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542568) (lf 127556637229126) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 48932092846101) (lf 864783498371137576) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 98967589650476) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106488855) (lf 118756383326216) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415253) (lf 9076689898154307928120) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 15033720928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028280) (lf 117659824472116) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 8560036925811680657422) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 1008889885857792024) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 14227767374) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852630117) (lf 9076680872263355498518) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136283269) (lf 3539315) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 116558836432926) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034097864) (lf 16510050422) (lf 15034097864) (lf 15034097864)) (node (lf 68727060930661) (lf 129757942218856) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 972861642219094152) (lf 13087637548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703129) (lf 11543363628) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 8707610875103090622472) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980596) (lf 972891881875374148) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 711652311524687896) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 12214452278) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 134150351650836) (lf 15101321431) (lf 15101321431))) (node (node (lf 112161729912970) (lf 3359055) (lf 112161729912970) (lf 112161729912970)) (node (lf 12819226767) (lf 7822176178857304195102) (lf 12819226767) (lf 12819226767)) (node (lf 119311039013001) (lf 123159664394326) (lf 119311039013001) (lf 119311039013001)) (node (lf 9003074085041038983332) (lf 118758262374436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84023517546404981246148614) (lf 3473789) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 8264925063722461151272) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 972885282054144068) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135037413930598572) (lf 7969885242734605287460) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1288081174635470862) (lf 100066497790006) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 48933972287513) (lf 972891877848842248) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577650871) (lf 8560262136579375169606) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 9297933715856727310360) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 105560633098304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890961617) (lf 972891878654148628) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95668115988618) (lf 3391835) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466419) (lf 7895990176750040891422) (lf 1466419) (lf 1466419)) (node (lf 1053954476615417994) (lf 972862740790706184) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 118759604551736) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145159) (lf 783715955963707422) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 112161460944936) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237781) (lf 8559955857719852957704) (lf 121510599237781) (lf 121510599237781)) (node (lf 202317723713644) (lf 8781541983078813581350) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1351717) (lf 13423108168) (lf 1351717) (lf 1351717)) (node (lf 499765) (lf 1008901980485697582) (lf 499765) (lf 499765)) (node (lf 123709622395033) (lf 91268860657676) (lf 123709622395033) (lf 123709622395033)) (node (lf 2023615) (lf 8781713156148537688168) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 639043) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 105565196386356) (lf 1581247) (lf 1581247)) (node (lf 1826971) (lf 101164599672846) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856010252) (lf 8265006119719660945432) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259987013) (lf 1008918473160114252) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 8560027923010472411158) (lf 1990891) (lf 1990891))) (node (node (lf 3556974613) (lf 3260777) (lf 3556974613) (lf 3556974613)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 11141341222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108407095464) (lf 135253218738246) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10330573028832560988168) (lf 11274616867) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 8264961094718503436332) (lf 35737953542169) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 134149546344456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 1071971072872398904) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630683653) (lf 3522835) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 1597552) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 7527136373262611120182) (lf 12953559225) (lf 12953559225)) (node (lf 15101305037) (lf 1062963870799069198) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 61027123585063) (lf 8265096191712208519192) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035271) (lf 15033172046) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1044949472826425366) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230218758660702340) (lf 3162487) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 1008893185466564638) (lf 134702859460757) (lf 134702859460757)) (node (lf 7718215763) (lf 882795697320525860) (lf 7718215763) (lf 7718215763)) (node (lf 59930162339885) (lf 134156391448686) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 972878684850651272) (lf 954870335063883822) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 116559775957036) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571222) (lf 8707691939896383438856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041811574325428) (lf 1098992671441977412) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 6715371531134182948888) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 117659958689846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 7969732111551181389844) (lf 14967038111) (lf 14967038111))) (node (node (lf 2080497671) (lf 3391829) (lf 2080497671) (lf 2080497671)) (node (lf 105015105872015) (lf 9297915704756752678942) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 15033303136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567))) (node (node (lf 87421443301511) (lf 116561319460899) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 819747496393097256) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 1044943975603830854) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135037413527748780) (lf 8707908128071660404772) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 999886538786652302) (lf 918839888039215168) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 12691760790363645214744) (lf 1098992667415445512) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007731) (lf 9003056051943247773766) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 13356032135) (lf 13356032135)) (node (lf 3154468875) (lf 8264925054926368129048) (lf 3154468875) (lf 3154468875)) (node (lf 56630687948871) (lf 116561118134336) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714764496) (lf 8707908119275567382548) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 149534520999944) (lf 3539291) (lf 149534520999944) (lf 149534520999944)) (node (lf 12282405043) (lf 9297942726354516951070) (lf 12282405043) (lf 12282405043)) (node (lf 12249124504285601153036) (lf 10403020812) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15503777959) (lf 134152767569976) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026202252887867526) (lf 918841536971112478) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 954855487496159272) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 6124994647185017716744) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 1071971071664439334) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274414894044026257412) (lf 112163272900684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1024061) (lf 7896161322331974303790) (lf 1024061) (lf 1024061)) (node (lf 977398781112287384) (lf 13959790604) (lf 977398781112287384) (lf 977398781112287384)) (lf 2072801))))) (node (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 13690830883) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 963865985285799982) (lf 16980091053) (lf 16980091053)) (node (lf 1007709) (lf 135249326424076) (lf 1007709) (lf 1007709))) (node (node (lf 40134925950981) (lf 3506479) (lf 40134925950981) (lf 40134925950981)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 12885819456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 108861718052886) (lf 942183) (lf 942183))) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 8264961087021922041886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 10403037198) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 127556503011396) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 31337759301653) (lf 10603487262) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 11275206696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 8707538817509052563464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 8707908129171172032550) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 14228414548) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564847) (lf 963869282075787316) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 127552879132686) (lf 6510321749) (lf 6510321749))) (node (node (lf 900812294652502150) (lf 3408193) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12684992677) (lf 7822338305145354944536) (lf 12684992677) (lf 12684992677)) (node (lf 57730333745221) (lf 963882477960216652) (lf 57730333745221) (lf 57730333745221)) (node (lf 1597603) (lf 936849887629606934) (lf 1597603) (lf 1597603))) (node (node (lf 83418980840614172431630340) (lf 3244399) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 112160789856286) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423038629232654) (lf 1704091) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726091) (lf 16376266868) (lf 15906726091) (lf 15906726091))) (node (node (lf 119307280507017) (lf 878307491996762156) (lf 119307280507017) (lf 119307280507017)) (node (lf 11511056563710483300376) (lf 109962706092076) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122610110881943) (lf 8560027915313891016712) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 8707908139066776682552) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 16913031292) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 918834384776822838) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 101165002326036) (lf 1826911) (lf 1826911))) (node (node (lf 5167751181) (lf 3342663) (lf 5167751181) (lf 5167751181)) (node (lf 11142328850567594819598) (lf 123155503644696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311039013061) (lf 8265105231896812109908) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 8707908120375079010326) (lf 15638241445) (lf 15638241445))) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 138549069316126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 882796796832153638) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 7969741127546529169444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 156136825323532) (lf 954870335466537012) (lf 156136825323532) (lf 156136825323532)) (node (lf 499755) (lf 123156845821996) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 8707745983091911983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 1684411689229664310) (lf 8707908145663846449220) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 4764917767) (lf 4764917767)) (node (lf 15637749925) (lf 7527046284777389129752) (lf 15637749925) (lf 15637749925)) (node (lf 117111478853765) (lf 138550679928886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 7969822183543728963604) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43433863536651) (lf 3424599) (lf 43433863536651) (lf 43433863536651)) (node (lf 12953444521) (lf 7527046288075924013086) (lf 12953444521) (lf 12953444521)) (node (lf 1663051) (lf 698140414741495816) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 129753513033766) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782161559) (lf 10200834072) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 9297978760649094119464) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 78074452492296) (lf 119311307530437) (lf 119311307530437)) (node (lf 61029808201775) (lf 8560118003799113007142) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 105564793733166) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441764505) (lf 8707908112678497615880) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980549853) (lf 1062977069367787624) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1135019269370642508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 11677859886) (lf 4362592287) (lf 4362592287)) (node (lf 12765696389844770111562) (lf 8707836057283482812428) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 819738700300075032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 116561655005256) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 129752439291926) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3162467) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 7527136360068471586846) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 1044920335231418382) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 135253084520516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48932092846103) (lf 1134996726899245086) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834291348) (lf 107761266884616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16309182643) (lf 936857586492817464) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 14362632278) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 1135006070466002996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 135249460641806) (lf 6241820749) (lf 6241820749))) (node (node (lf 9814001136676590682123) (lf 3522881) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 15906349229) (lf 112160387203096) (lf 15906349229) (lf 15906349229)) (node (lf 12101460469257547055112) (lf 138552156323916) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852597349) (lf 7305793441184017317910) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190661) (lf 3457393) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 10603839518) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 15838961772) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 130856380121176) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007061) (lf 107213927350316) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 963864884029276204) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 936839991085285384) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 8707755023276515573828) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 711652309242986520) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 9298077847537477845046) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 118757188632596) (lf 6376054863) (lf 6376054863))) (node (node (lf 94567463469188) (lf 3391821) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (node (lf 119310502109321) (lf 14227996756) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 107763145932836) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836371463) (lf 3391869) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772796967) (lf 94569274638376) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1044926383417786406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130307497500845) (lf 7969822192339821985828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1288063580368977934) (lf 100066497511478) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 417835) (lf 7896017207143898185774) (lf 417835) (lf 417835)) (node (lf 48934106505241) (lf 7969885227341442498568) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880247) (lf 1071971073811923014) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 8264916047727113371672) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 7896125303430559924288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025179345) (lf 7969885233938512265236) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 783713206178758790) (lf 3293529) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12886327468) (lf 94568603549726) (lf 12886327468) (lf 12886327468)) (node (lf 15772262603) (lf 828747552714588168) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 107764488110136) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488007) (lf 1134996726496591896) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 9298059825442386935848) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 81372987424776) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 936857585284857894) (lf 16040911023) (lf 16040911023))) (node (node (lf 1368227) (lf 13087801408) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 112161863598126) (lf 532541) (lf 532541)) (node (lf 123709622493385) (lf 7231790286609372577804) (lf 123709622493385) (lf 123709622493385)) (node (lf 1139544861982818492) (lf 1108016364176457838) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 7516831811) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 864790089736650804) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 936831195394785294) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3211577) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068316684945203691532) (lf 9297978751853001097240) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575395639430) (lf 138551887888456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 6125057705276382412822) (lf 1990887) (lf 1990887))) (node (node (lf 3556941843) (lf 3342691) (lf 3556941843) (lf 3556941843)) (node (lf 64325255864357) (lf 105563719991326) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 1044920335634071572) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 129755660517446) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48932092846089) (lf 900812289283219496) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 9297969755648862617644) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254295) (lf 127552476479496) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329415221) (lf 972891881070067768) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 15033172035) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223011896) (lf 123157382692916) (lf 175926223011896) (lf 175926223011896)) (node (lf 761933) (lf 936849887092736014) (lf 761933) (lf 761933))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 10201186328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 1008923970718318670) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 936857584211116054) (lf 7315693637) (lf 7315693637))) (node (node (lf 810731505810817156) (lf 3195253) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 8265105202209998159902) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 16509788278) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727060930637) (lf 134155988795496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 972878684850667668) (lf 1135001675037114412) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101716973658265) (lf 1135001672419491884) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116066455) (lf 9076545756577952743432) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 1044949475913433156) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 86871619387416) (lf 12416524455) (lf 12416524455)) (node (lf 55531042086981) (lf 8265096208204882935862) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843423) (lf 135249863294996) (lf 1843423) (lf 1843423))) (node (node (lf 112161729912964) (lf 3457359) (lf 112161729912964) (lf 112161729912964)) (node (lf 16040583343) (lf 8264898036627138740254) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035209) (lf 9298167937122211463254) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 127554355527716) (lf 1892455) (lf 1892455))) (node (node (lf 87421443301523) (lf 3506557) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 95668786282536) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158293) (lf 1044942876092203076) (lf 64327135158293) (lf 64327135158293)) (node (lf 1067481769849749676) (lf 8560181053094384680996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 105014031999119) (lf 12215148598) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548459) (lf 819750794927980590) (lf 1548459) (lf 1548459)) (node (lf 53332287234073) (lf 1044949471886901256) (lf 53332287234073) (lf 53332287234073)) (node (lf 135805189939383) (lf 8707836089169320017990) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 7084333434206809341976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 12885540928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305049) (lf 1044949472692207636) (lf 15101305049) (lf 15101305049))) (node (node (lf 95668115988614) (lf 3440987) (lf 95668115988614) (lf 95668115988614)) (node (lf 3691421747) (lf 8264925058224903012382) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 1044920334828765192) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 127555697705016) (lf 16040911015) (lf 16040911015))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 954855485617061928) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 8707529810309797806088) (lf 134704738771141) (lf 134704738771141)) (node (lf 202317723713640) (lf 972891879862108198) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 88255274414894044227608610) (lf 13422362691) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 95665028448302) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905638600) (lf 101164465455116) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1958111) (lf 9003074085033454960744) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1597518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 7896107282434980642868) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 107761669537806) (lf 1728715) (lf 1728715))) (node (node (lf 756688309476966532) (lf 3506491) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11611234469) (lf 105563317338136) (lf 11611234469) (lf 11611234469)) (node (lf 40136939708425) (lf 13690847308) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 6789149499130388987926) (lf 1925315) (lf 1925315))) (node (node (lf 5704458261) (lf 3309929) (lf 5704458261) (lf 5704458261)) (node (lf 93091568025198314593337380) (lf 7822338308443889827870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 12349300792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 14497218648) (lf 1925227) (lf 1925227))) (node (node (lf 84122774184073) (lf 11275624488) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 100067101294636) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215151126) (lf 135249057988616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 1098992670636671032) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 138546787516451) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581245) (lf 864791189248278582) (lf 1581245) (lf 1581245)) (node (lf 16980386013) (lf 1071971070053826574) (lf 16980386013) (lf 16980386013))) (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 61026049777679) (lf 116558433779736) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 1135030259721961550) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1062963871335940118) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933395) (lf 891802896575283236) (lf 5704933395) (lf 5704933395)) (node (lf 68726792233005) (lf 135255903092846) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 8265105209906579554348) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076770979996205891734) (lf 7305793433487435923464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 1107999870696734788) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 7379454317788934766616) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 1008906379606097974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 8560027921910960783380) (lf 1826975) (lf 1826975))) (node (node (lf 5301723143) (lf 3424597) (lf 5301723143) (lf 5301723143)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 1135030259722092640) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 108862791794726) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985504407) (lf 810737553325326360) (lf 100615985504407) (lf 100615985504407)) (node (lf 93694038668630720082395158) (lf 7822239234749645635624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 127557308735592) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 9076843009546522525732) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459926) (lf 918841539252813888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438467608) (lf 1107999866670202888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 9076843028238220197958) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3457325) (lf 1122313) (lf 1122313)) (node (lf 7181033515) (lf 783709905562746904) (lf 7181033515) (lf 7181033515)) (node (lf 47834057990151) (lf 8265105220901695832128) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 90170020102166) (lf 843877) (lf 843877))) (node (node (lf 18253725708) (lf 3318163) (lf 18253725708) (lf 18253725708)) (node (lf 12148170899) (lf 7527082316872943042590) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 828747552983023628) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 135252279214136) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900678) (lf 89620801503262) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 116559507521576) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 7231799291609604079624) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 1098992669428711462) (lf 7852679219) (lf 7852679219))) (node (node (lf 99517413531813) (lf 954875284275494988) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559221) (lf 8265096203806836424750) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905540248) (lf 118756651761676) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2072769))))) (node (node (node (node (node (lf 548871) (lf 3195139) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 13691543628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 936849886958518284) (lf 778323) (lf 778323))) (node (node (lf 2751668233) (lf 3522863) (lf 2751668233) (lf 2751668233)) (node (lf 11745452171) (lf 98966247473176) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768159698950) (lf 138551351017536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 13959872534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10109185075051545919507) (lf 3490145) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1482805) (lf 819742001116659742) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 738675560569667598) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 129755526299716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945346069) (lf 10940039198) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 138549740404776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 90169080578056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 9076843010646034153510) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 14227767363) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564831) (lf 1008905279020580916) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 129751902421006) (lf 6510321741) (lf 6510321741))) (node (node (lf 900812294652502148) (lf 3440961) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11611185293) (lf 7896125281440327368728) (lf 11611185293) (lf 11611185293)) (node (lf 48933166948361) (lf 117661435084876) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 7969822184643240591382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 9298077834343338311710) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920480632667160590) (lf 1704059) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726059) (lf 16510484598) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007063) (lf 918841537910636588) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719541) (lf 7896125292435443646508) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 8707601867903835865096) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 936857587298123844) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 6346391613663047041048) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7896125297933001785398) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 107762072190996) (lf 6510338135) (lf 6510338135))) (node (node (lf 5167751181) (lf 3375433) (lf 5167751181) (lf 5167751181)) (node (lf 11745452199) (lf 9298167903037351002136) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035269) (lf 117661971955796) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 9076843001849941131286) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 7379472340983537303592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 891803996086911014) (lf 14295916691) (lf 14295916691)) (node (lf 130307900154029) (lf 8560036937906308562980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 156136825651220) (lf 1008913530995081268) (lf 156136825651220) (lf 156136825651220)) (node (lf 1007677) (lf 9298167914032467279916) (lf 1007677) (lf 1007677)) (node (lf 48934106603545) (lf 9002893888271801679880) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798700558169410289718) (lf 972891882009591878) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 774702704026288152) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907571875973) (lf 900825486107148352) (lf 125907571875973) (lf 125907571875973)) (node (lf 193520556818524) (lf 8560117993903508357140) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 43433863667727) (lf 3178841) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953428137) (lf 774706002561171486) (lf 12953428137) (lf 12953428137)) (node (lf 5302231115) (lf 10402988040) (lf 5302231115) (lf 5302231115)) (node (lf 7986798631) (lf 130853024677926) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488019) (lf 10939990040) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 105564391079976) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 6051171642093026263048) (lf 134704738771155) (lf 134704738771155)) (node (lf 13503521126143666995246) (lf 8707691956389057855526) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 352291) (lf 107215269527616) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 109962840309806) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 9076842994153359736840) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549821) (lf 1108013065641574504) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 116561319460942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 138550143057966) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 8707908114877520871436) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 7822239225953552613400) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 117661166649416) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 130851950936086) (lf 1876163) (lf 1876163))) (node (node (lf 14161207443) (lf 3195235) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 864777995108745246) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323533) (lf 10403086356) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 13960265798) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 31337759285257) (lf 1135014319085289502) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 95669054717996) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 7969885253729721565240) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483101701) (lf 3522827) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 14362001475) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 116560312827956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 6125057700878335901710) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 15906218125) (lf 9298077831044803428376) (lf 15906218125) (lf 15906218125)) (node (lf 12101532535098123517960) (lf 1008922871206674510) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047258181) (lf 936856484699471894) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235077) (lf 3482023) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 1134993975838097438) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027423944) (lf 15973179502) (lf 14027423944) (lf 14027423944)) (node (lf 68727060930667) (lf 134154915053656) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 119309428007049) (lf 11543085091) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107875993) (lf 1008900880974069804) (lf 101717107875993) (lf 101717107875993)) (node (lf 118211661586583) (lf 7969741112153366380552) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 9002902928456405270596) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 7895918115857467949080) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 963870381587415094) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 127553281785876) (lf 6376054815) (lf 6376054815))) (node (node (lf 112159649513604) (lf 3457357) (lf 112159649513604) (lf 112159649513604)) (node (lf 11745419407) (lf 6346436652957855711262) (lf 11745419407) (lf 11745419407)) (node (lf 128106595131529) (lf 138552693194836) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 108862657576996) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 9297933724652820332584) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1044936279022436408) (lf 1744981) (lf 1744981)) (node (lf 139104127393965) (lf 8560118002699601379364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1288081172555022350) (lf 954870335600754742) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11585104751533025017898) (lf 8264952088618760306734) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 53332287332425) (lf 8560181037701221892104) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 1098992671576195142) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 13355786375) (lf 13355786375)) (node (lf 15637881001) (lf 774702706307989528) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 112163071557696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321433) (lf 8707754996888236507156) (lf 15101321433) (lf 15101321433))) (node (node (lf 86871016292486) (lf 3342681) (lf 86871016292486) (lf 86871016292486)) (node (lf 12886327464) (lf 9297933719155262193694) (lf 12886327464) (lf 12886327464)) (node (lf 13758980235) (lf 882790748243132424) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 108863999754296) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532423) (lf 774708756708950046) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 7896125290236420390952) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 7305577260705321746440) (lf 121510599237829) (lf 121510599237829)) (node (lf 131407344877742) (lf 7969885243834116915238) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 9298077843139431333934) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493337) (lf 82472767504396) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023663) (lf 8707908156658962727000) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 639011) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 7896071253637961613364) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 90169483231246) (lf 1827027) (lf 1827027))) (node (node (lf 110511187370117) (lf 3277113) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 864774696573861912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646665) (lf 954875276826361932) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 6789140491931134230550) (lf 1892547) (lf 1892547))) (node (node (lf 5704425491) (lf 3178857) (lf 5704425491) (lf 5704425491)) (node (lf 64325255864341) (lf 9298023791147809767454) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 10403102742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 130855172161606) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573011789929414664) (lf 954870334661230632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 7084369473998944649260) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426780905495) (lf 129751499767816) (lf 65426780905495) (lf 65426780905495)) (node (lf 64329148440629) (lf 1044949475108126776) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630618117) (lf 3490065) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 15033983072) (lf 1384489) (lf 1384489)) (node (lf 12953575609) (lf 12080513076) (lf 12953575609) (lf 12953575609)) (node (lf 1024093) (lf 936856484162600974) (lf 1024093) (lf 1024093))) (node (node (lf 13624500363) (lf 3260741) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 1134990677303214104) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 117655261069390) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 7969885235038023893014) (lf 7315693605) (lf 7315693605))) (node (node (lf 954846693886673028) (lf 3277173) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025301) (lf 963857189192777758) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 747687708499165220) (lf 1728595) (lf 1728595)) (node (lf 68727060930605) (lf 135255500439656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7969822186296669536392) (lf 1135014320024813612) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7084382990303170461848) (lf 7896161321232462676012) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9076798002144061571270) (lf 936849886690082824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 1062963874422947908) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 9297870665461944008728) (lf 11342766217) (lf 11342766217)) (node (lf 97926681115943860034904130) (lf 116560447045686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321375) (lf 7231862348601457147924) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3490127) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 756691606333358110) (lf 16040452239) (lf 16040452239)) (node (lf 128107668906121) (lf 14362214486) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 135250937036836) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615582834835) (lf 3539325) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 98967321215016) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 114362497851462) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135037413930401964) (lf 8560262117887677497380) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122606218043535) (lf 12214362166) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548443) (lf 7822239238048180518958) (lf 1548443) (lf 1548443)) (node (lf 103971162662587912732344344) (lf 1062963870396416008) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1112522164304265398) (lf 8781623065464292442182) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 783709903281045528) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1135012667535769664) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 1062963871201722388) (lf 15101305041) (lf 15101305041))) (node (node (lf 783713206178758790) (lf 3473755) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717953587) (lf 783713204097630238) (lf 7717953587) (lf 7717953587)) (node (lf 59928551661581) (lf 1098963530357309448) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 129754720993336) (lf 16577781959) (lf 16577781959))) (node (node (lf 7895918115861830975622) (lf 864780749256523806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 11274928168) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 82472499068936) (lf 119311307415701) (lf 119311307415701)) (node (lf 202317723697256) (lf 1044949473900167206) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499757) (lf 11677581358) (lf 499757) (lf 499757)) (node (lf 8265118743802991411352) (lf 107761535320076) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 16577847519)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 138551552344142) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 109963242962996) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 108861181181966) (lf 1728667) (lf 1728667))) (node (node (lf 900803497552822404) (lf 3522875) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234445) (lf 9298023787849274884120) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745223) (lf 1135019264605536332) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 936839992024809494) (lf 1925283) (lf 1925283))) (node (node (lf 46732801155093) (lf 3342697) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 12349038648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 15570960488) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462613) (lf 783720904101576748) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 7896071249239915102252) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441748167) (lf 6125057697579801018376) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 1107999869891428408) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 138551552344176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581241) (lf 8265006136212335362102) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 8707836058382994440206) (lf 14832804045) (lf 14832804045))) (node (node (lf 106501) (lf 3211591) (lf 106501) (lf 106501)) (node (lf 11142112669538808283150) (lf 963853890657894424) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906183) (lf 917582) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1107999867609726998) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087250813060) (lf 3277175) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 9298167906335885885470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 972867689868099620) (lf 7718232147) (lf 7718232147)) (node (lf 110016382146554406048989228) (lf 135256305746036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1269907) (lf 13087653934) (lf 1269907) (lf 1269907)) (node (lf 864792845361676440) (lf 963864885774172204) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076798002144061472918) (lf 936856483759947784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65428660084791) (lf 8560262135479863541828) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 92369177608216) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 7305658332095684329492) (lf 1843297) (lf 1843297))) (node (node (lf 3154370575) (lf 3539285) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 6715389548831227346974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262138234951729288) (lf 138553498501216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 13960003622) (lf 7986864231) (lf 7986864231))) (node (node (lf 118208171548823) (lf 878307490654584856) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 8264961092519480180776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1044953871208480856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856897103) (lf 7305739406784581795878) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 999903581552459918) (lf 105564055650368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 7527136368864564609070) (lf 1466539) (lf 1466539)) (node (lf 12691792317210304249880) (lf 8560262102494514708488) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14020088513050675216444) (lf 1044953874765250648) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1677795335) (lf 3359023) (lf 1677795335) (lf 1677795335)) (node (lf 90068884478223274941366282) (lf 95667712540696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630151012359) (lf 963875880890449984) (lf 56630151012359) (lf 56630151012359)) (node (lf 942181) (lf 91269531746326) (lf 942181) (lf 942181))) (node (node (lf 18253725704) (lf 3375457) (lf 18253725704) (lf 18253725704)) (node (lf 16308936883) (lf 8264952079822667284510) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 114359612309516) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129453998121) (lf 108864805060676) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7896026205551422750854) (lf 1008895937332641822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 9298113868637915480104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 936831194992132104) (lf 134705007206549) (lf 134705007206549)) (node (lf 7718199347) (lf 1107999868683468838) (lf 7718199347) (lf 7718199347))) (node (node (lf 99517145063557) (lf 1008918477656555596) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559213) (lf 116559910174766) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627771322520) (lf 127552744914956) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1843393))))))
set_option maxRecDepth 524288 in
private def p32188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426c258908b217e1bdc77289231dd542c622690b0a13b01548578ee30dae113447584950d121a4c37b8eeb213a13d427b88691dca3b24154875491d701548578ee30d5e163c2da8eeb213a13d44758706a1970d2c02b805520fa432c1678e20a19701541a5907d0df6016c02b90cb21364336258908aa1970d2c02a81ed0df608cc83e80810106015c16882cf04b209347148e2510d2385a864c44b03d6014401350c78a86188a862c50b0ea9430e25a90aca1831b242888474a17f142c2974939a17a1c1a409c813127142f685a8918a1771b44028847092471b7c402c6ab0ee21c7c3838917100a248c3b350b991fa22e285bc8e9216b252443050b38b1e176a858c5a90972123a475c91b101e14c4475865f0bb942be25d90ad8dde422a855c04d067a04ea434c6d70d5e001400090790e0e031448f81f7102f205c43440b9838202e2003c559000d42a616682c707c9001e00380010d5e1b5c383905f08b5418e27b9062a14f246c852c92711d5428e05a80eea12f1134247508b889a124242ec44d212d1ee619486cf0f0e1ee2410c85d0cce20844854855a1162152850c525103a216284fc6cb0ea9427636c9062a13738741678edaa13308d437a86f90ff1425e37d8490a12b1be411950939dfe41f476d5091821205d2847c52d0cf54236324862b0a4a199c469c8d32117256447f5089825204bc01350878d361eca842c63f0b09420e2268494a10341ac333507f889a1bec24a507d83da1bec11a507b8c7614b428c50798dae418a83bc95911a541d609288b7107b249c41e4921927a2482839c7830f6141c631d8518a0df2524459506d8df608ca470c95911c123564258900903b207446a487b929e21ea835c4e91201206e40d88e4a0d322e447e8866a0cf176c459894911d141960af81b8a0c7001c00086af08b24186383905f9166252448c505d837a0704077505b8e461d4a82cc6ed0e211c6e36087b30d2a1c4238cc7190d121c6a82bc85112a924b640e892ca06f0fdc81b50558712414e1ef82dea0a307bc0f883e4a09f13bc311504d880a1d3c3f6502b8fb240aa825c23d1dad412603880eea05f10248175047914a212e4a7884aa08b208c2164837915603f440fc81f106d21de402887704fd077e07581dea087043c0ee488b929e222a820c44f08a2188a81fc5390b3940f60658203056940ee08987910b0d40e639b8298a06f18dc39b87e0a06b0bec4a6c28108020f92495c637038d208e27488a490331f641fc87370ee624a449588231032234c4a687e12067180480b503188020ad40fe82eea05f0bd41af502d875e06e2815c6370fbd40a609881baa04f06f40ae81dca04b09bc17750218d821c4280ac6cd08e5404e42f8c8f928e21aa646c0bb01f903ce079801501e922b641088ac910f2084443490d900a24343434883925e220a4f8cc43071a307a43fc95910fd200608480268eef06f40ef427d8a5a322c338827d01ae038458d81bd204109f62968801191619e4338863b20262c6c0de842703ba09f4300860b0c9a323c0af81710ff61ffc5508c43192a31a41ca8433114a2064425894d0fbe1e440e38113023a323427fc5430b0d09f629687fb192a1f642968c8b100219c4649901520262c6c21387ff0ff6325463481bd03be077403886790c7609f43ae87610ff22f9c3de80e909fe1cdc5d282810eee0b845b54777828206f40438aa102ba310c20483930862228c411888d06be0bcc17a83e50802307a27fc1bd00fa27dc4f984ff004e18dc4f887e116d6253440c88a5125610cc125877689ff043c084862309fa13fc2c28f071e5639442ac8c8c93e318dc3f0894d10322294219843107161024621815d06fa2a84452892b08661ddc1cd86fd183e0d860ff827484fb20043fd8c95192631a48098b1b037a109c0ee865f0c7618dc13e8be706c21024621815d1542021c5b589f120471dcc3f0892b09d3253c4a64361992631a421888a3114a22a44118819103a234c425894d106a24b429487df0fc203f43ba84e906c109f66498c69081610c445188a51152208c40c881d10fe212c4a68835125a0b0c3ef87e101fa3fec13e83618d661cb40158361038d40566459015037a07046738b1b01c2341403480eea02b405406b80e11636408621381dea02b405458d90138ca2404c80fc40d086240760e9901b914640664ac885490b7242442d50159926109c0ee90152025405e3018528a02b03fc4198835103220744a688a9086610c41e5840b08122f9c62187fb02ba3254550839f16d627c431b87e093e31cdc1708ba486c302ec469888d10aa27d44f880f90a52074c29584e516361b6c28f81bd084e077431181df06c23cb43f782d705de3cc411b877b0e0e20a63438917128e24321b0c10f00e2050402e807d022627dc4f9855b032232342ef8aa108d6150c47581bb02ba009c647880f0716310c074859110520d845f38213011d20061fd83ed192a200463450138ffe31a2808c6490c962cb2807c3ed0862030445581c910a3207c428500d81820724805c0fd2013212c4a78832a00f03040618baaa00b192433344358d361a4c0de81dd02be05743eb4433886a0f0421950038c560fb40e350018c963ffe20681d09ffb026c0dd4ffb8ec21dd2335c4ed0a2d19a633586010cd13fe61ca840908653fde39583e30c45) (ReplayFast.packedGroup 6 0x41bc45f5181866e04ea8bfc8fd10e545f630c8516a2f71aac38345a58b4a168431151798e0e439c48b51778d361ec28bac4430d72155c22d45bf8fd60f922dec5bd0c2e16fa8b9c04f0361217603d885ca2e317948b7c5430b7545b63c186cd0d4d45ae2ac845aa2d31b342ba90f2a02b112c80a5167a26e01748b2c91d22c7023c415c8fd105545860d2806b01450e1e37b806f09250e161c283d9070d42760f1909ca2bf1ec417f875aa2bb07948a9515b8b52124a8acc00f001605d28abc00b02ed45560f2823f043243f404751538dba018c10d448d889a12328a8c8711087249c421434980ea12421a2c34907a60d128a7c639229b194c33d506d80f641b28a5c15f0cb616ea8a4c5a709191ed629687b4a28f131c361871082fb05f472281911de505f60c781951c9905e60be801702f145161cc913ea287450c8a28ed5048a3bd28a2c24904963b2a8a1cd951b16091c6c35141881a192c407513f950e0e7c60d4e439c86393477981851d11390e89f8e45031a390a89fc193030e3a023ddc10902691ed631c85ed0cf51d6e3dd868d0f691d5e3ad868b0ead44f6296863b0a4144ee4a9887d925e21f289cc6550cf544de36d8706a26b09e4161420f8da2083a2b6c56d0c4544ce05780cca2631e0c3d9512f8f061b343d9512d82ce04341a383ba846b107c2118234a25710741bf51298d46009a893c0e30ec238f2892c8a1123d448e364905a83ef078c01a829303ed448605780f0a23f02bc0685043837a410c311511d8cb605ea88dc6f9046944660788283015e0ad288bc44b0c7218ec23a489f879e22bc44f4891928a224288ac6570cf5444e05780cea2230704067510f8a8a1e3a49ac9491269443605780eea21707bc1418026a2130d4c10d510780321a9a882c6e9090711142415103888a019c24247a18d7607ec3d0910190ca24de4938936a1ff0bec1f250fd991e2092430c86121f7252441350f9991e245a87bc8bd128e209287ac017003a03ba46ec94511b9408e3ec9022a1e7112c266804508e543c63758712a1df17b440150ed881610b2875c9010cc943a622184589bdb00d401e8deca1cf251c45e50e58c2a188428c50e383c607da86ac06b013d1e163c28622a13b0c4c358803903f1426e35784a50e0d41e60f2806306a20864831c3a110d6251c4495027850202cc0764e27821204da70bc4e70c4e13e206ac15f0cb60782069c0d3001a0352708c41f204d203e4078664951718fc22f8518924710440a181d09237104c07381d291d7102c86748978f521e8c353486987f21cf43f048478cce203e21881dd920e2424455413f837a077209cc139001e04fa053c1eb00861b3c19a826704190296053800b0149202603580a4900f013c2374729904e14060048809100d125639484f2891f02c428080d0810701e404143a3928a211a041c44d0b6a1bdc24a4081884a1fe2003c6c308d900160f6836d04ba08ca000c05900b6017402b808300fe020449180071c3e3a1476e8055059e07b424786d50df21bd4000822d06f2001207ac6b103ed001607a81d70ff1000602a90dd1e260014000824d04aa3b3c77786b10745123e02a90dd1e2607b40028001091e08c411a8eef049a0df47678f1b0d621b641d1c7071232246c404880f10c2225c0fb83a3051e201621482ec800f016402d805700aa11340038d171c2639fc16786fb01ea125483e865b083e0772247c1ed20f1001e226805b00ae015400388051c423b7c24786fb1c2e41f2402c007010201fc041805b00ae015424788051dce1bcc475908b09623b6a402c0550df6437483e909b06fa38947148e2d0db2422c3b784b10e4638748318e26891f123c70c82d71dcd123e16882cf1c51001e040808300b6015c02a80050002001c7108edf059e07b437d90dd20fa08c478f836d049a1b5c7788ed10d6221a43838f011232202443081f9060e0c4c18a8e4b1e4a042402785810279001e040807f0106016c02b8055000e201424790dd21363892402d0af1dc5123e0f686fb059e389425d82591c224352003c44d1246020403f808300b6015c02a8805000e386447580f51db612c4247817102be2a2a003c0550df6001c84dd07d0df6113470bc0f502e21252402c6d7010201fc041805b00ae0adc70b88eb213612c485f88051dc941e612a836d0465385e16786fb00aa001e003908a9c234274119400783da12e42588e231c3a21a483c80071c2e13dc708824d1c4e013415486cb0415438625d8718a1bf169c249457b8ad615ec31150dd83da1bc412c8230a1b71b0438950d986060f9286bc63f0a39435622684bb0dde124a869c2fb07014346027813aa19f0fbc21850cba16a2252862c947122d42c6084817aa13b059452e5093924e225a491c05900b6015c02a834b2126248c7098e7f059e41f2849c34b0102020c02d805d00ae015400280011e1e387c76e82cf03da08d411686890d261b5437a86f1049a3c5c7898ecf0d6221a438390931232202443081f7051e0a4c8628f149247020403f808300b6015c02a844d21963b7c68d8e19124603d407881d7001a02d44758edb0962422c24786890b5e11c4284862291d701548588ee1215e3b8c226909d1dce1bcc24a85b511d61b647754923a196016c02a8edf00ae38648588ee1215e3b8c040807f01060adc16b8ee7213a)) (q (ReplayFast.packedGroup 6 0x477247ac429228903d60f180f490d31f6443441f583c607d20fdc1e303f507e60f181f888af110c22b445d88861172479c38d205d08760f2821c842b079410a4485888a121210cc1e50431085e0f2821683bf108c0ef48f18fb240da3efc7d90fbd12062228480890f111424347e18fb21f82457c4a52475041e4578106815b22bc0564853915e214a41cc8af1071235e484890691a3242446b48a19212234240ac8a1102920b6450882c902323f440848ed91fa23b2461c8fd1185233e49788ce919324bc4644835925e20d2406c94f10190f3e4a783ce919b253c466482f92b220ba446c95911190be649382f89197249c49f44eb927a13aa3c0c9330f011a1e48a86869137244c343488992221a1a306c8fb0c1921e647a860c907723dc306482f91e21832406c8f30c1913ae46584ea879f226c1e742f991120be213fc87904fd041e41d8106815b20bc0564009901a0022405c80b001120464088008902b205400452478de612328f0c06123c1453e2f0914ea33b019c8ce4387889a0e1a4a4c4a112910d262268348846b07b411a420f83d6083a0fbc6b703ed441603391049bdb00e46f640d5837a035224ac44f0929246e328891aa13b091c84e48078896201a860c44b2181001e2258006822306fc088428d83de0a32118c1ed046108be0f6822e89e7113c279420d83d60832104c1eb0411082e0f5820a845b07b4116446f889611ba23ac44b08e9124e2268492860b07c4182454d88a21532103c1eb040d076e0de81da83c306f40f041d9837a0762815c3fb205511c6225847088db112c236509580ee42528fec6f723f9001603b8004854307bc15051c380e6470a83ec07b20f942ee22590baa09b190c82652458a1a11c2921c3df07b60e02920c5430b6d202612b8808a47f0554013523d84ae0282911c4a5244547fe0d1826d1011086e36e81e5243e086a8c0c1092301454e037908291f31dc4380489d8c1a0f3c44e88f8a2a3018c0f291ff22a2454a8b5c4a522d548ee01d916aa47301bc862c6f3211521ae36d886b218a44da8dec6c9237948de177894d05e148d6035809ca4670bbc918c2f1206b107481a489d92122272917c30702754726036825b235d21d64508874917b09048e4486b83ca111443588bd043612141a5858f02f548b6277851ca4570d8c1f2522984ae027222cc037018a1162913c26d0139458602284cd22c148960bd801d01e1488e01d909b20be45aa8aec24122b9239630688e50b3948861209109243f43e4383521d813a0034078509583da0df484a521b8a0222fa422c84502a50dbe0f6836f0df208ba119c1ed046608c41b190a8a35f07b48d751498dee452246dc94f11b545ae22186af22d541b612a906ca433016c383912524154826823842a8f0b1114904410f8f0a188c087854ca42f0abc1785215859e448283fc07b20fd15f608586228adb15f42b6521383ca0af410c445b8886116a908c6ad0e0d483e0f2821aa393079436e91c885431c9c150520d88060f928cbc1e523c20af48cb511b80ee07b41be911aa34f1b1c8d3506d83da41b2905c02d0322023a904c5930909251630688e591ca251447a506d86da41b2903c6ad226d4816038817aa35f1be48d752038e4a188a892d12510594806459808ea3ff04140c38152a3d706a48f545ad8b6616b28adc07922b515a62b48622a3fb113403c85b5092547ee31f8586a3f309c438a51f78dde1246226806f092147d635c855d0f3d47ce11f91f186a6418c8844925927a24928f7c01d01ed47b60d591eb8082028a8f4c5750bf5466e3618577233522664ac8899079d46c637791b0a3cf04140c38559007604928f2c6930e25478e2008346a3a3164c8e851e18dc2148c24151df8d361dba8e8c445047e1ba48e891dd86a246728edc1ab0082027a4a3c8bd128e239c2ed51d9889a1bbc2618490a3af07b483649438f8e250c43a458d833a028a2c4c5890c2216328eac1050ab2054c2ed8845908a228447751d38d8243c2239c44b08e547468bf8484a39f1a2c3b751cd8d82472e3768712a3731bc412f84cf237120fe4a3883e8d031a0433e91c986a2086a8dec44b009646f28e3c32f06460f92884c1e5221147160828152a2b71bbc22684bf22b5470e16790dca3831a5c34c8026a37f0adc078517fa2fe230a8dec51508e1144e28985050c4546c636191b08b5b16b431150df889a1bb425f90de85430b2415080b30519252602e919286eb0dd41bd83e4928722844a1490f9292243c34350ef8fc643bc3d848b983da08ca409c813117124ee4a3893aa3771bbc25a91b98d861c5a8dbc1e500b644263739108a36b1c8c3aa51b3884a0f928d8c4b50e2146be1b78232a35b110c018845aa3571c8c3b750b1833e42c28d4c6eb0edd467e37886bf233d466e225919aa34f1e0c3f187b0a1f7212c42b48b3a1f622ca8d2c03122e915fe2bf87e50f61468e0f286e706b6086a8cdc04f23354686378919f84b21c4a8cec1e50dd2086a002c6f1000946560f69194a337132c2395199888a0794374821b090a0d2c2c787d6a32f230c8bf8218a32b09641195193888a1b942c88484a32306bc8c7c26d01494636213865d027d462e48e8706a2bb0d4418b906322b94626005801b0d9a15d423951878dba0d448ae90f922f546162bb8136853f0aac14f83e4a307) (ReplayFast.packedGroup 6 0x4efe225844f0a2d4ef6313937290531e943d586a68e771cec3988828a777107c32d8171027d4ee634a86890f6d4ede3159396a76b107c0ae81d8a767196c0af81daa763196c0af813ea75f107c0b681d8a75b18ac9cb93ab91aa19929d4c649274f18ac9cb93a591aa199a9d1c0e103a64e8642a8668a73f19a407e939d9072242a9cdc61d0c3216ea9ccc1d305372154332429785360f1414b539787ee03040e453958a66146a414c8290e094e4e29c85c70ac53d6e8af833e9e93369c7ad82431e914e4629c882ea71f087c1c253838fa64e0a9c6c6530bd219ea9c5c6f9045d4e2602080a0a70f01cc11653858e72031c14c536fa3fa44b41c04951a6de25429c1c16507054e06365820a910f0b0c4438528a6ab044c9aa537f8c661f829bec10b26f71e242a6509186da01dc848485b90b60b0a9bcc07704594dde3b082c290b7216c442537590fe0b0a434c63310d14dce27384faa6e319543fc536f91ba158a9b6c22722554dae1fa879d0fbd4da60fe833ea6cf0bec1a153658d9211ca9b1c8230fc14d863668470a6bf1bd4117535d8a8e044246fc85311bd4d6e365820ca6b307f41a053578a8616e29aac79106854d4e2738528a6a31c2c28e534f82620d0a9a6c6571c214d2e37b848ca693046c0e35347a1f6071a2b3c5670c454d1617a889889f34d0c27c4887910e23629a1c8cf109d4d0637b8490914322844aa5187809e461a99fc04d040d4cf603c9096a67703f442cc83510b14ce602d84a10dd2023c87b8484a66f1b1499ac043041543be26190eea6674ba418a90ca900301c440053318dd20862906c7b70f620bec90650ab8af242aa8f7c07123de05fa997c001011d4cb603a90c4a65700c40ca9329a40245d2993c6c50e2545ae016920b116645aa928c55d24a145160399144a64b1b1487853238dba1c1a990c30703f14c7e36e909aa63b09bc96c51df8d2a477a98dc02d094e4aca98cc04904154c5e21c83e4a5fb1b4497e42698d8a09a487852f3809a4bca917c6bd245d4c5632d8776a6271e1c18252ad8da201449565311809a1b3c19e820ca61f012c237530d805a063c4ac530b8da2014423a53098062023a983c69b0d161eda982c2cf05d54c0e084833302754c062d484b322594bfe130833504194bf60288472a5f713f428492f98b46167c3115291a52207e28c5c82b23154bde2bb8806a5eb1b0c2638910a3ab013c8ea491180962442957c253255d4bce13486c525e30ccc10652ef80f6430a974c31525d14bb603c90aca5d71af487452d78dde4b5a974c6bb03f14b9e2638714a5cb13b439552e385f60e0a970c07122314b7e24b8718a197432c1d05291a522049296ec6e304314b6e11b8718a5b3134438c52d789760d2296ac077255d4b4e96882330d1208341058321053a42a41f2836904594b46152832d040d4b3e37d8230a04b0a741f2443785a610dc81252cd80da028a86ac1a521a94b2e1a88b62a59300ec18981f8a58f018c1a8920ea58b1b3c1065295a52a2462961c60f0b754b06344908aa57f1a2410552bd826213fa95dc15902214ae6362820a8c2f185c33d52b7807a1af49598313256b22ec40b81f8a567156422d43a58626427486583a4a2cf459c24252b18d7a438c834845aa55f1bc436292ad917208c4106903504154aae368820ca553011426480a0a54f1b4410552a5854e082a951c18725431e142c98946a4370414055803324354a7e03581a30139486e222921b0f094a760218206a5371b7494cd09d0d6224e294bc815118a121a914c06d24514a5685a81f8a3b301bc8ec529389ea14ba948c83d10c94a3e02284cf01414a363588706a45f00f422d81f90a9e48ba945c6dd04860862944c3cf111e0d7a290c05b0486482a28dc51b0c26148292acc8f237e467400e9254a37f1ba40338c8f237e08628a2c2dd228915a62b985688f0b01943c24e978b263a5a943c665101a2402942c2fb067d4a0e37c8230a5030c0c887527f85121a9a93ec5950f8d468636091a0a307460c8f0527b8fce1d6a93cc58108e949de3498750a4eb417c38052738a9e17e2938c6eb24d949be2c98e94a4db1afc389526b88420f92934c2b705d5499e21f82f086cb0d940bd48bd80c622f2932c3370b05498e01f809ca4c31bcc841525f8c7216128bcc6db09061abc8bc525d884e496e32e8776a4b31abc38352578c76145a92ac34b02f5494e0958110a4a31ae422d524f828e1212926c3d107111c5e3768716a49709c438c523d80da48f28eed1dd1d9d492636188fca48b097c03680a0a4770c040885227a3061212910c585240f187428c470b8c3219ea384c25700da455233ec70b0cfa1c228f9c65703b5477676985931cf947562c09014a3a301bc84b50ef80de43ba8ccc4ef0171415620e9054892b02c42828494a32f1b6c241517fa2fe46728c3c6c908e145b632b8776a2cf231443a8218a2ab0b448a2c6f5046144b637d8492a1df1bbc249509980ce466281cc1092259043e820810ea06f061c8ea502f8d8e43ba119c2550465403602d915492b3128c8b347a183c61e824a7c3f7201911662218458927f1b74910493d8dc2465a499c05b23e524be03391d0924f09048c3491583da4262489c3f9207124462259244921301a49134907893e481a47ec6eb23f11a06031868091f7112c8b648f780ce))) (q (q (ReplayFast.packedGroup 6 0x18dc0e4510781860722859c42703b1420602182631a89144628185110c4540de01886af12b21b6c35791370062246448b906f21ce116c2e393e88ecf1c7c3b342358df6420c32d8235027d357e01786b112b135762ad831b0249356e02d928a9aab41bc85a922e9aa3013c93c48f98d5623e26a7c4cf23ed353601e86bd08b535260a281471611351e67d80f91a0934f618d81f89a771b249f74d378016422a68bc28f01e934461a8821a9a1b348469484991a4524f6033893c9a1300f435e90e29a0f006c8834d03898e4f9267eccf9031e458c4334cf98d7a4b2267bc85f107e054a679c6af21d133be25893e487bb12c41ee4ce5a1021f821eec50b21750ace02482b286e334b41ee837099c7346411d8d1a928f01346a2471780a235121eec6bf046e186c1ee91cb24e21fe21b8cd2d19e21c5c11b81bf037a33f44a381f30d963514154804d279a002c0148209060e340c6838cef19ea33cc6718cf70d5e12949598559116e20f4852893723ce47d4672877b19f20dc40ba817f030242ca683cd2b0486346a681cd2d128e08dc67e8d450016186c1ee91af22aa1fe24a3c9470e2e339a4a3c7171a823424686800b00e6341c07c89471a05343638b8d411a1234ec68380f91a063574157850f01a534261248d1899fb1c5c67e8ced99da351c6a64ced99da352c67a4cfd8e2e33ac11b8d45055201249828ce71a1233f407c8d0299fb092c07c8cfc99e31c5c11b86210c2a345c6a48d370d963514154804900a214646888ceb01ee33c2675cd3d19ea33ac1208cec99e3345c69b82371a8a012438b8cf09a1334341258d089a6f352438b823719d2353c6768d4b1a6e33d26a7c2370e2e35246748d4f1a6e35326a7c2370e2e35246748d471a6f1afc9f94ce99a6e33a4675823919d9352668b8717046e35446a786bf0e261bc46a48ce69aa308dc15492669a9f353c67349478382251a6a4ced104763522688d1e51a2135066a08d5519e934e63e983889027204c8fa4d079a1a09246834d318dea0b448d54d178e2e339c11b81bf0c2a187c0de8d390d963514154804d0016014410482f11aa24f341d383b30b1634846988d0f02ea157468b81831579354611b92d91a8734741258d2a9a7b35446ad4d39846e353c98e84d11a7a34de69c8245047e34da69ccd43047634e26a7cd19049234aa6a6cd4f049234e26a3c24b1a8d35066af8d4d047635026afc243049234da6adcd4f0486350a6aacceb047a33a26a8c24b047e35326a5c247049633a26a3ccf5048a350269fc165036934f63788d589a7707040de82cf01d92ae60ce809c928f0abc06642b38d960acc1054717928e1c5c8cf8d1a8e2f1c5c68e8237047234ea4a3c717046e347469582471a751c5e11b861b0c3e2ae40c081a9035e068c38b8d3d03da46bc9fb85bb233e34fc8968d511a2e348c6948d0f1a4234cc03289469a7f07b49fb81a3035e06a40df81c1092e025c8e08027117211341a58d171a46343c0328d211a52164c81b4d3d8e2e2ae411b8d3d0d7e1c6404b91c10e251c5e55c8237012601b438b8d3d846e344c69dcd3d1a311c5e35f92710e2e0f7430d87f8957308dc69e8ab9037e06f468b806b02ee05d41b8836d1a3234ec6894d3d8086351269dc7190c36187c26184d70b6d344635f87549573344411b80a50082011469d8ab9097a349269dc4d31a492ae630d861f028216e430a85851a4634a46908ab91a1d34560df81c10d3a1a7c0134d119a223492689cd1b047a34aa688d3e1046e029404e84d309aa12f403692651a26351430f86150b0a186c0a085b91a22345469d8ab91a7e08f46af4d3b9ab608f469e4d159a7608f46aa4d119a2a08f46884d4585524e02689c61f0c2a161430d81410b72352c6a38d451a262ae62c98559030e2ae2905c8b324154bfe36792fea7cf16049f352918d760c6c948540d8d8a099438a486190c242729f6c6cd27d9502e80990e2890712742415409808e0332a03c5750f6d501601f80cea8070b5c07954018c4218540e080d3019a012c28b40f7859e03da9fac1bf03824fd29ffc36d04594ff62f985e9091903de0e081bd00e603da967c63707f61f82685d01b085d33fe03d92ce99e3342c67f80f919e14fee37991aaa7f3417c9084d598d7e1c52497c4a1125d354e0c58593267135466a893f9093612946ac4d519aa2355424f8d52a7f34fe46ad53e18d92011426493e0a7b34f6469053f98932357a8d4c72323514fde0df81c10896011401353f583d6010c01353f38de21c4a9f6c4c527d90976378825c928f15644a35087a10e1d4a12ec25d0e254fc62c793e8a4b320ac48e9258a7df131428593ed8aea11b29f5c04f0f754fa602e8484a7cf0cf409e5265837e185430f813724ca04d29f2c6c927c14f8e36c8706a25306fc0e086a122514f862858470a7bb017412293dca7bf08fc9eec195011d47060df81c123811c0e3b88702a7af4f5c0fb53db897243129eccd23093634aa9ebc86710564cba8a3c6eb228d33be6778051008a33a2677ccef008634ea9ccc64b27314f562c7834b238b01640c191c4a7a71bc411853d1881a10ba9e7c145039d251e2c8894723254ab637d807b25594f3619a8208a797031c0e453c982620ed40db53c78d921b1c2c148919122229a9e2c62b26914f0e0b4816f004d4f062a185e30b09) (ReplayFast.packedGroup 6 0x3045dc53dd84ca3bdc77c87711de91c8620187ed046e0c1c17983291a3e3bdc76588990e421adc148944c9993100c21290510cba4104414876d044250cc16f86ed28de025413a4bc390f6212c2018bc3199203045d487ad02624f72a53d4a726ed53ee2988ef0a94f1094401840105c2526c68e894d29f61eb40988641294e0d146a287eca9f710cc452884b07da0a0420094e5199641343a786310652072405d82b4a6ef4ddc17654f997364a2c62a4cc997864a2c6644ba98c8619045d453dd8fda0d1439693dc922b19749af891528654dde9bb83b505dd53de061900aa9eb0fb45ed842b114a212ca72544d83ea51343a0537790062f6c1f68431114a212c9bb82ef03fa53a4a7254f3856a1f8c1a254e997b60fb421888a51096228c200904d0e9e1eb4a7482b501760724300863117fa2cc4a78c0df203d53a613b83df067e044c0e386050c622ff462a94e916614dde5ed83ed086222a441a88a51096228c43f880305de07f4a728401084e41343a787ad26ee0ad405d925b01ae03f29bbc42704ee0f7c19f811324b6071c06b8631195e2ff49bb8cc8a9df0f6c15a54eda98e337aa75c12d067d53a606f835697530fb4650910725162ea2a73c3ed220d53968838ca8a9c72d4c06f8ad4a9c301a403881b2a9bf069c09f54dda032536e206943a96772ba4a088b3aa9b30a1c1f254d78c22187428f54d5881a521aa69c1f11331534682b9162a99f0a141f24357a03221fc1ab8898a8cb519407f523f82b648faa66c0690141532e59d891315d15326a43892aa98f1f7440154c5884e530e06b925aa98310041f2833f0406442aa5fd4a5123632d25ded4bd294a504c5de54bda8262ba2a5dd413171952e60aa935ca96f11e429254b5a0360742a59c1bb036a01ac05054b185e62262a57c41303a552b60708d04a95706fc17e894ca95318dc1fd94a1038d51be075946ea94f080c0968344a94b037c2099426a8f7467c0ae947b0461528e70d93871db1528682b902aa93f21f4427549d81e6512c70d549b97060e4c62f5499a20e31225f5d10717d5525e3bb80af2891525603b8230a9271974708549199a6171c665548f8eee02cca24548d8f620d0aa0ecb2119361944a0e548b8f620d12a44cc5f072a2b12467c0c3119e4dcaa43d0470861521680d8430a9072cf4a118cbaa9030d149538588a83b2c84a0e8c9aa8ff102c2068af4a8fb4f0c09f511b89de512248ad11b122a51ee03990b2a8f32454039925aa39f1a248e75477808e04daa3accdb28222f12a39cc8f042d51c61ef83d5068151be0748026a8db04fc821817aa4a30bfc3c7481390264942582c3410686284e026820a93a3147c262851c93330bf40134981884a1dac3b682e105ae0b443bb898107c2347468d8d051a660e041a98b04930340d4a358a1313a226644c0839301c2386aa35c401129a414417f86a6a8d318fc22f94150b05216e48d841310b50d5e15f83570399519e3c88346a85b1f44a165465903e22aaa31c28705bd500630a862128021472a30c4250fa21f34628527f9e3e3b4411e8ede98a3414493f83e4960b31440708b04a8bf10342048b04a8bb012495c4bdb88162f6aa0ec40d2839516e03988b8a8b3504ca2bd04708652f6e2048bdaa8ab341c353802101e1514e17f83e49943441c65054518d1a1a243eb544fa7de0d1aa26c92110c54b8609f92e10eed512ea258bf301c22bd2a25c0df01c62ca2a24c13f0eee01c4078544788020c848125445809611d2a21c01d02f5404e80981f88f131e24353544180d242ca8a9c4e322a61362a1fc06d045950f60a0835ea877038432881d2a8730b841de54378176458aa1ac45f0be21622a19c65d084e1fe2a18c76d0d4d50be19082b4a85b1f34353542b850a4b92a14c1f92026483aa13c64f03a5509620681d2a8471944070901ea843037c0a181cca83f1dac972541d81c2074aa0dc8ad0861506620f83e4a82f0a1439552a580924a920a7c14f0c9e0742a0ac61d0a2d4dfe39a937ea82718dc9cb541191e218dc82b9396a81f0e7c21953ef87be0ad29f1c32705694f7e15a828105dd4f760f98296a5a7093c9695037893640da6aec0391ab94f5e26a9244a74719249d153cf80b64f7a9e6c4a127b94b5601a93d6a2d712948b5425384a64b528bcc49b22f1479e32391e6846b01ec11a48f98dae23e29c1c6ad27c534f635d8d3c89070174241535988424e0a9a4c64f279d4cbe1f99348a63f00ac99752e784824c7a959c40126b114862558520a5631b0c97347db807a4ac201dc03b25650d9608683648f031f6c3c042f983d20be213fc1e704fd21de0f3887689d7111c275515d830a45729c0c3f72701458e1fd9162a42b01cc90a52eb807a4baa998c06726614dae36793cca66f18bc9b551a5894e4692928c03b24a142460cf9090a5a30984968530180f24c028a4c44d2291077e0de81de9aa31b346a852a780a24a9a135c26b266d44b603d912c841f014410753e588324ec29e5c6270ccd4e0631a93caa6ab0fec31b884b09d2071c9aa902aa60b18bc08e83fb038d4b2620181310f5a0d0a895c21f22551cee39c873aa51718c49cb51078c6a441a93cc64724cb18ac3324d019a02188a42cc1d310b203fa8fbc64f028a07428fac5cb0cd1479e2e2903ea3cb139c316860ca33f057420f837ea2c7)) (q (ReplayFast.packedGroup 6 0xad40df94769a37108417d87ab105250b4a824d0f8442542c687838b075253d2689c4270d05343ea858c7981ee1eb43c89503044207f420083ed1942213c426884b106a2374452898105f60cfc0898ac51952332c31a80c3272603f466993bb28952606a448bdb08551a0e32e92e08443529c07b89810d061cb43a782af05de088481a94ed07792a6e1f681c7220e1804554892316411a0e4c0838b294e03dc3ee8401051e0c1ca8c82b72a060ef41a590350c2a34b43f683370f5a1eac19a8d0f1a321adc01c81fb10be218c6478921153610cc452884b194213d43a086830e3e34bc16890f11a36344c10b4a9b98f22a6aa89cf1d1e4a155c7805009a0120402a3dc6312a2532861f695210c62328263cc11d18f1260607b94a72a32540ca3d8d1d0fba0a3c183950b2a4e13d4826874f0f563bdc212894d06520cac7658e450d6e00e40fd886312421d0438f8ef90fea1fbc4c05527aa06529ca3d94faaa430fb465081c7220e0474554551d88222162a8cd4a705dd545631883ed2a2704740e3550f847a3b62115c22b05bd542ea538c82aa07529ca76c1251905538e0b0936ca8f751ec64154c1823a4e4aa53c7fd01ed528e0098025026d351e6a38ce6a93b084ca5141c581860712a33c3fb220d03dea8180f70836320aa20c3fb12554fd684a9432a7bb20d49ee40f781ee53b29eec0e101fd48d624d8dca81ef0b8c07b51c185f60dfa8d0c06b288143761fd946699d302eca8a4b5f81c638b256ac13f00e21dda40fc7b1068115fe878871307071bb43fc437d807e027a07bc0f72a0610fc64140f799be543c2bf881f01ee0bec0f6840106fa0e0c37c87ef0462006c0368ad5068246848a14ad585f61004102829d055250b49ee83e486fb0bec200807706fa43748aa82310ff2186c1f2829d15aa544c8a14b539a86339a56ac69705f6100456a914304060a748e083e495ab10040ce833f053a4fd41f249158df201cc11840f785f62d4c48a94e315aa104c108840101ee0f9413b82bf26aa220248ac65d027e1ddc1be91452865207ea87857f04224e2c9c3822d00ee207c48a822f0de250fca4e944b1aca092c7124915a9c62d7ca518e1306aa38b240fc57f2a1e24522bfd50f103e48d4a8e82fb07021fc43f787cd19d215fc6044ce985f60e043e8837f294e5484a858ce88aff0bec1bf840102c2055ca8c94c107ca1a3c820829d28e215fc19f55198382346c69780ed057a341291ad51d103e317c6048b3d0426037ca8c5159a2b248d2a92d525048a08fc76455259b1208e46c35523aa46090411f8d94aa473b8c1258d88903f543c0de881f05f60dfc8cf94a72a43100417d83810fa20f9414e83411706436c8a1551f9e563cb43b88f28903f543ca8e8c5f103e3022664c6ed0fae1a34389481f881e084c76c865d0eee035c40f8d89049609147718ec9040a43c46648712903f336c03e8cbb0ec20b1407f881f11095476a878b82aa370c9c1f2521d80d24872a8cc0f31c31529e200806b294e0272a8bc2471d9154564289162aa27100491494a78406529a07bc0f71a09544603980771c25543ea8182e719055436035817aaa1733ac1028712a98310041f294c1025a442a941c06d2505542603688b8aa0f125c3835505844a0e02a81c42910052f0e2128bc2aa03156c3ef54ffa836255aa7ec423129940fe2e3903ea9f305040f054e582e20e0aa6ad38b20fa08b403b85bca98f10241ca842ea8cf24ac815811328cd0d7615f83cd06b952fe070865110b1529e020833ea20344043cf54798cba109ca3c4ac7958e302c59f942118c1526e1f68430a9330fbc3ef54838fa61fe2a3dcac5073e2e0aa2fc4970e0151361f69498a83b057c0da53dd8c421caa9bbc13106894a2e3b68080a4b714cc7104bc38eda1daca354b71a032037c1ab860b03a508861b88cfb01862dc2092d4c7024a0bec1d5822119be100c16c92c917860fb45e28b3d1996535494542d9883a06f40ae919f07ca0b648594bc3a06a0fb492d4bb990ae5292110c125044253b214bd487220d088617683ab05f64d64110947f07da10c44519019181252fc59e42218842100c1d582fb037a05748cf865d20a20f941c186f9050a51ec95987e5208220a2092d4c726ee088466f83b505e210941c58433114a212c451901903020fb4883829728be5074140828f08060c1c826874f0f5a0cd419b8325056a253405d8d2d1a32343c0e486b70072180431881fb18aa2cc443281d1107a05240924297a20e06f44a68325209a32a2110d377294e200c14b8cdb08062f0c11083ed1772496e0de948297730fb421283e504ee0b245dc88a50862496ca2f4c4983fe0cfa5dcc3ed109621ec5dc833f03e62f14060829497870fb4a7283ed109e212c43e88a508620f242048c49270a2e6a110c3ed2936190c5e187430e920884a41436183fe0d12110c2fd05fe0f841ef81f10cba4104353876d044250cc5d486ed012a0d825e1c64307c2526c5e1948299931bb4a194bc385fa0f7c20187ed283e0ca466447218df250ca14bc803086622945e182f10866229442583ed177221ec45187210e5a1f8c1a281f3178a030414b4bb9822604c45dc4ba9884a197482086a728de1db416f472197520fb48838403084a3474a6387ed0f5a53e4204872107ca0b2c9ee833f02262ee60e381c30c62) (q (ReplayFast.packedGroup 6 0x454090881492a71b1c84348cf919e254a819c6c504190b16163924285830b141e482c091e7212c274892b062e40aa448c8f3112210aa809c31b20553fde1f986310246071a65ec84b114a31e6204842e97d7519c82b937e829f10440a74ba182aa0c1259dc84b038d279602892aa8fe31b043d94325801e005c04e41f3897a16e20b0c7fd05e10496a878ef481ef0c9407b8125074e0ea4178412583e60c9420e82fb2066100c07b8b3b024a31e4895821f07022e841a18341040207fc713864102c21fc44f24ba185f6100c3d287ab0fc61f943f887d30fa21fbc4f281bd0c3e06fc31081771fee341a4f2d04128c105865f58cfa824b03dc0f9903308060c9417d841d167631e4172912b289604940b0815713ca278c5d0802719f6536263cd0330ffa431a59dcc79019a51340e08b3a98f30124023833e864b527c19281f3056e03dc1838c7920722fac8094c49a00e5282192c1f3197a108c8198403037a414407b80d328ea190ca4f8c790cba49740ef813f2266003c024804702f6312419287ed068e1d243a182ff0d4e50c488e43258846100c0de90510f4a1eac192943118a244763e79432989349748998049007e100c21181bd20a2034ca3a8c4905e20b2416782d70fc64b9413a94330dda20a263cd49f29d9312621181bd05e2312463c83e5019a44cc17e80150eee44740ec50139bea0ef4130825504de09b411b8df11be637fc8098d60a94314c46fd4ba181822e8265ecc5f01ee32f2a4fc7fd206532f659e8beb19792ceea6c8b3a9c0f381c6db80f91c6950c63b5943090fb100c43e87eca913389c6875409868601341a04b3ba8122ceaa3bc01500160342a3ac02100260332a26cc49019a07041f2544b83fe53aaa1ec4030f5a19043f65421807e48f2a0cc08901fd4e4e235813321094c6631f851f0c3a162a970cd0f00860cfa819d03319bd498e24b92eaa18f03dc17850139ab61ac40179012a0735224641503381ee51d2818c6950e2532f665e8cba9b631b1436083449b571944070951c9b3f1a6c34987d69b0f178c2a18d2f88be421268dc6f90fad344e32c87f89a1f0cfc598820a99bb01a48864cd58a86178c31f845f0b0532f6070933b194105b60b68167004d3286208943a98f3011c024834498930f7c14380cd008e3122630c6f5117107ce07b81f305d9317631f90c683e703dc0f983b105d531566ca8d89047a361a605c00b01e12ff6006809c97d703045e24bc7a4c600fc00a80cc977b035ca7c4b9ba342027a5b8c54b0c452cfe1f5843094030e8c0cc49ff93fe28040134b3b96624c6419f4b31867e1b3c1a1483990720402582c2fb2831216e13c885a90fb0d043658b0486c3010409b41f381ee0bb43fe81f28533527c14c42bf825a0d820f9c80319be30241fe82bf1662030413c887d05f607ca574c07102e907ce1fb8341068607cc0898ae890fb09e406083f70fb2504c424884f10fa0a5448981f318ba0d0420794b095d32cec0e14ac78cb6078215fc2bf01ee0bb255dc82320550afe3fe82be93030beca72494b88321dda15fcc09057e2cc4060894b19ba26045f59077197a1d84819894e955318fc28b49818832530a0cbc84d0746065a4a5cb310f222f6a1abc65b02e2078215fc3570f2203dc4c0841b15d2252c13c841301be03045ed8beb203221fc56381cd057e050410891c09297104c06f80f714da2f1c815894b12aa40644289421039a2ef45cd81410fa64b8a4c0c79101ee2aea1abc7fd06ad216e3b0885a86af1e4407b835708322aec4c082790cba38443bb80d717b633745548c6117d6103c43f82c30ec232f24c0c0f728ea2f1a1abc79101ee2aec598827906ae2cfc4c094bd293e532a1abc0f70f222aec13c80df08260d5c55483f717d640645b894a518c2335417d935897d720c407e435786ae0bec9ac82790182504c424884f203221f4a52891319a10d5e1fc87d90826037c13c80c128262124427835710fa244c62e47298e52023a5edd4a128252ceea4f8294966303dc5e24ae996762cfa55dcc0b294252ea554c0c1178d2a6e6d58d9f048e36c24c0c0c115d11a0ea918d8b1db2090c77a43838cba4102110c6eb070503de11082e12a160fb407b8683209a529ca81822103fa10044c0864115360e2c1d4843317b6228c4528c5f2032212c8838beb1552508459081bd084e19743bb8ad5027e40e40bd85430c4602d4a244a9b81ee26042a7950b07da1a0c8269503044207f43ee828f060e4acc1a282f307b20bec0898bdb0862228c4529019111a212ca26910703862a6c55480bf072a3bec76587a10cba1deca1e813e9303542c07b83ed0d064134a8182211942212c4528abb25660bec4c046838d060b84110468381ee1a0c3a787ad2a060884a538c8307da32844258c79114a2aee1d489808d07100411081fd2a0603dc3d682e11a1e0ea4a858bdb071610cc4519019114a212c1f68d13157651ec5fe8c5528421a0c5984abb880208840fe950301ee1eb41708d0f0752542c5ed838b0866228c80c88a510960fb468994a7152229ec55d8631039202ec818827716e21a0c5284d1387b6109c15a80bb039218c45fe8abb18aa50845984d0f81ee0884a818d0f0f5a07f420082fb08420cfc69794a31a36008c00881369a1f03dc200822103fa0b84687950b1a2653a2697c285299e) (ReplayFast.packedGroup 6 0x1640c49308a607013498155e58d5e12a48d649f193e231a28bfd17f2205480690091acabc71aac4ac53e780a24f9aaf0c6dd00b6245c48e8c8f21ce20ac8ce8485028e4c22aefc4f721d14c2625493088e071aac38155dd8b524cf2aedd2fd0a5a4c2aaecc06d04b60282aebc06d0086094405055d58d9a13faae9c73519c95746357849b226d573e2ab86b90f3d5736362826505520822903c63f240e162a174c43f05d13b2662a824904863b22500c11d140251eaae5c0df2b895726206864b108d216e073885aab8f0fe439b8ce4ab8b192c314953aab87192c6724daf883a36baa9ec0e12a79570608e94412b6f235493c489580621ad422d458d80d601042c64893a16a4ba2340c3510742224c44a8c8f0d01225644a8893126a323cadb45b38b664d2a342c6850f3d418e831919cab7f13b428e545d84ca5172adec2a7254d5176153945cab77163c88151f989aa47e2881c6e9220556e61a59508ab6f1e7c34292c6ab6b1b8448655b3862a3eeaad8cecb1db208ec6c541fb807a07ea93cc5c524f156be31c8582ab5b08e46d655ab8e3e1d02ad4c61d0c26160aad3c65326ad569631f8582a8fb022452c53478c6e0fec9a3544f883251f227fc6390bc213faa17c40103fa513a9e3c40107be50ba901c6370cc241ac81551f7a78e480c3a850fba65e43ec8fb534f85f60eac9a755a38846197492e813f02aa51baad0c3ef0e6e4d8c59f559fa00a56763b9892d1209566e377848ca5cb1d0c97255998e921ea43f64951a66e1e744a8559787e6071aacac07327a5564e4568432838b18d40e24d5f8492357a9e6c02f279940e61d79038857f0ed415f54b9825252e2a0fc289283d34f601c8d3c84bb1b0412e53c587e64f12ac8c02f1da121ae033886aa4ab01c492a521b80c2486a672c62919c94dbe03c936eab170fb4ac5558f94e2172c5e0558d87ee0722088c1570221562e90481c8a577049c95d5589a0ae21a2ac3c40d23ed52be06f94aea4d7005400580cc9e833d0433345158a2a49aaac2d0950b6d560e124823b1eed0a2e145872aab03552c2374dc19f7e37026e6c3ed108d37066e08dcd1bbd55fe30e86130b0d55f620187ecaaf70f641e8834083bb19a40ee8432aaf3007400780d0aaef0bfc887557589ee37ea687c0b307c90bf600782fd0256343a929c54724a515c617f8570aae712a47d94b05837a2c12ab8d1432a9955be1f681c89f7f55bc7df849d1fa5373624d8dccaadf128c2548fa8a577152c95d556da03a10caab5c1652381457e6d8915ea2ef42ec23688070d9a0d123acc6c722ee1d62ab4c6c10d8a0d02ab3c6c308e5552e028954aaacb2ccc2e28b38aac7100c41487eca2bf082c8af55618c86145a8afcd0f22be0d12aafc3ed27a1532e1da81312995014e0ff8052aabb0becaadc42106fd494e17e9252a5770bf495d5559881a10c2aabc7af068115c63d3910e824b0494765433da54e161419e85828acf15c42b35555a866109c8fe813eaaa722cc9e7555182b206d2aa7cfc71fbe128c6e954759d960a4c77b54458d9211b2935c6c928893d6e2008f5aa03b2c54a9b8ad89ecb10843e694749e9f38846fd80f91b213d1e037804301413d0642a81d08537192c14d81d09b73103480e4dafa85a1fe26d2c2fb24d536860ce813e953736946d78da1047a092454d4daf9b4a092c1208a9a9b4336841218f409b4b36946d78239048a2a6a6d7cf65047636e26d2cf4f1e8e08fc6d24da3aa9e368c11e82491b5d368e6d182431e89553e7ab8ddf04763e02aa6ca5f0baa2daaaa5c4010096013ca275549aa5a2b042e28abcaa8f0f7c1ea8346aa6754cc640454d8d2a1532aa2c2fd024e0442aa1c15f0bd616e24ccd05113320f92411c8230865550634a86890f61207e0f581f1103d53fe1f794ff293154fe52a85d11665207e3518691103d54f6325840d2a77199c42a81d2aa7331ec2e78c68aa6f0e4c5845535953a174463d55338b8a31eaa98c3430f065236598948caa5f235c334552d8b961744663552ba8ca10caa21c015288554a600b800b0279407e9c09047167d341e1f7901e99fb00c467e4ae9a976341c35340ed81da2ba2a8cc3772a312246204889097fb01a45fe80ee981700346055527801a002c077552380860272076c01d002e03b23c4d0410f12188aa90c2391da1341e683802101d9547626f8532aa330434a87c78b0609542e11b82f0aa0b19042c1503982ae40e2a81c16300d206e2a3ec65b28f953e61cc8c82a9eb08f46ea485981be2162a76c65b22dd0c7e1f4831ea9d70fbc3f0511b8c32446aa74c27907e20f3aa72c4d323b553661cd9457265d532e2f88ffca02710141f2492ba02624aa448c38d1121528e31f851f29461472a61d04d0e9e1fbc3e7942b112d52f62988e20a23b030c88e54bb803e006407654b1877653eaa53c01d002e03c23e2c8cb0f89528e22f8532a94322849b9435f87220d7aa4fc63f0c4614142c55345881e4d12a41c7d322e12fae1fd8bea8f1b1e342a58304a557320c9558c5ea8eb0c0c1c0544d803a033a14bc3ed052d512e7fb9057266d4d261cd9209265d4aae1c68c34906f20dc219524385ae50ca895c0e1269144768059106a18f1084a415087915210c21abc41f06ad0c2ea6280fc852b0c2c14a4a0194022132479c3fb11e540e6180912a8243))))) (q (q (q (ReplayFast.packedGroup 6 0x4da6315894ea62b08ec768523581c64d4a913c66311aa4f1287dc41321f5066608d819890b3104c42c48df92d6172c51845639fee237c2b151f9ac023932888c3370b0941d61fe8dc2a0bb1a5c35087d720af109c9d8504788060d0a822c44b08a21eb4320858a9fff12746ca4fbf884e51227a0c3f5208a4cda71cc65b2a8538a622584510c821612705d047038d370e17d83a70685351ea9789549a1b0fbca634d0185f60e9c20a837e93f7235433449bfaa4a56c24c7c90109d24cda18bc9fb131e26fc26a89fb137e14b400d8013062e444450f4a3b806e2912511c76f1c51287e82e8d469407026c38949fb889a112c4df84db131e1a3c34b82710e2526fe4df898e939f194c2db498f939e113422584d90ff600dc33b93bf037a263c50f801b0042072c07080ef1a0a4efa4d6c9fb01c225ea4d3c9a714061cf44d649a78e6a1cdc4d34a21ac063a224ffc6530b71273e22e89f6932f106498a445d88ba27fc4cb89cf1442113451184a51e25288e226844b1dfd28862258499093e3c12505c423276127fe50589ff132e09c47944a0b9416126c2258f02941f1b8c9634a0b889a3c424ffc0130036125c05089968f8b1f1443849fd9f7e128425584a71f55278632c8622938b126424f8dc29357112c2289504932f265c4d584990942112c24f89c51b85271e2528dce9357265c225844d092e1a5c34789ab1b7a12943888dce9357265c225844d092e1a5c34784ab094e1c447d54997889a112c4b1cf031e2212746c946458c9610447a040dda44e33ca01bc44d0896037401b86450a323432322c44f08a20c5c22e866f0cea188a22ec44d138a57f218bc44f08a219c433b8622806f037424b844d0036004c22589c5006e3bfc78284a31b1a02842258037089a3bfc06e89c51e0a127c18b86691202212ca2084a31b1a3c0c24b84e9205611740d78eed034a3a0c8ae82571db5117600d8013013d0c5e4e380370896113477f80dd138a3c1424f8f03094636343ee830708ba391c08d831712c606bc776445d804a004c0d58134862f0c1c34786a108960c5c3d98f0a806f03744e284970036191424e849909363ca46ca89971dea00dc05d916323b6212c4298e4f1202255c334902b062e271a01bc0dd0c8a126c4e2849709323ca424e8d95132e3bd43ee80250036004c0108dff006e27848ed90d5013e393c7458181020a11744808669138e27fc183944b1356288222ed61711e641d4274961720561ae422e49e18d3a1a3c27a84f70ea23cca4cbc01b002606bc04f464581ba11344e28f13094a3c4422593d90fba1a3c22786a1132e1e443d885670c8a480c51b499781ba11344e28f13094a28dc33489011096585c71c91631452282c05d8996939f1a3c34b91f8938b125c4dfc6970d1e1c424ddc4a9246926ae3ee868f0d421ecc4cbc44f0896114431f858b0a3e044c396895ba0ae510243bc2fb08024da2417c64f1ffd204eac493808ebf0eacab546a583ce07a41e744418826572a06ec0dd088228da2a9c553105d110622085198cf2349446e444193ee146422086a5102621dcb08875e90ef19dc78e4813902627dc28c84410ebf1d7c4fe4813802600844fb8519019e1a94b0888130186282a409c44f08a234043388e0a8ebf2fac511444193ee11042f695ae88ff0bec1d39354888328dc06ec637137e28ec50586a50882113c22588ff12022414485887f20ee212c2749617106a24b4a20916320564b3c08980bb2bbe1e4439688b111764c6428f895b0c2a288c50794110e5e02f432489ab01ba1e543be89c5285e265c23f80e30ec20b0407f82430ee911fe4d583fb0fb226ec43b82e3206a227c4f08409139d037635c8813121a04843af80dd08fe14aa51dc6a51476240471cc84b09d2458c27b92ce947718dc4df44f9818613e2352c6a52c3a28dc31b9163109624044dfd6190ccd1a96060961d0fba1a9434e86970d1e1a842258803147628744d982e328aa26fc3b780e30ec238e2b0ed61d089619c433b8d212081587e0899440ac3b112c78045198a5a146246ec6750cde4102426c84d11ba1582b0dd6190cc9146631d8518938f03dc4e356198c92287282bd057259d585e42584e92882157481555af8896114431c95af0b0a58563c88113295156be22584512b5d4efe32a90408a33113c22593bf0a321cb4b09c0bb29a3534496756118aae1564a54560f8c3a2aa2472c4a90d5e2392b06c4d50e3148ae1b4922aabcf1a243498754a3d701b48f5524f991e439c927920e8e0b1ac438250fd805a08fc8db90fd2bcd582e3d6934eac130fe439b86290fc1581e36387e3226158160229014abbf1ad4aef55fdabfa3c72affd5ff15b1580eb018e850b2a3c6ab01c5930b223a4ab00d6011c8e155c72956018ab6156478553618b0a4d842c355ff8dfe2d02afecf1f093e3c3aafdc6390cf549262679248abf300f422d55f787f6411496755f5a5e247ea8bac09d014206bc2f881ab29192ae60358ab8a1370adc6ad505fa2ea417c84d55f1897a3d1aaf3c05d2be1577e01b95de831b063495048e59232245c48e906f21ce20ac36d8031235a579c9f4848321d214e432684e70c5a2392af9c05d005a57c60c7808eabdf06bc05252f1809a4bc28dbc23f236d57b603d93da8e7f1c7c3b8873eabd707943bd835b0d0e57a643a821cabcf) (ReplayFast.packedGroup 6 0x3326dccdb9086554be20e841505d94c5698a8edeaa4b105421d9050aa1b03044d8435f85ea0d7aa82c3e9073210aaa69cd5524b94af63d692bca98f087c86954c381fe4e743334dbd938a36f2a56cd0b03a1521e31c845f20f617b430e8584a44f192c31585d5244d51be09884fea8d70bec1d58342a8c318d4061958aa2db108c8b654578c9a4b9623c852a85130a24972544f8b9219a2a18c1450b960a6a7dfc65d1f7d406e21192ae9237406c48d50738d8241caa16d39d01fd502e2e58664a7ff1f3c3e586a6a7d7543400790d4a6c70fbc9b18430a7871cb4a1e53978226212ca2053838b0e4fac2c152af8cae45b4009813ea077212c274944120761f7a956d0191235158e31881230ac54a561b6943e856300bc11d805b2816483a151c2a305620f92922c6ed0f161a9a920d2e90ef6217c49d87c6a47f09c4938520b812e024c01351fb815e011c00951e9868a4a9c98c5175a8ae4e5a8b0c11b0736515c0e151578306272a459c6bd139622ccafc512580ea425a391c7230de61a9a885c51b041e3b42868c6250cc9432632992409003023c89293828f2f1ae42218d0903f21e5c39d47d78dea0b44915822e8e4b36943eb40b18e4a02c42794013802620026d7c0131b5d42f600995a2a113004ca27505d8026558a822c01329a526660098998a083004ca61416d802605b27b2c013247d38a600994309aab004ca374bc380262f0a67ec01328d531460098c50967f004ca164a458026518251fc013278528ee00990889053004c4144a378026442a44bc013112d1a9e00986a6804f004c0134a31888a56d2514c6dd00b61ac4122802f1452483c518808f07224a549914a318d62462a514c6dd0d62091490f4927a1161a4c27948838816220c454842c8a0728c428191bb217613f478745038a0642ec27784fd25fa2794493812b21923c3c85d84fd0a0a28da493c5030c324bf485d84fd2bf6188430e89e523f60cd48148f0f255a1a0c78e954d1705140e00990bb09de13f4281861d25fa279402886d103d628ec49380a3004e494c95d933d1e1d249e036806b145201bc76e8e851e2a57f44938f12947742ec27e8d4f1e1d28c685d84ef09fa4bf44f28a3b22c2494c51890c894774bf485d84ef09fa14144f28f0f2bba494c8648a3780ea3d3a518c06f1e1d28a60378eef014e57d2342c6ad0d0a484250fc1a10b5212cc2bb85fa943b01349574a0d849a4ab24fbc2632be127be905931a834f069c26293ed23d2142427e85a493db27b46c784991b1927b625384a11dfd279e2bb90d092a301b412b91ec8c5f18bc4a849dd808a11ba4e5c02f00b2023a4e0c109033a01046aa49b78dae42f438149b3871a31e24d6d3410b7126ae17080a084bf01b412f91ec934f12ac5b549a5859e4ffa4c5c06b1307067404f497b808249124b8c1a9014925ae20683ed0c56521c0e448df87364f4234ec5430bc2160a28cc41b1a2511461ef83d5067d11367408d8b0306391218bca5f16ae0e6c5b34037801e455a012c0131eca50c2009c013062e28dc46f80250a31004e009898b062e28dc226869d0c96237c315803708a2044c9d2900292bf240433344518b8638a4522444d8b860c5c51b88df08a2113432c85b90282400480c88ff0c961a3e31586668a33004c4c5401b8b2e3c42009c01b0025113e20f815d07564b8a009c013146e0c5e28c8316804b10349d18a1c80271a3c009844f12d5004e2e18a3b004a004c71489ab0f5a04d2227c68f089e00dc315890110964e5c4b889a512be27bc9e289c1208a50f4089874f038a27724b8c62b1202212c48588ad0d1e0fb40e38113086625c48228a3a92d718acb0d468f92d61a3c08e8a288d1f237c347862b2006212c480961a92e3113c4b589ed0736272a4a2c24519f9237e22789ec91bb021c07f47f7874e434a3aaceeb1e7a0af471643f987f21cdcae1469d94521714518401b803650cc32e905c8d1f25ac2e88a288ceb107c09f445d928a40fa225c09f1e9d0e0e4fd93c48043103459f401b8d1e113c00d845d0b861fd40108675146e19a4480884b276e26ca010c383208234b4010844b0ff628dc34e89e7134a1ce44ee469d8d3a4f644c1873912e11a769ec897a8d1f113c00d845d0b861d7434e868f0e5a1d4c3aa83830ff628dc8b389e727b2260a3aac69d0d1e1fdc3aa46a18c92198a227c7fd1475112e4d38a3f136e1ce450640218026113c2258021019a147a34bc40b0861006e34e86970ede0b8c46f88030036237422e401b93ee1a7434788df0ea21a5c3b780210026033c140845d00361a841f083d7056a0b841069175143d237e3fd869d0d2e1dbc4fb80210026033c2258a370a62237c3f482d7295a388492e89ac91bf197c2988d2511bd27de3fa89f6a95b3c04aba8f20a2cf56743344217a64643e410b4a03823a07123fbc6430ea5117622e869d0d2e11343b782d724ba28744fb898b0cb21fdc0708a311c5a387c2c88e2293ef287400d8021006e29143218383208203bca56898a91bf1fd4820445d862e1a7434b876f056e14c422e89f71e3a11347878317146e117434b868f0896136c26c8a030e26237c11b825f0b1e3b7c374806722cd280e34b868f089a112c50184d8a8ab1034a4d53d1ab0e406c9e853d98c560fb4ae453bf8c520fbcae4505d9c2241721c1c1bd0705)) (q (ReplayFast.packedGroup 6 0x4da24d0c9a32752277a4c6c0c1134125fe1f9910692eb53dca73496d87da45824b3c5e9283925761dd8e44905f3c044dd8f1e90471d3c15a481f88720f444018425130e28cc32581ef03d64f644dc90cd103e406405d88ff056a4f2c3a789da903f433406f933a8f370fb421888a3114a406442581c90c0218ac4bf94af13790e063cd87950d0d05d61fd8393085d008e0088023105e207c0ba85e1026e0e044ae85e11c061a4435187b11ca50e061c0881f105e05d42f089b50d221a8c3d88023002204dc0f881eb13b10e0640f882f02ea17844da838b12d905d640f882f02ea29044ba898d03da07c44b39429070207ac4e489a11046274a4e4c3ed081231e49cb8aba92cf27244b3839513a927260f681f128520e061e887d3070126d6348801100461a8c0f5813729152636520881f105e1a4400880230d4627224baca41103e20bc348801100461a8c4e48a412a5e05d61c5881f105e1a4400880230d4605d43d9813509fe27b44b6c97512d905d640f8967105e05d43de8653131a18e42a190c92bf63584888869c931b0e2c40f882f0d22004401186a303e207ac09b87b1068e26d44bac98d241228aa0bac175103e20bc348801100461a8c4e4882f103e05d4503840712ea26d46999050940f0e2c1f681f103d610bc55d88a50f22212ca20811309fe27b44ecc9b5068d05d64ba838b103e20bc348801100461a8c4b6898d241205d451587b3026a13fa4c6c40d0812263469c89d882eb25b41c5865307da10bc90488a51456212c2a185bb028205d40b8898d295a180450c81c706631e4486f41758ca60e2c4b692091456150c2dd863903de00640118175037a25842138623238e0cc4abf49759482207c41786910022008c351897513931ecc09a84ff13d925d61c583ed03e207ac3e989b512c225d42178abb114a1e44425961f068d26d61c58401147226c4411c82311e1207e417881f071627241d58a07136a51bc3c88a1987da2aec52049b5944a1a4435187b1105e207c4e483ab140e0e2c1f68631085e229442581c70226478c50c900f1369286634886a30f6220bc40f89c907da18c41c583ab140e10bc452884b038e044c8f1958b0bd207ac55d95f70ab626c41498ed2940f101c9d8897493931a4435187b3140e27245204a078bd2194c31c869d09fe067c9ab8d612bf5207e417881f1482281c203840d2762261a4e4ca2528962722503c6370d221a8c3d983ed086253fc4528e03109647f240fc1ed105e207c1e8956b276225d40f58a4113e718dc1f68431272e53fa417d459148220bc4f98a39140e10342048a1910464b3a50cc7371d924d344b74a078c6e56844d849f3905e28e44f9840d0812261c9a689d493e728b431b83ed0d3207bc00c81eb1576562cafb842f01761cb439a88a5056a281c42584012882272470190831432044c18d948713e611e4767482f871628b451c9411136254bc4e488f3071a215c4ea934d1bda261c0a0882eaa5f1004a14545992ce2904a97954312c218dca2c89b1080253644e4554392c20e6c4e484011362504451c552f8032008c0bb89672a5e0e2c1ca8ded13a954be4b383ed145a4f444c349ed93da2574a5451e383e207ac8f155258caa007ca24550d8a72158aa63c3a9298d4e5e3c888a5272e0d12a14c1f103d64d461a09615067d207e0f881eb103d4d2631d9114903f0cfc098881e9d933b244d0520d8c52526255dcabb085d25860de8960a4130fb490495149a73107c0f681f102e234e24bac40d081225d28fed44121bf044c27f50d18182070a4e1c5d121a12586213905092bb270c4ae89609387047408d89c2a19b192ca5750638992134c2c44ec993b21cdc4e94e03948227b64e4879d14492576091895c92c727b44b14df78d321a440f68011003207ac050871518a937c631d935098ab3b2462a8ee304763b526f5c0e101f9358634c8019219933ee79885971d1126761f99348842f07b4008801903e207ac00f834b2a1a267411b942919f61e446b0842106fe37ac1a0834507fa03340ce8df11be6027c35d849704e20bb46ff82b70dba085a6f5c9c919f650a4a86801103d6007c0668dea9bdb07b40f8955a9bd737c418a8df49ac350a40f681f12ab607ac4ce81ed285209d467d82372a1a00641a595431be237cc6fa8d610d760c5401781f910be219c647882b233a46dc6fc8e0521be47f46fe8497279d33eea978e032852267411b950d0d2207b400881ef0d4607c40f5801f06960e041bf80cd1be237cc67d8df5241a153c83185790aea37ac6fb8ded0d7a33e442f8867191e42e48ce845b1bf2125c8fe5063aa1a004400f8e03019a33ec0f786a30d220d2c4ce942903e207b41c0837f07ca48346fa8df303d637c411b8dfd2a4a37ac189819312ce05947fe81bb070e418c6fc55258a9e0cec2c087bb1bee067401e86bd1ac2129caa991aca1970c4c84e81932195380e00f80112a1a03347015429933a5434008801f06960ea41d780cd03da37cc0f58df1046e1a4400880230d4604d46f5803928520c6c70187b7024609bc1368dff1ac21b7402d920f10da21cc837882b2bca14846fb85751bf950a60f68df303d637c411b826f04da37fc6b086b10dba016ca14499d933a5494a868011003e03340f681eb1be237cc11c8df4aa4b5434aa18cfb2a4a0bc2aa1c011003e) (q (ReplayFast.packedGroup 6 0x48646ce84a31e36140c97c9125243703e47165219892e57ba1eec02d00c23cdc1ee824324310f7602886d104c2082c699820d288e4a9470292ff1e7e00b40308f371caa0f7490ccd9d11f313348c843dd8d5a016c01987070436245c48e834b191e20ac10c808f01f20adc0c081831c5a3a4c0ea80ec805b018479b8e551a663cc447c8d9d095600b478d83dd1dfa26dc90d8ed700a24bfc5068f3f1dd61ab41219218a437018479b802d1e360f7477e89b71e6223e46ce84ab1caa1ac4124921b24323baa90dc0611e6e23e46ce8249005a3c6c1ee8efd1caa3cc40c884ab20da09540d98a5d224712c479349b78dba1b5c7758f3d00f6148612a915487bb00b478d80611e6e3cc447c8d9d0956395412583dd1dae28a494c90cb1dd61b5c1a58f3d05a241f21eec0611e6e3cc447c8d9d049600b478d84ab1caa34cc5068eeb0dba1484415891d22f63ce41ee8f26805b395479888f91b3a06440308f37095600b436d805d136e3bf412595f32532209441589591dae323c873891d0d5a1aac8cb867d1e7e3ce438b82a9049a3bac99887611e7a1f8c89149b780c23cdc36d8e551e6223e46ce8191095600b469989b71dae014497f8f3f0d5a156c4ac92a304863a4c775807725a526de0c88d5e91f33cc490d8ed725363c6c0308f370db626dc3588e55255a4ac477e929f11862474383823d1dd61c2479e88f91e4e4f8479c529f80c23cdc36d80450f0a4a7c74952b1848e4a62956c23704da4a6477e529b9e62486c76b89b700c23cdc72a92ad046e095c1368eeb25363bf2956cf3124363b5c0308f37136e12dc5b5823d252f217477549b7808a018479b8e55092e127c78d8f2700de4f844e48f3901423cf411b826d1dfa26dc84e521b9e62018479b921b093e4a5a90dcf3124364a5e78d89f71e4d486e79380611e6e1b6c3688263254a38140228e5509925334aeb80a11c5a3bac03581e524363a4a687c0f103aa343a8dfc4b1069123f62ba92fc8997217478d406180c2132c956924b1b3901868df8e2d0d86395479892ad1b3a353c02284cf04e223f478d8f3d088a018437085231e4e4bd49eb8e051dd6028401980ab03ca01ac7499603020a4a5a956d1bf253b38b494ac0f91c0a4bd479352918de24a3e9588f26a48b38b4a2e80f91c0946fe72a91bf001601a403a80731b3a3c6c775802d24463b5c13292b920664914798904b094210dc87b9102a48b099491cc4cb0e3146fe8df8ed71e4e09942638718886f34cc9e78efd086e511a8dfce55237e470c77551bfa37e3c6c96b8f26a37f47f46ce823b00721b0c6998f2725ea131c7029239237e128479892451e7207dc42f8c8f26620adc29980f10cda00346f95245898e42fa8dfc23b00b6023c96a88251e7246fc0068d02a473063c0c88efd263a3cc2911d1fd1b3a08ec01786c3001601c403a8e931e36354c79884cb233646242398e551e7e153c0c181052521480669e8f3ea3fb01a4138928ea3d7092c6ce5161a2c2478e2698f26a2c327b4888c4c91e4d27b67988237092e3c348888f1b0db6061c77587091e7a458477e82471dae420479c88f91232245c83790e7115e1e1472a89ed1d2545863848f3d0db645840208e55115e22c4873878523c23a4c71682cf25294586914929f030206a474992a10ab239520c3c6db046e08f41208ed71dfa010c84080a7253e3ce479f8e930aae1e1495088bf030e41bc72a95df06663814153929ca22312f479350df9382432636d95d12446245c72a90e713da1e1474949c18d5e09b413182571dfa3b5c77589a1256e4b9c7498e5513822462825c07100ea580a764c191031639548fd8e929c07002c84b4df388e211cc6f6c50909fa35862b286229a730cd49624d11806248022fbc62325f219b42fb4c798062129c9944ba9894e4caa55dc00f001605ea55cc043259928ce375940c84cf029c13395f4945b4f1446a91f4901f0fb44074a078cb2281a515c24b2619268603189a0944b179495e48df87d2237a50cc1bd29f9271625089c48e7f1aac39f4a0782ca520a381c6d70e0507c60f8924493db010455c49e98bc243223fbc4150fed1a7631c869c84bf135c12f49d98806582a12dc25b23d527560cf930293a709c4b0645078c8656620fdc6bd03f502c628380b0939b1d1ca1549c9897a48e24ddc1bd175126a656a946c92570fcc49549a1848234424c6d4452b0122461f4889092fb1934a5b49798cba55524b9c65901020a249ff478f86061e3a4b7c629170d221e2a385848c07102c30086030a52221c46c83c5283525ae95688fe92c307bc0f893169047030ca68479b8872085c401802313d10c7e1c682f5063d0f9e8258eea842f1ff40f7879b1046108c0f881bd07ca101410b8011003e03341f389bb03da18ac4d089611be6072442588a5120210cc2189005069e27324b0c62b018226344d484090c92211a411c961137618ac1f6882312d607244258901200a25f2411c961137607bc0f580bb018603049ec882312f125863fe89e88f3726ec3fe89610f3626e44bb88218c56207e325882121991e6e4b089bb12e6102c4dd89610ff61ff44b9881f0c5607bc0f582970f36403c4bc80bb104725bc2028822903f52ec0f781f10c96037ca788d0507ce0f9440f82ec92e74f644b9496192c21ff420282ec93771fec51949b581c6) (ReplayFast.packedGroup 6 0x12ac2518f311e3657b4793430d84a23b5c085802d23aa3cfc02580a31b3a00bc97490b51232219449b83150a9e15dc34284ab1e6109460518d9d043607b401691d51e7e042c02586ad009e4bf485d854f0aee21747988f1b0956065436d92a112b22a84749802b025204c403b8e05004e032410740a3843600b4027806d061a3b5c36892fd04a2083409880a2861b0c34798821b0216012c01691d51e7e0c6401691d51e7e4ba401a94211c090c6685a8919120e132a186c21b12a200b210dc02d23aa3cfc08586ad1dd60c342bb92fd1dae0c644d08a291d2636740ce821a863300b4186857725fa3b5c775810b0096475479f83191b3a128c0178f1b25d2287c42f8e93191e22f218cceeb005a0c342bb810b0356086c74988bd10da42d4016830d0aee4bf476b804f26ca3ce4403804b03ee33bc702430d9dd600b4085804b009e3cc418684ab093e367478d8f2700de4f844e48f391e7a1c0c48b8c8f117a260c749430d82161bf401691d51dd61b7479f804b0d5a013c90889a1123a3a4c415830d13163672186c38b005a2dac798807d032a09d498f8aa125fa381409882a7041d042e0168efd02163b5c0c2c26100c1042e77e818502160954775421b809e389a085cefd091e0614025802d23aa3cfc3568d350dba09b46ce802f00b6042c79893230436246448b891d216a323c41580f503f20864047830d0632103c13c818b2511042e0c2826d1b3a016c36e848f009600b40278d33035a15dc40393651e723c9c281850d09fa142408581091c0a17dc74981f725aa3c6c927885e891f06140168d3304da367425584a31e623c6c79381ad0aee140c403810b09fa14242fb4185830a36742478eeb0926128c265449380962daa247c1851b3a00bc025802d23aa3cfc356805b091e06040d68f3109564594991448f830a3674025848f134e3cc2247c48f030a3674016804f1a6615dc40384730d121c142518f1b1e4e4bec2494705805a013c2bb93651e72201c0c28d9d00b61b740258d3314ba3c9c281850d09fa14240858e050bee07dc78d885f249e0424749448f830a3674025802d002e123c78d80791d261c142818f308e0b12ac0c58a5c8a07013c8c2448f802e016c36e802f009600b48ea8f3f0d5a128c52e8f27091e38b40388e930316493c798885f2642279a247c0f91c0a1434297418592e200b2025c02d046e012c77e80611dae092411e8d9d04b63baa030c6d125e1012e11b802d009e092c12382411b3a3b5c7758ab90da24bf4098820c805b018479b802d00963bf43828185046e092c12382411b3a3b5c775804522d22ae436892fd0416083403682a513564d3ca1f4185830a3c6c382848f1d26140c0258efd00c23cdc72a883f1e7e28ac8ae8d9d1dd6011491e483f8e0a061478d804b1dfa00b40308f371caa45a42ba8d9d25fa128caf988611dad1c1669d802c891f123c281c02d00c23cdc35886ad1dae23f479f448f80963bf40308f371caa061478d802d1456367402290d4830b012c77e802d00c23cdc72a8d330966061476b8a0d25fa3bac2ba8f3f22ba0f76aee8e92830b00b4259804b1dfa018479b8e550072091c1ee8d9d008a45a479f90d51d2645740c28eeb26661bec12b95b887bb0f740258efd00c23cdc2818eeb091e28a2281c02d096621721eec04b1dfa00b40308f371caa34cc36d86dd0dae3c6c7758f3d09662834980912d0e120b4476b8e930b1e367483e909d00b2060c082834b19ed012e0308f370096069e36d89b71e35012e0168d3300963bac12a85031b3a069c76b80510da24b4c9528073243638120d3c02d00963bac12a85031b3a018479b8249034e38141ee8d3b0e090f760308f37005a09542818d9d049239541ee88411e4e42d42868d3d27da3cfa382c04b1dd6095401685031b3a20fc8aa8f3d00c23cdc12481a71c0a46f479c871f0ee21ac472a803903c626543828919216a243c69e81f90ef23cfc18386cd280d20fe0308f3704923954016807b00ee3c6c74984a322ae3c9c41384c5216a46249004503808a13340d792cc834f012c7758255005a39540d38f3f22d236742818df322ae03e47498e2d2a222692281c0611e6e39541ee85031081069e0258eeb04aa00b40308f371caa34f442f883f034e0f7490c8d9c87bb125c12a84a31e3641b48eb912d27aa3a4a0d3ce551a7a42d448c8061251a3cda025c0611e6e39541ee8ed7047a23e46ce805b12720034005804b1c0a069c79f8d3d10be323c10c80f9056e03c471641a79272012c70283dd1dae018479b823d122223e46ce802d1caa34cc6f991571e4e069c7494df3904e140e85a85031e4d24e61ee8ed7122200b449c8f3f0d9a15d42398d3b898a3c9a49cc0611e6e08f43588e55127234f2677c50d1e4d23e647c802c92230f7476b802d091e36742d1c26d2431123e24b80611e6e08f4108802d00b6128c78d8f27091e0034005804b27b63814281885f191e086415b80f10ea9140e0168e551a7a07dc79f8d3b1e71123e0168d3319de3ce4281828f05263814488850d0d124c3ca3b848f0ade4be4249450399de3ce40308f37047a395401c8211005a34cc07a885f10c6323c4908219056e140c79e87550e7e46fc27a868908e1140e379876f091a1a2c2d18df287bb00b40308f371a661b4413092a51c0a0f7424b92fd0ade)))) (q (q (ReplayFast.packedGroup 6 0x46a43aa943323dd00ee326805b00563c3401881e51a6a1ad444a90e90a7218b4273803b10f2209c40d93cf0b3900ee273864d1d2607ac0158f0d088634d429c84550c5a21e440d859d00763954083804d0a0202a407280131c59042e0028eeb047e016c0158f0d006234d435e810b031a209c412906f216a323c87392eb1a9a34240fc92e90c5a0c241888f2704364b5c78d9331233a440c8828279069e094629c864d09ce227210dcf3f0d820a3c0158f0d25d613d46a690e7191e001477586bd03ca110c69a8e2d03ae46d479c95df05221cc47029477215e3c6c37493312206243415c8539113e1e02083c53d020e47920ebceeb1e7a1d5496e418d800a3bac02d802b1e1a042c4a28e55047e00c49e78f311e4e00ac78686bd09a206140fc92e9060e3cfc81085792771061643390b925264baa085c0051dd608fc0158f0d0062125c24e84a71e363cc4377915b1d2640840c4835126663cfa002c259000900b624e95f2800b00ac786802d1caa012c6ce81851dae470c7168057000a3bf496f8944800b3c9c0c28ed70216012c6ce802d1caa00140c6931d04ba3a4c45b8f311e7e041441e8d5c830b012c6ce91c32489042e0258d9d005a39540c781831dfa0014749404b93a63c9a016cf27005a1bc40158f0d03ae367402584d109763cc478d960300ba0014a4a8efd030a2ea486d8f3e8097012c96c8f308097075c6ce802b1e1a00b42c7912d1e3612743788d591e7207b46999603000a01dca4a8efd143a012c0c281951dae38b496a810a83af00b42c7825f09aa43bc798858d2c0500b60168f2703ae367426a825a83af00ac78680051d26063445b90a525b209747988f3f094e062c2ab85da831b00ac78692d904ba3cc48d28f3e805b00b438c404b9dfa061426586f100563c34018849d05a2503479e87151dae478436088bf11263cfa016c02d1e3612ec793402d805a367477e86f108ee012caca93d3292a08bc7168e93275e062479384d1037216f453c8a4f01ce2ac2025d1c31c5a012c79341859a66091476b804d257240cc16683271299012e0168d9d00ba125c77e802b1e1a1344798804b090222fc462906f105a46949e68f3f26223b5a025c52305a23cf2016c97b09aa3c9a015c02b1b3a012c79b802d23723baa016c02d00963cdc8cd8f310056367426781851e36084403386e9031a1634749960323fa49247168f3d0eaa029429181a9090e3bf446283512bd106360258f37005609c46ce404b809600ac8888d9c830b00ac6ce8d4f096e012c79b402b830a3cdc1288e9300563c6c03c90c2805700b40c28f3704363b5c9798efd1a66013c1288e9304a63bac11f810923363cc40ca81eb09420c34716807123f6004c70280b500564c7c99c88250b1e323c8ce834b02fe075c2b6818d25f90c3610d8ed7030a3cdc699802d009e094474982531dd6466c79884a125e63bf411f893d1e7a1bac132928e84a300b40c28f3723363cc410d8ed725e63bf469982511e3624bc7758a1d00e64912128c02d030a3cdc8cd821b1dae4bcc03e814103723cc477e81950d86013c25a90c325de475423980171dd63cfc2a7823f0d02093e18381348437061479b821b1e3612d49778eeb049e488c856424f9c5a061494a8f368437061479b821b046e08ec9488eea8437061479b821b1dd6470c94e421b805a061479b919b1e62128410d802f0d86013c6998d530dd23a4c79392f5098e340c27e8e0508e63ce42b686b703ee0a4c96a885f05620604647834b01f24cc471682b703ae03b210dc02d030a3cdc361804f08e206362638f26830b00b40258497030a3bac10d8f1b0db60c346a88f3f1e4e1314798818d1dae09246af8907032a062c48b8efd1d26439c03b836d27e242c20c6c02d061a012c79384c51e620614775821b1e361b6c24b86d104a2093c98580771dfa153c0c68e92861b3c9c0258497005a1314286850b1e62381479c830d1dae092496a818103160c64749430d80961314230845f030a3bac03e802d009e0944127801700ee06e409b41858096125c01686dd04860c340c28827104a42d4873840f08be3c9c26284b10a1a142c7988f1b1c0a3ce43c281f71d26275476b440f830a20ac48e82430096125c0168d511e7e1ab4991418580b6090c0258497005a061476b86b1005e023c0c08f27098a12c47988f1b03163a4c08483191aa23cfc483891710d6323c87380711ab62d7c8cb4319809e117c7134185861a0614016430d8486012c24b8efd14523b5c18c830d1c0a0a9c793850d01a50c6636e804b092e00b4412882b191e247445e92111d263cfc08493e6861b00ac24b93cf0631093e12792f084a300b40278d3304a2092c1248efd25a63b5a128c21b1e36012c1868f3d0a423bf412883199a763cc2186c21b1e361b6c0f6807d0096125c37e802d009e34cc1868f3109c2094477e825525a63b5c18c8e05081e3a4c0c5878521ee272a207c1ed005a013c084909106da08b46aa921a86330c34798804b092e00b42868d511e7e241c6af89171d92439c8f08e2c861b34ec0254251805a06546af8ed70da2093495289471c0a3ce401595e28437448c025410ba3f63812051c23722a9012e016804f23aa3cfc356804b0216086c0518d9d04a23b5c01792e9216a246418693651e721c0c79e8319226e3c6c03d90c48633) (ReplayFast.packedGroup 6 0xac0028f37005a3bac1218048805b00ec01580051e6e00b476b8249009336748f189ec805b00ec025823700563c340028f370d5e34cc01691551e7a1b5c3b892d30092381493a95de8097001479b8efd22c247aa016c237000a3cdc0158f0d1a660054005807300da01ec7168d9d1e36092c77e92d100960a9c14e8e050fae00b4aef404ba5a2081c10583210d121a2c854822f051a48aa01dc02b1e1a001479b86af1a6600ec6ce803101da08dc125824304923bf47758ed7009603d479c80a30e0224648378cf32bbe13d47028049054e51dc96940a39a6608dc0028f3704963bf41218eeb04923b5c07a8f390ee23cf405182d126be002c174836306d24b4481240f58d960aa46a28209001a002c1968321046642a4349828d245608b2076cf2701da00ac78680051e6e1abc89b870701a23c6a076c03b1b3a00ac78680051e6e00c448c906f252633ca068c0051e6e1b7494b404b800a069c79b403b81a2012c78d803b1dd6095c0768f31000a3cdc01590c91e1903b60028f3700763bac0258f1b2bae3b5c12b86db00da47b472a80ed25623bf2076c03b1dd6095caf740d1800a3cdc11b80d11dae091c77e80ed2bde3cc2076c03b1dd6001479b80d11dae091c77e825b1caa012c78d86db00563c3445788b121ce1e1474981a31011034601d95d71dd5012e94b803b80763b5c0028f370096090477e823700563c347a391911e36061c798404b80763b5c02590811e71012e01d8ed70086001479b802b1e1a3c9c13189f7299a3c6c0508e2d009641bcaef8e05054e49aa025c06710da22fc99880e3232d00ee0028f37047a00ec48c804a807700ec78d802b1e1a00f40028f37047a41bc85a8cf301ea13d414780d1122e323c0768f392bce3c9c10889c9069238b402f81d681db001479b823d00563c34357803d216a07e407a906f1a9a33cc36e81e500fa110c39d84f70f2e14ec17b88390f0103460028f37009700ac78686af264500ee0158f0d000a3cdc11e803b11862474ae8403ba206163c0028f37047a00ac786803b13823cc41368efd007a012c436906f19e613d42978f268097001479b919d117a0d2c74981a527d500ee033802b1e1a00f40028f37047a01f469a8f270076465c881804b10da4cc415b82eb030a345a025c64d007a1abc83790b519e6353407a84e70c5a14e422c88390c1900ee01e823d117e231485a887501ea4cc41479268805b460c79e4005800a012c6ce400580563c340168efd000a129c0764005805a3bf40028eeb00563c34083803b01a2395408482691dad042602d86bd047627ba068c03b020e00b477e80051dd64bcc76b826f021203449388f38821309bc8e940d1847600ac78686bd00b600c479f8557234a31e43ed88bb0302062c14988171d2638140fc8109008e093a01dc107005a3bf40028eeb00b600ac786803b1e72034408592f30d221b0476b8f3f0476155c8d28c790fb622c40c58293191e3a4c70291fb03ad042e79e803b1e721c7c0158f0d0d6a001477586e3020e00b477e805b006207942218d3501a24bcc76b823b02163cfc2ab91a518f21f6c45888bb0316323c48688170432483c3be81f9057653a4447835e82170014775802d1dfa03449798ed7047609bc01d8f3900563c3435a805b20620cdc13787b70a9e34440c0843f077d03460168efd04de3cf401d8f390e3e00ac78686b5000a3bac371810700b607942218e5513de4c6c11d88b1116a3b5c486892128ba1de470284f701a23cfc19a936b0fe20a3c3ee874081a30014775810700563c3401d8f390d6a395498d88b121ce016c4f7823b1dae517470288bb105a03e47168f2725ae3c6c881904b005a3bf413785c30f2216240689033001a50cc07740d1a8ba38140028eeb00563c340188107032203e47168559005a3bf4137843701a100ee08385c3005a3bf40028eeb00563c3401d823704763b5c97982b32b9a0aa472a8e05066a15640c8858901a3030453483b305e100ee083802d1dfa0014775805b00563c3401d8ed725e639544f786b91e7e0cd4ae6403b800a3bac79e86e3020e00b477e805b00563c340188d330d7a27bc1378e551e4e034470280f91c5a4b5c1508f1b1aa63a4c0cf810b051e438c42f90e70075042e03882eb05e20adc169843b04320f944398365118656ea068c2af008e0bc428782eb223e105ca3180d081db03b479841079e6200b477e80eda63a3c9a016c0051dd6016c0158f0d006234d411f810b1dae03b4016886d10e641bc41588c3279e023c7988181031e062472a8e930212456c8558f1b1e7e440c88286b90c9a43a48d684e70c5a154422e40ed82163b5c0158f0d092e127478d86ef281900b60028eeb047e016c0158f0d006200b445888bb21ce20b49e7808f1e6206040c480ed1d26456c78d803ba206163c92a402d805a3c6c01d8e9300f242bc793403b82163b5c0028eeb047e016c0158f0d06a24b1c10a86e3056e3cf48d48f392bbe5174702402d82163b5c0028eeb047e016c0158f0d006234cc47b9331233a3a4c15b834b0076231441693cf005a023c7988e550302013408490ab1e7e1ae48d6854f02760c9c19c80e501db042c76b80051dd608fc02d8f2703ae134451940e580e2343c076403b800a3bac11f919d069a0d2c99882b711ee3a4c0858ed7220644142c7803b1e72)) (q (ReplayFast.packedGroup 6 0x25a2216c409095a10b41ca8968895b13e422384490cae38444fa89d71436102492e905701ae28bc4be88d9115a1fec8678a42889326242568a1a8887112422284470b9a110c463907711c214945de859a8c5b123484b8689001611c2306c4710d3912b620684ac8bb716e437b83488a4311bc236800b258112b607085208887110c22280890959158639a863326c51426701846e89f31584284852d09f114262ed85088c0f05c43e994ec8bef09bc13684e28bb715842e185ed0be6289c4b484430892168e318811d109a54522c6c84b286d15e617d83ab26b1142628489890ac24d2427cc4f914110f9e22f83e70f2251a4ad4872d2c262a2a2bbc84d260915863ff89ea89f3110c22394e70c6a13e2290c445088e194485081d28a131fec52185090a4219542a845218a4219444fc8beb1429154631d908e8a7b1f4c2de453b86a23dba290c6370fb21124223860d1076214c40e852128ce27e2290c445088e0384292450f8e6a4b3a284c5f312d2170c22184490a12236c2878631023a1582287c5ed144d14262f385090ca2193c508450991c6170c5178449088a05142cd45038cb64d5a265c3fd21fd124e24980e301be2caa249cbf501c22bda247c7ef05bd121e071840b0c92180c4239005078a4dd447f44818436096a22ec21703c1116647a831688ab0bec823443b91aa25fa21bc44708922032207c3fb19c90f9e31f94a92056044c4aa8ce924410f762e893370c5e255430388d713850de64e98d9286e70dcc1c8839518350dce543838d15390da661a8ccb0f3a337a1b1c047289a04da1acc65702da04fa128c6e90d7a00c445989cb104e209483790b5191e439c9758d0903f2467499893e9090618b41f8827905ea0d641284187807a061a1afd3050ba227ea1a7c40b108d00dea1984211a2600da1a6c5950b223a8a196c28701710c66026903286230a0416f430d87b2414a184c8ed12810bde7518eab0b223a9a15dc31b05750ba63bd927c857744040fc4011802225ca15cc01123f50a86008920a85230044391428d80224ffa134c0112035097e00892ae84bb0044a69402580220092009c0110025096e0088dae84ab004485e425380224222127c01120b908ce008878884630044820416d802205b2117c0111ec9086e0088e28842f00446aa420980222cfa103c011137507be00893f683db004451f41eb802228ea0ebc0111051069e00888fa8323004444b418d80221a9a013c011004d062e151820a830f353435e92b4830b018c8d1413b80a234e2085d57b1b420d12084cf4902123e1411d8de48213092411e8db2820f08ec77040ed923623aa068c6292045008e3149004803f19440708d06803310046d240119472004410b8a40802303b406882170d321a440f68011003207ac00f82e10046264c5f58df713b6125c401871304fa195431d8c550cf617cc04e402381a2085c011401f81a2085c00f80238046200a00fc0d1003e26e408389e308823efc4bb410781a226e434f86990d221a8c3cd81072a4a25dc57480df1445041e4dc876113bd03d616b916c81db034410b8803004650444d140d1887a258406881bd130d034610b86910d3e03441718753083641446968737136103460e5841b0d3e1a6434886a315d2034406f8d0520a103460f681ef03d610fc3ff89bd0c52192c33395c7120224144cf84e9106a0b9c4c889bf00fa040405d82b50e5a4b3a051c5430bc216ea03dc423202501ce8eb958480af190c3f6404b8bce4532024c6ff011612ba01dc203208900b61bc837307c900ae0f58027050e28dc95f8230800b00ac78680051e6e00b424b849b09523c6c7938d9d007621744fb83e68077001479b802b1e1a00b42548d9d1e4e126c78d803b13ee3b5a01dc03b1dfa00b424b802b1e1a001479b849b1e3603442548d9d00de1294798885d1dd6476c72a909d10be323c96383dc8077001479b802b1e1a00b42548d9d094a168c798402d9e4e00ac786802d000a3cdc357804b1e361b6c83080491b3a012c78d805d005a00ac786803100ae023c0c080051e6e40dc36d803b09be1abc69a95e519e618b43839179122e239427390e71dfa4fa42c785390c9a21e440d859d028257840a281471dd60954939866d15b219d45b14057800a3cdc0258f1b0db600ac786802d24b1012e0158f0d00923674018802d0076001479b84b91e62012c36a86dd0dae26dc7758f3d1dfa0b4403d82311a62065483e9083049a3ce49dd8ed7280638b402b9309104e20ac83790b5123a33cc68487390cf9012e0158f0d005a001479b86af243e00ec25c8f31000a3cdc016802b1e1a01246ce803120be3cfc0258e2d00ea01cc0518e05263e06040ca818b03223bf47498e55066e41b47758d5b056e03c400687ba814701246ce80051e6e4854890909b1dd501ce0158f0d005a001492c8f36809700ec25c8f31000a3cdc016802b1e1a01246ce803120be3cfc357804b2bca153c8c580491b3a00b40028f3700563c3402b916b1caa03e49848e05030206540c580471dfa4604749404b805a001479b802b1e1a1abc8304049800a3cdc0158f0d005a00ec79384d3097a3cc486f8f1a805b00b479c804900963672024c0491dd608dc0028f371a66092c1248efd01ea3b5a025c03b000a458479b4049800a3cdc121823d1b3a420476b402d8076) (q (ReplayFast.packedGroup 6 0x3162398c40b0e6121e6478913b1225213634a83048e0b1c144268c8090cf1e746634855902221e23cfd00510aa328238ac6290cce41ac43447058f3e320438a84190e0a03dc6018cd118620fd432e925d196a5124a4b8761016a18dca259023198a1cb4a51470581ea106492e865d0fb6035ca49947905ce10fc382807d170220fe4df88730d051c1607f8835120a1c1214ec29d054a0f923cfc79f19a230146528629107e207c59b483f8186531441c479f8f3e20fc38acb390e2a334a41fc41901ea524c32e94790a623b7c21f8ef1107e0b9c433823904823b4478f88738d8a15fa433cbeb16dd20fe3ab883f1e412106a8786958d2a1a6c3b79432907f1cd439b8ba68f3f2fac63640f599b203d45604707818620e21f3c8a320322ce42068b39287632e207ac7db07ce210422380f5107d050e3cf893710e503d607a814310ce223c3b5828107de10c4452884b09d2458ca20902b259e18dc05d81130f221cb4446942f00321c1c30f820924a2086a433c655139a0b8412d888f0e0f1d341f784290862229442586372ade223405d84010e0d050e0bc84292872219c7408c5b02862ce207ac0f50812316c14081bd003218dca6c8c3281eb06f414080f5003218dc446c99d186503d631b842905c20ef407a93630e5a507c0de84250c760a04a199451133a30cc2008cfd28a652ac4f986f90406081a41fc841107e2234447c40d167122361f784311146229480c84e9111a4dfc64c943b163d223665b943b166d20fe1f38841037a0a0431b94d9085a102441f8433114a212ca738c210032311a41fc867206a30ca216c297194d0f9e1f3880510810f9e41f8841088e301c47588a51096545421683e7198d10b647588a51096510408986372ade02ec4548835081653fc3c893630e5a10a42168827a85e0bba216c40b133a209c60e80e328310e062168380911310b4af54729885a1ca2090c42d0241202e216880a801310b40044815885a205243cc42d11351a1e216868690e710b44444811885a2042280c42d0a01219e1ca8c5a90c310342058af290832104640484d85c61f6a420c7ff088d13ee39a84fa907f335c41ecbeb194d20ee5f58c4687cf14b42f683e69073402c8b1482989b21bdc8a948198d7e18ba3c2c6791e051e063b080e310311df631b932e888f111c669473188122f62243c761090d111e3988447037a33643be8a99157e5044535865d084e463456a878114f2206c5588a830046240448588f32b251e0631483ef0f0a0d3a3bec73119b218a422381bd0cba109c8c6925d15aa035c3c088290efa206ca6c883918491df63be883980462404482890b109620d445680ff0866063c801482998fe31c4a088023173e240442593c5182e206ea55903502f51e06398844719b2206c41487810efa4ea45c5481b98fe504440d8b9e90570824a194829a4ba4634213865d0c5206f4a2480b32886006441380231202242c42588ad278a23ac5e6482797e23094205899c903749748c684270cba06f4a248c710166510c011890110964f1400c8c168faf2aec4cc473199a633643eb873115811e163248ab08e630b8c3be864900464e9c4808bbf2b1e212c5f5840f06be480c8b1944110361cb45db87910176044c39887852631207632495c69037504ca338ba6902f32e49d48bc08faf33643eb8ac09013139405d94a28fb72f04a088cd68faf32e40118901109613a48b193052882519c81592cf0176044c3c8872d0fae2fec3c48be88faf008c48084e9259e1cb442591630176519c98287d70ec2335a3ebc0e3004623fc83b86490a52139466394a3194d1e6e42584e922c6510481592cf0176044c3cbc7910e5a1e2698c94a30f0b117c2fe957e8f031df432489b501c6008c5df88ff17d61d8420790770e5a14a427287308efb32dca088bac8e4b514c392473b8046038c47f887f05811cc65d68ba7004624044259163260a02eca518bb6888f111c66945c191464064a1d8cb4888f336459c84470c5254f465c44479902334c2e08b3905c6192c66c844719b20b9439d8cd68b83336459c87310c9618a422083fb0cce23fc4809019109613a449181c7265e40ac5ec81130b822f323aac2fb26a91cee32586292b8e199c5a58bad120a021c9ee4731888229e238ac441180d1c160118cb8888f29acae38abe888b10040fe82fb26a1039e20980e72b890d76446887f0812084c1ae44378dee1c12216ca1b085a10dc22284470e29078614681e08e2b497406b908c8e0f08149ef443793121c1c21b87d9148510de216862b0c9610da383c7070e2a10b431595c8886f10dc4af47238d9a11b238ac3ed0e0f1ff44f54705a106020c381c07521651c0621087cd0ff115262a492508d4f102c14b46a3812a40e404880268d3f16547d846998c4e4012349d0b30a0601d405a821701e11a461c68f408b831e4483a41ed86263bca0f0c6590a86109c0f6943303c253b42e085e326591a1621387d31301149606b8524885b28d43ff842c8d030d6c8a8467d89da0632216c42d13d518be110871089f349749968978895b18ec13e867a866313a44259441066240aa051c653014511260f5802708d61612221c7ad209910b622484ad085a275c213865709f24eec4fa8a1b12d228bc3268442885b12b431788a907da10b2317d25d01ae13e441a89f52832) (ReplayFast.packedGroup 6 0x55bc80180bd017e044c401904d0e9e25f40af8cb3022e060405d84010cd2170c2e780ff142e01f42e081b7046e0cd49ef497d918e19a24bbc3292231258621889478812102c5ee48958cbe49742988c0b294e444c82b8dfb026e030c7258c97023a2a8a3e5d04d0f561e94118478788460a040de840124ba2514a5580eb01d2085c01d80cb056a1d3c4014607921622b44828835080210cc07e838b017653ca127c643049d154e4e6828c819f25843038553019e1e1c31583f3200a240442595970392044c6c389728f0f033c63a46078aa6033c63a862b200a2404425897c8aa7033c60d42618c56192488380c309ce07141e385531c2d033e4b080cf0c564f6413086070f0e4014480884b29ce400c0898d8716491e1e9ec8b2c8c0f18ac9ec8b2d200a24044258ff7166509869ec8b008463086c00840cf8c56033c802890b115a240442594e7046225842f190030226361c61188d90c0e312a118c62b019e4014480884b121622b44b082611fee4f1446c89810bd618ac802890b115a2364480884b1fee4f144c0815f11fe41dc324865b24ba035c1188c5684c318ac06790051202212c0de8919080a539c1f6865f185e308ca3d874f209a2a1c61b84870f0e2f42118c7d3218e25dc2de40cf8cb606f44b0925d123210144a385430bc6181c3208623131602d40af8e3922961bdc24582310f9603c40f5889505024f0423284b7019e06dc15a82610771251e61593bb1966251c62947878f0e25124c5d25d0cb6150c0de8623016a181c213918d289205a49c19313128926263e9838493073354b0a8d8693034eec54749778eba11dc295496192c226044c18976930f15d49ca49838c9618ac33388ff203231d46348c1b1942489c6208a07153925de4c08977162926069ec89771232197c4b086410a8614cc69286590c46260478e85e516020e0c52a498187da18ac32085430b862cb458090051202212c8839003265e044c2c2865914aa2c9411884ef08d622748b7496192ee24644b095390cd224044258c1b12fb3fdc63d49618c564f6432f8533080a25f43348f1d120217fc42594e72ade02ec4c0874f209a146c97e901523120ad4813896093032c747fb8afc92fb197c29984052a7e25f43a78643209a24bc480884b2ade02ec9ca851d25fa4054277800b01de25824bec92f1202212ca738b1d0b9e2c6244fc89f168925ee06f8be092f31874ab045db82be196c2ed914a92ef197c29990572776244a03dc28100f525ce0618c6e92e33c3c78f849b09463c040228d9092d3119426f49418cbe25024b1c96312d2126c7ff49699e2612a46c749639dfe3c142518d8c92c33d3c04a93de92bf06fc5b84951808a013c0d9494787d23fdc1c68cbc91c7238c0648026928b0a048d949418a6a3c7249ec64b2a7524e66ea8dd90ee2375a489c37307763bc21b9c91306e6310249bd0051659248e58a864b0cce23fc80c8922925f40443334923a19a2f92489c3731225246e0b9816b004d246632f8802922f2fe40708afa92272a4c1cd8c1292230e54629490fa28a1d32486cc1b190e1e7463d49078c224b0a47ec3df27c51d3617d83888e8f1d343a3818c91c7238c01348fb8e9a1184a6b48f9a85a19a222ec42308b90f7608f83dc91eb19a49ce810091cb11a4ad248e3946e4662244c489031923661f489b2913b058c44e48cf82c616e403781b2918f32cc2e88ab4918b0c0480948c38c4a189c65148bf87b62b5451b48b58cb6108c3bb813f02d2085a459d35f2716146244fcb330f3a2c0244ec159004d226e51b83e4912f4d048b74893806e22363fe80f4806f03d43fd8036902f03846dc429f86020a7a14ac87b07d2102c13c829529d100de66988171902223401b88930c560a0407a8405084a06f41f288970e9e41343c3884b1202401465c47878f0e18ac140956f200602ec08982b505c21b3c19489e50f6e4e54a6b85f11a5d225e3158897200a326414b89750812035c9da8c4e912f240442594e7194d223e36782b48b830004394403799a63204449803724ba035c9b48bc0806f00dc4478c7d166a515420685c0911f00dc4498c80806f223c07a81bd0502108c809865d24ba46340ef810d1036085c0bd951905ae00da44ac74b0e8a0632449d3d91671223e669888d99ae3204603848719711eee3dd8e448f171924071876126a50dd61ba878b1a35219e10982c090c30fcc0e4483da00a20ee46a94e681eb03d466c47db8c7619c431147058cf2146a348c06b02fd10b602281ba87cf1cb4a6b42bf8be6154207ac7050ffe1c1407a83e7111a4d3464082bf0812316a15fd34d04aa10b431b83ef24ba035c2128655201e10c445488350d220afc07f469187de10c4452884b22c602ec31b93630e5a4d342f7867929be1a4428d805113e50afe03e93630e5a53fc3c8934d0caa12b42a8808b09f2258c23586912a960afc5a5442d90761024216473187f618dc39a88cf26fd1c1e07187068d2330cc663869118b50f9e38280f51902335c1f7873110c20f9a398c655107a18dc31d83ef269a109c92e873101ae10c49b194ff114a22a4396884b106a24b40e394972892044c05a851d0a5a03fc27c8c070f22219c41387da90cf219c65c85ef1ff612b425184ab1e211c1640184290e09219e4338c32911b320444783ef07cf0f9c218483b9076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6620f8358926f00ec449492f883a531a444c6e7111123ee374924e82eb10240ba48e5848e432a46ac247266522ce25389ee874b091c1d2489b872a312a3c6c40b081a2be237ac73529d51b4e3248b2c850b0a0c14284f2868f0d1c39693ee89e331d44da8ba2851713c414545ff80760bb22a9c237107d05ae32c90c70fa605aa29ac53513c1122637785b686df10fc3a2436d99fe0dbc1b685bc88eb011423a4439aa1e226a20dc0df01c22fda116c48917ee038457c4173a62a364206dc41521b1027606d80d9102100ee01d82e3013905ae16e8384813b00ec0b593e501e602742ff88d50cbe14c42f589450ffa106c9f2843f0c5624dc49788ff1202406442586590bd620fc3c68093012e044caa888e282d717fc04e88d50076197c21f843911ca05ac079921d0cb62b549dd822d107d05ae2988439087e265c2a986590fa6431c36991550e121bd400581730ede05ac971868b09a225aa369c7d30cb220fc1c2817312c1154e2988439087e1964459883f0da612f426a91590aa60a9c09248e58bfe197c298803b0872235447280f3037a196ca2480b518ba1b84334890110961ff447d496b841a450a4b0c4d52a460492369c4d309a21a0a1bccef31dc21b4c11f8378928b33fca6a853d82ca14f247dca5f170e4c145be45538b7a16e447d85528dc3297c2e88b7c8bff027424b88d5007617fc079865b08324f9490e813f27764e1c21f883f0b1e36447788edf0dc23c742d485ab1e1e00141a9917e8dc3065452f45ff91aa00ec2ff89448c1f183c8be45ff887e3bc437085ff0cb2431c28c943f0f9e15cc99387448bff1c242ff46e19e9e364415386e0928b235401d88e5932e18ac47249418cb2431a491c4e109b61b0c87845ff8e8a4c942b9cedf2a423bc22b7c6c3239505ae67f94d502d616f2129d4d72b49027646a803b0cbe10fc21c87190a663bc478f894101e6302c32d93e515aa04fc9dd809d270e364476f89231e3a094c2ff85a90b5615bc2b98f0f000a20bc87e8e4a9283197c01d853311aa1c6478f843f132e25144a08f1f1de21d1412395d71da1251621f8ef11b22092c4a0c7fd126f25bc47249238496269a472cb55103e2b6246ac2e7007523062a188950f96027a05cc2830171225602280410b091f2e035806f26ad1e3631581c728820f045a2943b219a2fe23a5c85d26820e12122ced1048a36dc11d8f60848b0914ad64125824a1d2c12095168e973b5411c8ee28b4b3b442d2824704723dda2d2cf97047a3d82129c4190cb606f409f8253016a16923a2cf1f1de2090476f419382fa35b46c581931b251cae34492768dcb3bc46c8823f1dbd1b861228ed08abb47e4797855d1e051b4e79482411dc1161e3148627155d14d63c683e48913038c06f8b2c890b31ac4bf8c14819f12ac2528dbe816305a4182403b807602c4067865f10061f2ca1e84890e96178c29a8d2486c7196c0af845c807719640588281056e00ec06784010b1e197c40187cb0a62161c24b8d25128a1d2c79086d31b4a170c2f586691202241442588350dca24dc1b18bc301023c8c2d385ab051a1c7c7878e870e56019437084850c262304abe892506521da415a80bb1bd50d8e20082050f560b849ef83bd06c60d12372c4250cb2497409f85ab05ae0202369c62b0da615e45058c75125e2c5448080e1127a212c1e08411220e30ea369d5351e39161e32f803b0a6654e440186590162033c44a89411a4a3c043a58f210b0e2f0c0408f2320b2169c78f8f0f0ee2126c6334587840a1eac17087190da5160e4e188d5260913164b590048973190451240b18162415c01d844b8c56248a06ec0f311ca3882058c65f0cb2200c06780dd0a861eb4a1e8641209a1d1424485e30a6a349431184f30162003400a80b50895037632f88030076033c2c795350b0e13d43a7904d0f56160c07988e50aa6388c00285ff1c42125c26984b9098a13446b28e1f1c3a389402e86e5006203722c3c03b2a6a197c067866911fe240480c884b0b0e24dc8668be317be280c53a4937962229245018b0c8b0f06f42c385311e392396472897b161d239607080e315e1209e26c804509c11fa6200903c8fcb0d0ca048e268e9719643a2874b17860a3404045c18b56490a2d0c611282905ae0b9816b11c5161e32c8803084e49748c694972892529c60585a1016a04dc31187e90fca209a2c1c6592776170492e44898a86200c3d6943d0c8219643a2874b0b06161c14691870b6e1524244489588da1b344c647a1825634ba2a9c7ef0aa51e1e3d788e48c0f150c2db807922dd00ee01d80cf0c0e110c48c46078076150c2a780cf060e0a3c32f89190fba1eb4a1e86410e8a1d2c32c828d000a14c46928f250c461dec0588dfb05523b4401a87a0866b4f2404d934080770cd432f80cf00761f2c401403b80764f6430389011096539c59246078c5624ba19ac03b27b20fb419a862b1156235c01d93d9126d0cd634b8af880770cd431590051202212c8018787019e044c32f8281037a100492e894501ae03ac074803b0c0e200a3c3c3ed0c560cd4802890b115a4eec4b043358cbe0cd41f680cf24ba1e1c06b911d19390cd61f693bb066a242c45684310812102c5ea45c1884e06f4200918d15aa25dc0724335a7760fb44b0865f24ba035c06788950c562294454884b106a) (ReplayFast.packedGroup 6 0x1ad4801956f17ba044c05d8175285e2d524edd3b7171d275e2e293aa8b9f275c40245039776173c5d243358a8617940af8503066a452a4ebc9370c8e275620589c09397504c5d949c9a76e2ed24e1d3b717950dde1bb918c938318ac6e649bd8c56203a2eac5d50cd1112631f8448937746ac344905a9373090c71749b7881a26ce31b95a09357146c86b84690cf926860678dd2933b0f4c926498d801e002c0bf496185a24fd211fc961047e09041258db2847f3e1411f8de4819f033c3c549619f4a36ec1218f6692ab3754aa7849f1b9524be027847087b7002c09a437f87b60f7c1d7837e866f06e419b81b28edf25042bc8a0727724c1c3b747f7860204a49ae43a7874e0becab4871327e61bb43fb48c5a8e20b7a450c7ef2aee086a3a4c643125e0ea445081d72af91d0e2fe8e88852b190c1d582fb03ae55f443e88a1125d075e21287ab03ad0a2627780268387212cac681c30c0a0a52118c2890e861d24118828d0f4a1522144c6432afa507c12787ab0eda00420ebc7a5118a086c86982890452075a1f0c5070c861dac3b687ef043606442a2910f0fea015c2c583e10a212146214885091f7193c3288cb4918b1fbc144820890a3214461a48a18e861d24104489b8e92093a43dc5c7140121a6273881487270ed47fe435d86ba0e4c45190ec90a353e45c141e9824e04b401341e783ce07a444c483b8406009a40ac64d272113ee1f784fb11424dfa2b1c79d0ac51ce61fd903a8c6b0e4c54940c78c6a1ce4063938126864dca35dc6bb15891f4610487f88e53045c394478b9f6a3f7c2538dd48ecb0efc4bd83bc8ec70a0420e88c48e4f37044fe8dbc8deb138c37784da8d771fec56287ff159a2a745568ac907de4dfc4aa885129cd18ce31986f488fb0d0423e80ad08ce329c2e586bb18de0e540ee46bb9876226c35d43418ffa02b4656865f08ce111c056847d0682312c3148487121622b46868c6e868302b465680ad08fa0d0432f8467088e1c9c3158487120213a48158791259e1cb442594410226458c05d8763285e401a3b1c5cb0c56121c48183a312fa2dca393c62b090e2404274884b0b96191c62693ad22c65104967902b173202ec089872d0f220b8ca178bd316b2021ca6180e318891aee0ee8c3a85771aec15d46878c5253aa23ec0ad08ce11f41a08ca723ea2404485884b115a1a1c801951502260d2c3b183a9281e2dca343c7fd18dd11f60568cad06821a1c3158467015a329c24389011096458c35a900688f711ec23e88548d6b0bec10284010fa11a1e3158467015a1a1c653848711fe4064637958716491a1e31580ad08ce329c243890106820d2c35a43418c56119c0568687194d0a8ea1e87ad0e4e0d04151909e8c8319043d6887c8ec7312c4ce8ca28a7f14fc42446b587fa32b423f8c4a8d0f2634243454187d643b20ccc39b033114fe470903e8a6f05b422e44878c8e502a1e4c3a923810f162438b2c815b189c23380ad078a0f22242c5311a490f262148036878f100458243c58c8e172c41d8664815b02b41e0c65f01a63122142c65d084e523a056c627126e191c2e5866311fe240405683c50cbe0f0483b884b0a62197421381bd08ce197c8c68ad51e3a349c2fc8641050a26ac4894285a4ba035c8c6865d084e06f42338285090a40d41bbc11928910a1649b86470cba109c0de862709ce4d4c943875d0a6e50cc3118377050a404a1e2c0ad123104661418019288502b63fe82e30159040640d918c815b0f2449b8869078e172c32384e70c4e4a1c2a0853f078a198c480884b28ce303c31385cb0c8e198c48088cd0186385c9de86b51096071408c946709ce241441a88ff20ee242c3c5923501c628f43b18765020202b4343807f102921a631389370b96191c33189011096441a1e4c627126e172c32386631202212ca338cc287830f0458a86270792172c32386631202212c4ca943087831ff41e043c988ce224a1e0c9610eae189c23380f50b96191c331890109d2197c29883c110d21b2c79043c18c4e172c3238663120213a443d88ff203250c489583c9078223ec9c289a092c31ff44b049958782441a4b0c9370cbe14c44d98e2105c6124c4b080e301c226524b0c6270b96191c331890109d2212c47f901912c25294a338bf893670b8c07949b1829e2e5a4d5d443103651224d3cf6104863e5a487c07d107d089617d8421075208923e8c4e910964372102c1fd08022c14141842105f606f4a678205040608240b69433121e42ca112d2b303ae1f4411290d2934b0a1c4bd49a385c22d8a1a1c3df07aa0d0a4d0d5d31769267e3de892e92fb051c4be499d8f5a11524cacbeb15f5264e20994309323021c47c498d9202212c4c6497d810e0e5c0cd446792fa00ec64e864908cd26369978c2288cf4e9c5d542998e720a6204cc46701321c3c26f469992021a6214cc3eb203e0f2414c498ba70229ba4c0d38114e125f632f803b12f91cf6575873d168525f60698531018637ea4bdc41d21fd0c5e18b839d227d25de4af802685334e04063829892d7351cb0445d194e217445dd4869968621a457549619656143c59748fb998221a45d846cb8e6a1ce4577435d87260d7227dc63309f5062e365818a9113018c444406580ca23ea1b6c36d29a9251619c951a91fb100447e445988521162265c4150995)) (q (ReplayFast.packedGroup 6 0x212c23e85cb10d62d04967944122c640ac396811301761e4498c942f08a6117c56c808d163521ae3148487120213a45a0960915d9201621f8e8088ff0ff42ff8629090e240423f858f0cbe17e42e581792b822c0c0a38e888fc358245a045ff8ffa2d12257c1fd02fa01fc1768805095e17fc52a93bf159917fe5248a9f01ce2a5a257c4af0c56121c48588ad0bfd12be2e5847d0c56264c2438b171626240448295c107f6212c27488c91622071c0e487e10fbe044c05d872d0f2250bc98c8ad108a6117c585808d811a1bfc257484d9492053c544480580fe05f4426886b27b22014526486b8c5629242628a96909b0bb40fe858f02fa01fc32f85cb08fa110c82681750f22213442dc62b1325213631584871202242c42588db115a2134a07951515a52136a608b108b3b1674529481588fa4f2c55248018042298a3cdc47d15811e2623e8aa683fb224c0fe882102f91dce3b98bca8eeb2b2c42d8ab68ee7338442d8cc28657361c1958cd48e8325ac5a04729902a2bba370c6e115dd07f60fe807f0e511cee526881d14ad1ca601d87fd0e3b2bb45a094110dc34ea459746b5a02226f2342c47d149d17fe205949a8b3b291c4788a56888f11f454c42258716564a0fec5ff006d05f65e880ad815a05f40fe807f15f20ecc1fe8225171e24dc32586290cce23fc480901926aa053c17d8bdc844b03045fb80e1107107f6394817c83eb07a40dd417d80fe2be43258be50c5610346e640ad97a201fc05683fd0ffa2be46068c0f0c96571c3148667171e23fc48089372032212c274814f288240ac5ee81130f22370a056c65f10060bbc03f82ed126e02b401d865f02ea11f453f41758fba07f411b828f09ea110c3a785f91e563b4c35b81f510c624843a0871d0e3e093c1128f2d0de605e43f78cfb1e2102b62e58a7e80ff05d403f80ad17a22f9420c93e511260ecca49817d05ce51e4323862b24ba035c32e94c300fa20fc5aa417da4ba035c9b48b8e815b01fc5e8817d00fe29fc056865f0ffa167422385cb0dc21ca431484871202240c42584e90746570435a916328824b3c81580bb02261cb43c8942f0f121a12394c7fd181d1b8632f84470b96191c6078629090e57049d689010f362e22342cbd712fa2d422cec03b171e4ea45fb417d80fe05d45f2407f8b3a05f403f81751836198e1ff9493231a0554213865d15aa49740de828518160f9421c884c8cc30b043ba87730a5602fc355824312b1113e31594c5129d05f603f8a870b3a01fc22789370ffa47d448084e9109630e449b85cb08fa191c0be458388f61d84295417d8c52197c615868522c64b3c2c1817d01761cb44f9459d80fe30ac4da8b9289e32e4c9d48c2a889f01fc0ba8c1a844711e47e340a9886e4984a19407f80fe415c227822329260ecc3fe82e70151084e39687e88153224c92e80d728f2109c32e94490152191c0c0821309e2170c814807d0c56530a278c6470c56199427888ff20ee23e403e9029107e17c45bb886b16d5084e2ce85c518ae2df46678cb3199a084c39d459d8c56191c33288ff120241dc42584f111f24e7c03e8001017e20fc5c38b7716fa266ca20876125ca1ca2278ccbf170a243c4ea4223889e05d403f8223123250f46428c750e5a18ac3b0959e8447415ca998c8520ae00dc32384010302088c63a8c4101c61d84932866111f24e7c8b388ff110a24c405f907705821dd4468852a889f01fc82b84f111260bac11b918d0282497406b87fd0302113ca6584f90b3a17249b48ba48b3b532c32f85330c8e4eb47878bb308f22e92227c44f0b8a33346678bbb0f0232ca227c62b0c8e4eb43708663273e23e45d98bbb1792480c47f8905017e000429c876120ee2384496859d0eea4b944004223837a0bec1d5815d089e36948cf90b30166245411180f089e305d4278486b8ec24b922c6c629081e199c39689010b1a535a370d36917951a86100955687cf458c96780bb07cd0ec6564941114e10dde4fd89c286bf4edc9828bba823325ac631407f8232197421381bd00fe00ec1bb417d82fa234c350417d81c614a203fc65d084e06f43fe925d231a0a14a2494a71816132c05a944308ce317409b89f524ba035c213865d15aa46341af89ef0ba223e4334899100fe022447f89050dc221fc49683b102fa16ac2d49433000a1d748b382c10eea1aac49f886b1ddd27d655a89b514e12026404852893e71394a5149ef902a26d4463435f97920d7c4da8cc086bf2f241af89b519611b8637086691202212c4f68b4f136a27224f6c96b1699262e4c58aaa8233197421381bd231a5124176803b023127ae2e58a9c93c74ae44df473b8ec21cea4efcc810b9231a2433c76110cd234610995e28cc3235c46890170cc12756071942d0d41261e274884b07f6458ca2087e10176044c39691e8902b27ec9db41e188d611a40f048058c922752342cc2b0ec230da2c1cc2b0b0630ba056c0ad17d9173e40e8a6086af109c1ab89410d0a1f4c0b8874d075245122c1c6490b050a0e14191988abf17c44c341758b9e2f442e78175100a24dc3238bf70c56401447f89011096236ca73956f17da02ec321904d0e9e1e443d68bff0b8a14e42af84530a3e139440a83cb1381276ea5390b282eb173c6078bf700462404485884b115a276c274920d0f221a1c396884b0c52) (ReplayFast.packedGroup 6 0xbfc3d5821b28660dd46cf82f103e209d2151c10102ea07fc12a41b785f60b620bac02905e1014e92e80eb01d207a411880d305e20ed419a85eb02ea45dc0294179850e07a20bad2bb06c504de2f58097036d00a608093e50846224c1fe82e5037a0adc32e82550ffa49748c680d705ae0b241678141110a50cc3de87250dda1b54014864702020ecc0c0865f026e14c43158ef112e23b7c80694c2826f04041d9862b020204b43238667026e23fc48083fb11c213a43ef91e70f22261c1a282a3008620fa09bc6470c56199c480884b138504665ce93a918a50406183808d0232197c0ba8101090a40d2080c137023224dc08081790c8e18ac19588ff2032213452a833d138105d608c803b060e02340bc8175206a046432f880306de110caa48d2882eb04640bc865f02020c1c09b89370076200c1b784432a9205d41de8ef30c562ad49d0901d2a7a213209bc119060e023423e89370b9600ec32f8137206a0b8c694836f9006110c2fc41378cbe04dc401817982320c1c171808c826f0464183808d084a52ac23e84010502040432f87fd08861d3c11887e92a5a05e42fc81371a520b843b28e4286bf2bb40ebd3a9165904660eb811908fa161c080835f06562404274884b13162604265435f88fa119c3428aa714d62b0c32587148657191c33341d78ffa04641af847d060e023422386470656075c1c5836f086622ac46b84ae83af1eb417d841d080619040eb84552812087c1e486a103820f8c012801305bd0cae08c87fd088e191c23e862b08ce0d7c0808307011a197caa485f90cca34a4480884b0656075c1c5837683af0bec20190a912f61074162955d148a1eac0eb43778c8e11f453884672a920dbc21983eb1156450446b862510290dbe23e8a9c86bf1ff408c847d08ce0404223835f14aa27acac7840d203e2ab21afc47d0c56111c3238a550cca23fc4859019115a21340a78800867b10342088a888657292c9c08a4685fb151c3d042dda3ae542437c85bc84971db43e78518830f1a24345889a82330c1c046842506be197c08c85c30496150c118865910b61e1c40182e5041615fc21f8187014a55c20c3c3fd0a861e1c42d8659084a153c18384970656335422f87a7043614643e7828d18a2345468e8d2b1a4234643e58d4b030d092e449958f03c3191c9d341198202092c183808d0cbe046440182f10e9205e4201835f0a0e1eb444988a106ee1d0c11b854f09ea125c22f8e83030e39f41328e831d163a3c74886af08ae1b5c9fc41458cbe14cc78e41198496224c323835f02020c1c046865f07fa0b943fe843f05fa046417d83a7028a0b740f08d4319ce34a42fe8cf109a6500216ec177044e01ac341414592de0b74875411982f219141b78145100a0e5c632811917390516322836f028a0cf21d8d4510ea50dbe24388ff12024064274859d029e0dba19ec6470c56199448183a3120213a4394897d08fd092e183808d084a0d7c31f854f0cbe150c118865910060b9421f83b10f0e0cf4779857f1da6092c7948247092e117c0c38f028763178c125c719014a197c2998ef10cd23c7c6c889010496212c5b593b728f90d7e463865f02020c1c046835f05ca200c11887490bf205e4744803706ef19a447f90190c8e352442693d9275a291a1afc2f10ffa19a4480884b07620d7c1bb46458c8e25bc33288ff120240642748721029e19140a28a5a8c8b192c3228b5b01c2073a393ca470e76294a390cadb0fc22b3a0ebc40303ae0f92372cb3b120117fe6e0872713fa27144e34573ac1e162a223c47d08ce1e2455f8447053229aa265ca6511e22aba1b7ca8d2752298a151c93116e9078617d83fd215234020efc47d159a2b24ae98aac820307842c78307011a197c08082e51006100c32e8423037a1ddc0ef918d01d20b2458287d683af100c15187e482034974183808d059e075c32f853108fa03ac06b81e10b1e108c0de836f02020bc21b7c43f05c623441b7857304d61b920ebc65f03c2163c183808d084606f426588030806075c3a4925d01d203ac16489990b832aec8c641d79006100c0de925d05921d948c680eb01d2100c21181bd1036075c55d817b05fa17020ebc64305f6075c43e45c1a08a5222265d18d03c2163c183808d084606f492e80e901d60b241fe899909962aea1bccfc30b2e3ac21abc65d12950b7642593b726aa2d3a0f0c1e108ce1e6a0f0c5ff111a24dc2ff8307011a236c1bc88f90e4203a407585c106ae078427c82e5014a1c6416e882f06de2db45b49411168d07862a181bd0c7e278427681e08e430c1c04680d7118e0ec44c882e512290de646d85ff126e0c1c046865f11f203a4075853306f217062f18d8710b6243a1bcc307011a0b94183808d118e24541bc85c123190b7616e872128b5245646386691202212c52f891512624edc9828b4e92632dfc5bd881d169124564e589c8921f04ac01348f9932e17fa46dc7fd0bfd0de621f82cf06f1231e2e893a9118d234e9d48a7091a34da452c488580f202a2435c287233117fe01b865f0bfe200a42dc543272517fe183808d0462119a257d3cb1559023603f81fd095e02343fe817d14aa433480c88ff090d0ec61d88acc890f191c3338629159902360fe84af02fa01fc046447f960e582456f408d90b611fc2ff8629090e2414464890109d2))) (q (q (ReplayFast.packedGroup 6 0x5144078861d046608840a2845f09be497407482a0828b02cc32e81bd023218fc0ae94511b3e056c075815501e218741198427044210dc32f8533112609540a2897113be074c62140eb81660464007918d24ba03a421b815d045e514423580ea83fb535c84241f5a946145c0f5c03f2a3905860ae8ba081d7109c32e865f01d617c4a6f85331de2416441789f081670464007865f016503c631f862309de1122059d433084e19748c6949302aa03c4a2491df060a02ca078d4330c7e09543b6876b025e11ac0c883e1286a162c3f5853312f1035606a81e10bca150c32d815f0b72176c03a80f119aa13bc0578953294503562f285430cb6057c2dc842301aa176c03a80e902c107862f285430cb6057c2dc91710dee06f462e84ed03223354ad285db0a222b1c1e8805683bb10ec33341d38c8e06de20489c0816713bc0de8777292e02cc2df94a282c307ac697411982320a8c5dd411982c204649f2816b98ea4ea45d141198c4a0fb408c807f1fee212c45289010d2e40145fb411982c2057c92e8625036e3fdc4258901200a2ecc7fb884b114a23643129175071605ac08c41b781ae4da40b1c00f1725058600788930c8e171493c93ad1202212c7fb8b92826f0ebc9c7410fa236043a04ec12d012e06ea014c0430689003e183800f03fa078418380290c560c1c007881f015900a6007807f15d9003e09b84291232040404e84b91126191c00780290d1e240442593b715d904de09b800f801e058432f82e51005058604e87ad0c960404098800f076a4b249bb834307b2080434788ff02c24064206900103a6050445080d70362095c16f41618202027425c889311fe40640a7816113b21ff41254161801e192c0b088ff0d1d0586080809d0972276480c82e502c104de01481b6813b00a40ee8aed03ba058c16281dd02c6140c04e840302024aec0fa82fb0756538c03b805302ca04dc01341f58c5607740fa41638c9618ac0b1840d101d058e0ee8163174507760148111013a077414a956516820a641188b24852b07740148111013a040416c8b09052a2d0414c8b2485b300a420486b483bb00a408881b7962a058e172800e82c326c45cf414987f6212c2749501038d036604d81b8813b03640db862b020202740ee816302c203d420b814903e907760db93d9275202741728c74836f00a41af40d9801e0b9406c4149843e1d7a06cc62b01b2192c332890b115a058401081b681b300a436993ad15d9003e080800f01b2100c0a481dd0c9618ac9d381f4858b058c5e041dd801e01f40148aed018240249db4161a7b22e8a0a4c2fb0756077206cc0d902c2044632593a681b304440a48ba301b20a6a0a4c09d022200a4080862b15c22bbc1d9814912024014573409d82c2027406c829b058a0b269d48cc2858b058404e80d90536192cae393a9197d0a8e9d48cb2853718ac0facb9d0822049c5d941638b8a2eea06cc10101b2003a04ec1610c56027408881632a6615e4080416180521c720a4c84b09d2458c81581f10f22261a04ec1610c9618ac3328901109602744e140d987660ff40fa409d82c2192c088800f036e4eb4151810107660ff4325862b0cca24049aa862b08224e6406c829b02921f643258665120213a442582b705e626bc5e483fb22c64b3c39783cf017e027413f42a382020ecc1fe864b275a04045ce81f585f6077603b92e0836f4eb45d1416180521ca4014874115d904469ec8111085200a4080862b036e10a40fa8160836f170c080956502622d140db8aed07162f6c3c8948082234f642148029022203d408081dd03eb15e480e41118c8e4f64214800f005218ac3328901121613a44568433071640743708687241a1cb43c8810105f6538c03e802911ea530c05d80d703e221ac0f4834500864a9c01394d7022107c606180c115c9003e0f88101001e0ecc1d582a31882104431581f485474f640f8424ba75230f20fac12718e907c6080800f07660e2c01481b78c5605820bac14f1881058e620879f18e9058658a917515d9049e070893c81b71ce4480400f82c2003a03bc2fb29c6014c0f4400f820205d40dd812d024e40a40dc802905e20ff406d81b7084a003c32c824b02c622e441f400f82fe003c03b89e2836f40449d38b4c81b7040417d94e300a607a406d417582c207c42e18029020205d409885e50be206c407a8719001e07d20bac2f107fa105c08081f1005205d40db8659049617ac41f88b90e320b1c0b1914303622d4c4a241b78202197c2fa82a3025a06dc26892b9137e0b3c37888b924d63d3a0dbd1430d06284c19382d128a206da151c1b1001e26348af41758b8605d20fac64712de199447f8901203213a40fa417582ea27b45c241f58e42053c5b141f182c2040417d94e3083a0bc41fe83a700a615e40f481b128d64a1459892a701b617c43d3936f0436258c5b58683212a06de854861b0101036e17d83fd16621074a98948d21a60b1434d80db05a2186c12d405383822692007d1430d0601dc0bf88b9001e4afa014c10100a646842118029037a497407481b708060bc404a82c9133106de32f8029100505d65bc93a9169d03ae0d2918c80a7040402983b502e9014e080805324ba03a407581f480a7197c01488030202497407580e903d2197421194df005206f42018053036e0a8c19f834508a2) (ReplayFast.packedGroup 6 0x212cacb8861022602eca51855f0c3a13bc0fe8d2f08d613f40938c688093008c23380370c8e0584059804882c3008c0b083e908ce00dc315832b1202242c42588ad0d2e10cc1cc94e717da0b845b9416188ce00dc323862b03ba31ba08ac0f5060e008c315811502c202cc5389175231a0b140b8837282c324dc32383e90c56211c20586671202242c42588ad08660e647fb8bff05c22df208aca9d18f602cc7fb95b7126d03d607a81a1126e191c31583e9108e199cae4878d02c2242a07ac08d022a008c32f8a9d162a02cc315864b080a24dc40f866717ca23fc48090191096053cacb88611882044c05d80f512e50586456843307320b8456c4115804604540b0803b034302cc9ec8a5482c3008c08a808d02c200dc16280b3209a1e440ec93d91665045654e8115162a31eca9981d682c3008c233803711860cac47f890b115a05841f488c32b925594461843122820f2c5928b3310d22cb20b0c8c30046119c01b832b11fe31bc58a8c7b2a6631d416c93a2824f08bc11191252165045601d80b281eb1d3c1f094a30a0e507c30c825a81cf54f4629408d9232008e01182e30ffa003c04680e701ea50445c940f5801e30a49d48b9081cf003c5ca93a9185902363fe802305c60232068c3010a6d02360468251145a03d407382c91795023604680b311a62ad2046c2e3004501269d38a7080471ff40118251009201fc04680d1126e03d4073c3dd03024f1442588531202255c2ea80e711e20e0c2e889831749039e6668983192503460118049145a01fa046c023009201fc31593c5109624048028cc2809301240be80230302023461c8629103e2c02024c049007603d45168022809303440738049103a0fe459640e78c5230345a08413024e32fa068cb450ee6303a024caed08822e3a011c02300760344024862b01ea191c03f865f07e6199c480884b09d2565c0e48ff7022602ec566840f0fbe077c3cb8abc81a3012403f83070cc6008a056d18d02aa197456a925d037a0a1460583e508721a540b04049809229fc02480ad00922b32056ca5501ce2ad2024c02301a2045401d80f50c8e18a4100817d03420fd4056865f15f22fb46068bff0cce570c48089050e5a212c4649163046202ec5f393950b92114c02482e716a9045601180d10c5200ec07a864707f60b9420786670e5a23fc480887f109613a48b181c7205602ec0898791022a18a440f8b0120ea50bc596822d1612219c56c41158c8e18a4333890109d240ac1fd884b038e458c05e80bf11fe41dc20787330e5e207c08a8795165a08b44c2858285cb11045a040d1804600ec07a80d102fa18ac1728c0101e6245c315817d0c8e199c480884b12fe2fbc056865f0462496a068c023007603d40688647067a18aca618667103e23fc4828b2f10fe41dc41a892d0ec2198407e40d190422d0a011c35f067e01fc1a0834301660fec1b1944b14d202cc5f58a650cbe299c324802301c61d8406888ff10721cb483b880886c70d04a08834381662b221a0c0b3067e01fc5398a8104f20fc49b493a7276e035c3058647109242cc561934502e22a5219fc34306be02cc19f862906810d7e0598a7d1502173c53b434381661c9a1a0c0b3098a2ad219fc77514e50cf607180df165d0446088830c866b1bc41c242f39b4616546bc8e9b04863a520bbc06b02ed0b9632389d71fed0b661e5886883db3b4c0f68e4c83b31714a864075a12e4cf403a81d8858b0404543865f0bf2552409c8abd0246393215dc5390ac50a8e0af81b285371fbc2dd42998822103462040f181e21122111c5c9044501de1d58076829318dc0a44295aa5a5242067c5c3019d0a0e32588fa84a306041a0424b837e1d8a03dc1bd00f5058e0be8bce811b0c1c046415d81920a0a056c3070159046624e825082230f7c1ba40db80720aea059c111016618ac08c80db02ba058c3258201a74a519a0b1c00f15ba25fc425869915cd05760078aef02ba2e5206dc1111756036c32581190c56058c31f8111001e092c22f85f10d1e240442584e9046208045ca42318be2117cacb8861022602ec11894350d8e07f2125c24b02222e9206dc119049618ac0b1863f016604445778ae31306117c2f880f50c8e199c2c680da8497058c05981110496046407a8aed140e0a6a125c0b302220464576944f120213a44258497001e197c29989c307f6570c8b1872d0176442c4958b92846317c4a1a8d2f0a8a1eca100c3e70e71058e0888bbb0222058c08c944b179504663fe811883af0fcc1004111822202cc0eb42018c4a048c32586e50cc907ae0b2902c83a730ac99b8cb28343263c93c4119823205aa0abc1570fed057632581dc82334f6405981d702310516a6e88a281e30704078411981662bb2075d5ff1635035609e81bf0af902ce1e080b3231a055432e842715aa4974a4987fd27ca04640de800f0cbe221406a80f10c3a03ac12a9133294626eca198435076103ae2a2861d025e11ac2c487f112a6535c0f58aa881ab463408c863f084e19740de865f0be2068406a911b292e188c2b385650a66481a06ac0b3231a068432e8427023217c49f2925d29261ff431f800f0cbe0954299846b248610d4a2891310ea615ca059c119001e197c05980d524b902ce48c82ed231a03ac0598437023218fc213865d037a05740ad81551b3e)) (q (ReplayFast.packedGroup 6 0x3cb477c81951b310fc63088616879b0f345b343eba29e012c23943e7934e36da00cc3bd00320efa1a6c34d1f250f8e21087d087c316442c98ec687a30f44a7743dd9d1a365c0c18e5087b3135c38c4397873e0e5c62043cd873e0e545b143cb881a0f1a1e4c7352942143a1e3c3ef2991015e9b2846f202a015a1e2c6130e150f0e483938c805b00b49bc4205840a551c1e343c1879a0f0c44182c287631034a429426871f1ff407382e302a208cca08804886ef061c1c7811086df2d045a2873516490c2e3658ae50e6e2c9a141c73d1645076610480e7224e08ca0b5c3a704c104de1d3826107160dbc029813701ee0ddc1f6833f0186441c353884f01ce20d410f81d9061605aa09bc05306de0fb41d881370fa603dc0b5c03700a60dbc1bb8127081a193ca7880e70862228c80c942703a2035c0a0816a826f0ec402983ed06de0e2c1e080f706ee049c10f8137081a07640a08431050652d21e0c3b100a6003c1f6836f01ce200c21888a32032049c06f82ed209a509c3b780368763524c1b7c0f706dd0e9e029839b02290e66267804508e50e0e2529067115d0dfe79485931e25003e007947e86ef003c4284375801e1aea1b4c00f06d10dbe00792aa86c7003c528435f801e29b21acc00f17190d3e0078af48687003c53d4341801e326a19fc00f19510cf600785d68657003c2ec4301801e1772172c00f0bbd0b660078c108593003c61f42c5801e2c82158c00f15fd0a6e0078a84851b003c60c428b801e2a42130c00f1589096e0078bae84a3003c657424f801e2fca119c00f19b508c60078ab2845f003c594422b801e309a104c00f1975081e1fb90d0840308041038209047a3aa42c98f90844717b42c442099ebe164c74e42079f4208f47b142019e9a3a5c7a541e381d20d6208fc16d209104060579404818b3a1caee8f0e80471f4c01140658f9e4a2a023c5e70ca61542017cd8b1d963b6413a802f1dda08dc77884c7217e078a017c6e900ba00bc11b849d008e386c06292eb116222ec64790e7105a08648ce9103011e0adc1a5858f03020194a5392051d01031611b80471c361af4374805d005e031464790e70432467415b834b093a440c2c784f500ba08dc68e80f318163bc429785310e1a134438786571de6354c45989491d02391400280131b3e02d433b8232818b127435e805d005e209442f88b1011e34240fc845b018a0a3c08f8df502023912023c49d0d7a0174017820708b643a427a8201104a217c04780f91a1207e40c08df5051e047cabc8e45008e48ba100c6e900ba0802103c6e900ba22c4100cc8f21ce086407184828203011c24e8d1f223e0ae427a8e8125d6040403288b083c73b2c77b86b703c64bd46fa947503ee217c1008efb0d861c448a386ed1df2001438f877b1461080697a8df503ee218c49086b71b1608042508ef327da40842ba84f50dd6550477c87dd2b5508068ea8d8b00ba1ba40fb885f191e086415b90e70d6e0ac41a592d5220603e40c08193089a163c70d91892449006eb01801b000905161708b768043051401041df8fde0a2c14641dd8ca2205a0e9c40d0862228c452901909d2536c0e98cc283b305944c441d7953605820e4c50d261d033e4d080cf2ae61e2a0e3c00f192106de32c829a8343003ca6d94af17e5061e0078c5e82fb139c27d41759146537464e416b883a087c09b837f091d05860078b8282a3003c5e24127801e2cf208cc64f29e1045608880f7801e03da088c00f1869040611d811881eb003c07080df17e5039e0078c08811b102c68594a480ff003c6654053801e320a024c00f19bd00ee42583f32b2e1a940904023923616ea007c0230cbe200c01d807f0092003c21294ab0202014c49b8647011a044407380f482230a042008425037a514c170865d2956190c3a78187283e1fa4103896108b9039e0db89011096539c625408d8092003c01d807f126e03d4007802302020b8421294ab00a624dc323828101ce1d3c8268187283e093c3f487a50436023406b822b11c5039e007893711fe242c80c88ad01ce053cab640e7921622b447f90192ada039c31394db1889023647f890b203222b4a12956c8077008c32f8803009201fc00782810802109404681bd28a62864a558023007604543a781870fd2086c10b811128650456007893701ea23fc480884b119a31bc63a897304c24ef49e18c7a811b01240078101004601fc21294ab00a624dc04680f58c560caa029c4010756014c03b82fb250a538c41d408d91fe40640ba8b148093023407a804909e103d603f81270e9e507c49b864701ea01249ec8b010cba18ac4e08c2b200a10244828c13106a497406b82d7022a096a093c0f5009230ac315883d18450456826874f080a0a043678c8d056903d60118049183501fe02480f5022a05f403f83c516810456024807f0046112a07ac62b0092207c0be40b38f82054442a40498092008c059839b0866229442593c4816728b449b816a809303d402480b3089e29c2024c0f5022a0124093862b011a1d3c20289370c8e0fa432f8667108e0d3c47f89011216102483b884b115a10cc1cc959710c2044c05d94a309ca13b40b089a3128d0586283925d0412035ca19875d07c214a45fb412781ea045404680490046197c54e80b30c5600ec49b874f209a191c63a86671202) (q (ReplayFast.packedGroup 6 0x26243800902c206bc0d4826707e2120431d867b0caa0582133c1610caa121c9f0800907aa47440b081a3035e4aa42978037002e18ec28684fd0036099caed937b05e2188c1eb93de84cf00240d7816107aa121c297863b0346474401b801b09fa14349f0846907c6188c13383d727be0bc21f1c4690fde187c1f187f3091e511c953448f85e210049ef43e387720bc4a0b83e2890f121c0048718890f0f5400481af23a212121eac00902c2194c0d181af035211fc24c8045090e4f84a66850d2552576403787cb0b7a576c17893df07a20bbc1ea848e893300240d78719090a124403282ee890b12147898f2908323c1224bcf0108ce3c72243c04506ed1216242845108ce3bfa242cf1108823c0a215c38d1c3d05d625e84b7098620a20a7cf290b2a3a2a004c161035e19542a887fb00fa12141c581af02c205d401b86550aa21fec1f6840d0856228c45290191096053ca6d94e71956002464f417582c20e2c023807d02ea1fec242cc6f01f631cc5f58c7681f7030c07080fb106220cc80c884b132a50ea0bac047081a557ca308174890718e49e08653255212dc1f885b889030114237863926c111fe32983f1135a0f0a211d54524760ee206fc65301be4d5a1bcc3791f510dfe0d181610cae04fc2118c0b23e50be61bf8e8a82c30be41d583ad034605840298111231a049c206950511464064a6d820885f310fc17c433d892e0cf2180c4970601116e24b845a85cb125c172403b894e00ea23ec6ff007511e6254803a88cf129401d408b811600ea042c085007511762e6803a88af128c01d4455894200ea228c49f0075112e24e803a8883126c01d4419893200ea1f0c4ab00750f662f2841886170f8418543c38bd20f0a011c6590045078e0f1916c8733017c220419584e20f62047c6c30731019632c806480bb017c220886f124a0af4371871f0ed100c60188d990942129c78b91b11e1100c66cc82370076134425d84c70e1a3cb40ca8f171e12017463c80311e76023c4128c8f21ce464c00287832132096477344478bda0fc469743db802e0f6a06fc6390ca6028c2a184ff0dee1614845800b01bd0b6629586090a4d0a2e16c828a888b174c01d44198a86181c8b7815901e10f861f08ec10b2e3fc200dc01b1441093612692a486173ae47e985951fb90226044803a8507515c01d41f18eae07c4700830b05050fae88b83ea8713187c30e85ad0b5e0e2218bc29b206a0c5a20ad3b92115104e08e8c7a8807100c067c0cf09c600ea1ffc03b0e32033a1fbc11d19990e7e1cf8b84879b18742a580b9004d0f1e85d92fd09fa3172004c9b300110e5e36490f2871b11e401d436586d2111a0adc0170016056c22e430f830e09841c8811085f303dc1dc429b85360e5c31a8a9c85370f3452f428b85160e3414d42c389c20fdc01d42c189ba20bc01d42898bfe00ea13fd269071d09f629f947a84f715942d042438a8647da0b7c1bd0caa178462e816902de216c14441e7875211120e3c7711e3d00ee0f381c70ff6324c64a803b17d632220f3c1c703ce1fec64a41e783ce2c6c645801f18d1079e3ff81c68077324c0e38c8b0ff61ffc64a8c690fb20fbc0f38be701c61d8447587810816180c81188a3114a22a45d294ff0e5a21fc41a892d0f220b0c16080fd01fe3fec13d80bb0002090c36e841316d645ec089891f285e00ec60f41e7838e09f421381bd0caa12b4038925d231a0b3c16b80810b56079c1708b6b0e3249fc3a2829d29be0d920f3c1c719261fec64a9411174907462e3811d032e51ea0a6cdb50b2a35ea0a5c4f7034d04662c98f1880671954200842700e24634225944302f652aca2440098c6e193c20683ef0fb20ec42b08431078e4d8ca7f88a3114a1cbc80c81e7109607448b1814d029602ac01980091022202c08c80e104fe13ac1e7880d0efe0c3c17c437788e2575423741f7884a4dc20d3c23d03ee0a4c43189210e7d037e80a86cd034e15ec2768470815b0ffc056845501ee0e3c21f82e306ee08dc093818701be52721ffc0ad01ee0eb43fe84151282224c1c7804908320ffc08844198466114477c43ff87fe049a20ac0f708aa02b420a83ad05c61fd43ae87fd046e03cc07a91cf0afe0e3c7128e1b0482044402482c111e622021ffc8f3177102b6a4982e301ee10641ff80ac88ab0b9c0b044518ec208221e4c6370791034607480d0889f1fbc2b8821a889b30dc670879d199901c68c6807124b90fce1f983ed051903d607a812687d3060408d87ba83870fa406081c288230adc1c7430381d2200c068c28100f610143a7904d06060344a0f84110196223c3db444b883e2c1409f8167117d11262248b86873b0444130839d02c111265be879d16ad111e09c875b0236394a221c40911b20e3417a958b1146181444c443b88761832220c6e3242510ee34e804f09fd10e608d8c36886f2eaca088cac805f00bc77741718dae1b6c36e8f72816305c405842d9872a0e6c16c43838ab20e0a21ac8a5109601fe7fb807e882f0fb4209ce0b0d2d104628387a30901103e1d48876868f1004a7f93630f220d1a201c7130dea1c621cfc39f19090ff68e791df27f61bcc33e851c87f70fec6b58e33047638c21fdc3fb1ad208f46b343fb849226e21fcced12b0653d46d643f792aa553c25584a11f910fd615683e4832b) (ReplayFast.packedGroup 6 0x3f3a0d0cf8b1b6e11e47cb419b9dea09b46ca40f581ea2eaa0ccd34b248e4cf482a41919a52348401d80c482f73a6c6c1823b1d4105e67e78ddb08963eea0b7c5e903d505b699e828882d70bbc1dc8425010205a426d856f058505a62458083036605e48e341638ca6475c03989fe8267365c783844b1e29047eabd88c482373b44ac8803d1b7d046622b8d9081eb18cc5e540e58d1611a427940d185ca3642066cd9308a2363a062cd9506de364a058c677092e3c7a007c137001e014c0588433114a212ca7381188163014c007925d01ae25d419f400f826e014c10481dd00a603dc4018137001e049c92e80d7016220dc032c0c102a1003e007880300ca41343c88233026e03dc02980e708160fb40c08209086622a44968835114a222c451907701c61d847fd82d901fe0f040888d5f0639019609b80530866228c43f823301ee0194062840b01c61d8489a8150818b014c09b80f700ca077421988a9106a22941ac816300a603040e180fd298a0d3a032c24f04b60b24115400f82d603dc00780650cba497402980d7018a0dd4181839106bd031602980d712ea04544b680c1067e0c0c0a8406581ee003c029812702d6557c451901929b6019401b958704610196aaf88a32032536c452884b081a5184401894100ca08c411583410ed6482408d8251040e0644826825a801f05ac007925d00a64eec06b8421086625d445383a3100609848c68141022a25b40cc80bb01820a540a8833f0e9e446ca51408d82360452007c05301ee0fcc007842f1146229480c884b011a25043ae80c5287608c408a932f0c020682062c84b069e0ac41b1932f045e03d4301408d9126049c9e8808d068502c632e80d080f71174044819a80234eec82b8427037a01ec0b580f710060eec321809900220a1488d82ed080a14d204cc5331de101ee07b918d02d24eec82b925d037a0e3c21e82b701ca21040584011856e0e3c45a925d231a03dc40182d7286600442d580832a32026403d82f08153221438180a8806700cc1ba82610cba109c8c6925d0f6a031440c871b0c5e11a40668705231a4974066865d037a0ae4a4f867904f5033612982b90b11031632e826106ea1ed427c80c5019a2e6c2358484819b09841ba863b018a1ffc32e867b24ba035c3da84f9084e06f406684fd08d605d48218217006e2ad453f838d05063c441f08d8e819b197413083750f6a13e424280c584c219e413083d70cba0dd43da84f924ba4634019863b037a0314160846b0aca188c277811f1225031632e837504c21ed427c8b9b08d601c67878f0108823c7a019c071037a19741ba82610c7600cc311854702de0f5c213918d24ba154427c89a9018a11ac2bd856d04ba081417640c586ea121440c87190c5e147c1d482b91b6101c60de865d06ea098431d80330c46109c2f685670ad2159456a84f90cf2481c1be925680670dd4130863b084e18742778133006611a43d7825f0b1500ce1ba826100e205bc099803309da1d4c2778fbf084e19742f6862f019a2e6c0de918d04d205040b693191bda113c49c8f1f08ae03120b6c5750e0904ce27684ef0c3a05bc31d846b0266162c3d787a71f7e086c41585c080e318749c9861d0f0e13bc0b7863b0cba109c8c6888502da01c4095888705fa13f45cd862f058501c6038817a82df19740de85e118ba05bc42d92530d250df640c837d05810a0e7fd8761125241dc1414279818209e21ebc7ff04c10f5627e856c8723030441b42c98a82070c452428d898212fc54d427984f221e2145c28b05920e44146438798160fa20f9d4e503e50dfe1c68f8c86df119c6c6436b98ea038458a43679b1e10646c6434d801200fca5942f79f7a3f442258ddc85cb3c7c23c8f00858b0e347874267876a0022125c5e920c9088e4a2813c83e31214027842c837f21d447741a3908a0c020bac65318b9058604d8008829f155c8d288b7214a0b920a5c18506b6250a091c00b08e504661a081dd0589037e17b80df1f1e165c7d140df8b260d32069c44518f5029e2de84bd0785002621f81610346029c00491f306fe5332004c0a7044600240b081a3035e06a40758d2b1c9e3ca406980df16720be40a783870009034e0758b330ab6156479a96051e0902deb00855c814f029c0b081af034606a400480470126120c1c587fb231a02da053c00902c2068c0d781a9071600dc053801b097a1fec8c686550aa257ec05bc0b707562c545848b4506de1024afb40b78eb6227c7298b3302462c02053c1a3231a06bc0ba91c9020200240b081af014e51446cf83b90ff619542a88751016e1fbc3f980d307be48da080c1c1037e0a82069c40107ca4f1c1778101061902de06981f0814f029c1d58037001205840d181af09921fec89c912f0c72099a053c36b075606bc0d18223006e0be48e48093001205840d484d90ce219dc3f780b720c6221c05396070542477408c910d0496052c2c98ee12a3e08f456b414b9d1e37bc73f8e8302963a32125ceff1bf23b7478a814b1e2d0466a3182ee816f0eac01b8009034606bc05b889f0eb6046205bc36b06ce472405b937b05de092c17840b7834606a421182a10382188c05a80b705be404c1764223801205840d181af03521c6426184cf09aa0fc44ff8037003633248e683ab269a088c3fd8267913e046679781191d21))))) (q (q (q (ReplayFast.packedGroup 6 0x44c05d94a303fa13f422f838d1aad03a60098179030d02360aa89da8103163c054864d0c86109c32e81bd02b6049c04687e30f461ea4a0f821b031a020437c822101d203c42a394b90c4634bc18684e5071a1492078c0f1004e18742b581f4811b049c07b904d0119049e094812f04b902362c780a9286a1624299838d041e070c76840138852075a008c1350022072c0eb4011826a014c07b8135024e00440bc8013026a03dc0c0808d12b9049e0c0828b073605e415840138026004609a80f70022224c093805311be0442009d18d002205e40c08abb2886004c92e4135826a03dc08a8011030210fc0938179231a0c3c55d83e8826b1ff40088893022a0e3c87d86370091004609a812702f206040f58115060e0c3c21f801129f507ae0c083a701ee075c9dd8011296104d60c081cb01ee075c3fe8659011a04541b2820901c204d40f58533130601220f5cd251c96388462e83db214504d629894bd1c96549c87a813483b306740f941d7826e014c09381dd041104ce364847481b314e42e385a28147152c4ff409983960fbc21487dd2ab2228c80c94db040d015e2f580d8801f015c299800e80af003c0b286530bd219dc02b82150e9634fc9ab89ff008215e430e80d480af003c33b85e902ca06e40f583ab0e32281c02b85e90366194c4ff82890c3a254406a40578bd205940d981b90756281ca9490c51281003e05180570bd2179400781330356026483a800f01323c943fe8368801f0eb4007413380ae17a404c821900ae17940b28133043e07640eb421f8266015c2f480ad043217940b2821f03b32174160917308e504ce02b85e9015a08640b2813303b2087e6808275070a083c2d382c083b305e410f80f3239e0762099c0570bd204ca0ebc5e90bca05941c285a705824bf40eb42198e3205941d7802f02ae0cd438840578a7a059402b874b042b0ebc004405782ca21743e98385075e0eb44ce83c303660ffc0278a0700ae200a0abc719005e4162051c0a3140e15e43ad40a3842a17a432981650c7a1f8c3f3867b0a5e028c0ab822f0af208649dc849113fd08be02280568433152c10a85e90af2535c01f813d1a7e0ebc1a64157842a17a40b281b303d60cdc38c91d52a524ee48458288814708542f486530c7a19ec297816502ae150c05193570f461ea407887d52682063438888cf09da16040c88c5c842b281c07b875b0ffa003a04cc13701310846317802f0e31027e035809e8313022442c4179801e05e411987fd05ce0124a08815082f3003c32e949307ae03dc0bc8115073a10fc4a58387231905e6208800e81d303a4a314133815a09fa04fc639013e2aec2f088c0823f18ec916411b8dd602d638c802f0e21019e1a288fd256501762068296805f09640174055845e3c02017c6c5005e3b4413786c30d7e1b043878689046e01547cc8fb71fd63de401e92e910be323c02e84910692375c71d91b704a21fbc79c405d805e1afc02a86c30e1e09c41184055805e09bc36286c30d821c3c03391cf0fde0adc02a805d016a04ca02ecf8b1f1a09c402e40b5846e09c408f82f710be0d4c373947280ab019c8e782b70fde1b140178ed104de1b0c360870f0d121aa411b84912b36422c976811b0b1e01540c4817910da21c485a88cb03f202d47ce8ea51f3e1b9c3bd835b0f9106267b08f7d1b5a3a7c7bf818906aa4cca0bcc21504321b9c7cf83511d7d019e362802f1da209bc36186c10e1e1a24354823700ce12441a4959b25da046c2c781790422094c1288e351c7a283c70a42539ec23df46d68f7b1d3e00ec7ba91491efe1b7c1aa924084a30e646ec8f9b236e00ec7f691491fc508467b58fb9073238da0bcc86d216a07e40bc886d216a07e405a8f9d1ec236dc7cd8e351d4a00ec38f82bd11123e548a48f9e816b0c5479240678d8a09bc36186c10e1e08dc033886d216a09c408f406784de1b0c387823704e2084403380b4842309446d6406784a6019c6e58fcd00b646dc371920f05ee4b1c1a582111d69019e129806711ee4674884834b05ee51442d58d7f08963aba108c5ab28a105e6ad98f8a826709441388dac823f3b4408d817925d202d67c58f8d00bb112c6db402f805e1c3c29986c313a619e412c8ee11b1200ec76d402f8e1e00bc4e98689069214cc33c86c30062364c3c2844b1e2100c61b3803b08aa3bfa017c70f0a6619e4361802f13a638746b2803b1c4500be4e986c10e1e14cc92e822d00be02d433c826f0d8a1b0c3448237005e422c97681b900ba00c47858d9b00763cba02ecef31b1600ec77640318422097c186936d023e0dca017c70f0a661b0435f925d045a09bc10889d305c20adc02f86790d8a1b0c11b825b026600bc12f80310dc60e6443789250ff601743b380e115da1cdc5a2403180623cb212fc7ef000a44241a986e70ef61f1212dc25f04b509ee1a98004816b1c3c3ff8532815f02d4057851e84d32c246328c41003e314a12fc25f1b8e10646e8425f88aa00ec7d7425b9f823f642258de282971b9c3bd814a84a7094c7d98dbf08aa3e9a129c2530076112c7e342539b9610646e9423184623eda128cf6b08963db2127c5ad269508c67e5844b1bad08be6c8844b1e1d051e0a3807a845701c433c8484842f24bc2b680e58d12039400a908a840f330c5968bb3136e31d20e1ce6b0636) (ReplayFast.packedGroup 6 0x6d408082dd06f600ac111417181023eac35c8fda81031abc3568fae8007163c76e80811f563f4c75c8fdb00c60d442ab8301034623a4001906f08b5020636e8241015a3adc04088bc807b070c05084d5097a00242c78181035200f47a18f531eaa3d2c0a78e98807b028425e800902e200f477741bf867649ea01ec1c302d212f40be8009030206a44c4803c82e3028425e84d51e2500f62de858f0fde091c3588171015a3ea47eb81bf007a2d8446a87711fb2469c7ea41bf8a763ada0d4c1c3097a16f43e982dc82fb07d40e18187042a150c3e5889505920764050416983ea070c0b482150f964aa20b4c04502d21b44110828282d304b47678169025a00247774169811e04b4789817d011e07d40e1812d008a00242c781810d62091c0d494b31a7e06d4264830104fe23b4039891d02d21b74a8341a9848e070c096819d05ae09fc26492a9001e01b474292cb1db905f604781c3025a01140c08fd302fa39b40ce82d71d6e09fc26492a9039240540368e091fb206a47b7417d838604b40228009022652cc2648fc682d33dc472f8f43213a42dc180403980722352056c0ad0601053e45e81bf060104b6022806f096e0282083c50110da087207dc7ef273502d65998ca301f632ca00ac00d002a0282051cf9708ce3e5202bc0a308a2119c7d34007800e1bbc02b86c504ca1c4a02bc579016a001c24586ef232a070c10d8615016a001c26184b50dde0c1c2c7818100ae08dc86d82ef137e10940b481071da2366c11d8ee8820f04b46c981071da504b60968d8d1db608ec766412d8aae0cf400288e90ef624d4ae7405783ea070c10d80f7016a097c099805705de0bc41408401056a02ec5b38b8516ee2dcc0be8b8680af070c10a80070dde02d425a84c3043603dc82b857903020ed438780570b6a0c1c2c78005025a053c3d8877904e6362c6c4835304d109ce76f89330dce3bcc3e183090601053e7748efb1266366a096c7910a9255ec0c68d130ed6500c1168d651c3a053c71140b5800e00be37780b4800f04b410a81c303ea09fc10d85b701e200bc36180070726472a017c1c3025a09cc6d8802f04ce136c1ff427383ea070c13f85b7257604cc0ef81ad0542136a096c1c303ea04b413f85b9033a09cc173c4db006109ce3618282849732746618beb197d090e07881c1209d05ae0fa816a836f2c943988b2c835b07d405a81570911067e2a182c882d7061c1214133843603dc0788133036e1cac05a81ad02d6067a0d6c1c3043603dc07881b705ce085409981ad0d7e100c3ab824b055e076e17080f31e9d06de10d8215026606b40e1872d019e067414291a70386086c07880f7042a544c6518823199d06a601a835111a9042e0ce81a903ea010445a81db0216529c09e413385ea1b1c09981b704e6086c07880f7042a0bdc7ad875885fb0d4c1d042f7a10206da17ac133036e09cc8408344826706dc10d80f101ee04cc173c72b24da026c05a4133843603dc10a875b036e09cc0e18d3f01e204cc13f80b1012e026c0b1935b024a02dc5be4273843603c410a8133038600240b08273016106de0e181b302be06dc10a821b2182549c10a85151e9d06de0e181bb043603c407b80cf0d7e1cac38985f70e2106b602790c0833f070c0cf82850fde086c10a813712820ee40d689510bed06b61dc90c10bed05ae0cf81f5035a09fc1d583b50766086c30a81a9036e05aa172c1f50af5028e7d98fc708823f7a008c0a30021047e08f801082df05bc008416382c6004204fc09f002108ae1158010816302c400842d9ab4e0042053c0a700210b5e4ff80108593497c008417582ea0042125c24b00210b062238010808f011c00842bf88fe0042158d07100210a5692b801085170ddc008428988760042142c3c300210a0e1f5801084ff0fc40084279878a00420f1c1e3002109de3ed801084eb0afc00842618662004212fc5510021012e025801084b737c4008425992ce0042129d46f002109464f48010846745b400842318d3a0042117c4ff00210886aed8010843f4ff4008421ba71a004210cd139002108568a78010841f1ed40084209a27a00420fed115002107de83d801083eb194c00841f38cde00420f5c66d002107862f0801083af17bc00841cb8bda00420e1c5e90021065e2f38010830f18e400841798be600420adc655002105563fd801082a3195c00841378ffe004209ac52d002104a633d8010824f19e400841158cee0042088c673002103f6338801081ef18f400840f18c760042074c4511e3d039e0fb801081c7273c00840b38d1211ca056d0a72a0d023626f8288810343e4a83407f8402091c11c8ea0806300c46c98f1108963c0a029c197288101264f28319019d004e1c680368023004413080130ffa004c1c780ad0466054413c80488027014c214801310050196326847b0b3602cc2cc40138022098407b842907e604dc21988a51096441c19f801302f208240328409030d0196214813708662294425801300ca00dc0f0807f0229019607b81110026163c0548429026e109c32e808100ca17c4a6f853306fd02062148137086a10ca032c0130b1e02a407b8429026e10cc4548835114641dc452842707e605e40de8081011a03a4078904d00ca03f407180e681e30bd444580f70f221f8c3f3931307ca09dc18f8443079e)) (q (ReplayFast.packedGroup 6 0x4bf46d386b10b5236142d38f390b3e07d42c786fd1a5a144c6b1885d006a36cc084818510da42d40fc8307029637a48c48414814734b431680171bad0166783808900b1026e10b880680b30f8402c8fe1013618b4892850d1c7e03e4706409b87c201647f08d2d03ea0f1c7ac82490136061c2a1862309fa0394238800d0016249a04dc52110ba3e0c0e48e0d03ea163c69680f109fa188c2d685af1e723b0c1ad818510e2210c8e280f91cf238fc02780b3069101666968077002e026404d858f03c2169c2d492fd1e723af4768959110ba016435882491ef20d6c0c2886d10e242d442181f9238a054c1838e770206279a04dcd2d00ee005c04c912d1ef24494aee9149248e38ec75e8f391fd20af41ad8a7f03322a4a04cc1c303ae087c84b8689024501de1ba81d70386142200bc11103d613f403b86230b3e425c24680170a99025e26689dc812b244463a4081877e1d341de4077830e07ac6b040739a521144691403b818a00ec23c83e11e0500ee01d80c480cf0de403385910b263aca033c69f1d5900ee794803b1e09017e06683e108ae3c42010c01108ee070c0fa80f104ea00542a1889505b2018c1284015a496005400884770041005600a800984da002200ac13713ba03c40fa821b09fa070c4af8045202a4bf4047805f00c606d400a80272a06024403693b30fde04f40aa87f3024a51c45c382df16ce2ddc56c80ed16a900560e1804513ba07d4078805f00c606d409b821b09fa257c0e4901525fa4d940478011002a01cc22887ef027a019ca8f8ed31bfa3cac1498bc880e7070c03181b501e207d44af810b027a05540338ed51e6637fc1498bc917462bb404c8bca80c707d444e85b10485017e022901525fa023c007801108ee070c03e85bd033a057c1a2805f00c6393c79a855b1e51018e22881ed160230ac6d58c12802304dc82b8003012200440f7809b012a07d402b808f13ba4d9423992fd09ea03c4344821b0922072427e895f00c6095ca018f131e2e3b3c78a8df9034e3b72031c02711c621ac1764057842a150c29784fd04ed00f678987711e2d00ae7c28e41057a3fca010c1c309090046001802b0022026c0e18485026e026c9a0826d00ae00f404d8091218a0084297402d990a0a5c6554021812a07d40ce81c30b76241c9cd80d5060e02442a5802704c6095c136809b046e01f40c084910daa018caa087e3015e4ecc47182ed000a0adc039802d190a32fc5a08021179100b611b951f00ee00b40cd84671dd901de7728ee30ee23b9a039ce1b1c2641e470c4063aaf6344a02bc095038607d40da889d0b5e090c02b405f9666315c6d58cb280af026c297403d8136070c0fa85430592067444b402d80be47c2008c011000500ae13880028023070c04d81f5025209c405840038386163c0c0800902d200ac001827f00221bf4016803d001e02849c4846702c6010c02b80a3036a39cc76885b500e500f60048ef103861bf426c81f5025203dc13c8133052a05f403e858f03023c741c18e4b033a029c743814f1dbe08d405a95130eb606fc01e402d8056000c0b48f00802305a4008802d1e0900f60e18009036a0b7403b9282805b070c015800304fe07d401691d9007a16da016d1d9038607d40158003025203dc13f816902fa00242db85b91f123d4484a9073033a3da47d7834504721122008c02b000605a4008802d09863c3a01ec6c5239500b601681c3012e07d409480f70c2a09e4099829502fa002403e803d04b206d444e806301021b3c96287b9266a10944a64081816e02d2031c27901e60bac15380b8807b00f4020c13705dd00f60e1819d005a09fc01e8163012e05f4004858f0302010409e81031d163b8c77a8f2900c60d440d14041838607d4094861503d20ce41938287236500f60e1803c805b070c016803d82ca1f4c053402d8266070c26c81f5025203dc13c829504fe05f40048163005a16d47f28f970b4a3ddc75d835116c22d6439a8b64805b070c13f816303ea04a40048907033a3e5c7ef85a51eee3f9c73a83530ab22d72008c1c30056000c0b481f5025200448ec80b0805705a40e1806f0126004638c8484800705a400481c30302000c04b8041002200ac7318e611cca47642338e668057163c0158eed07063bca015c7191de900460e18009000601040da8097001e010c0b4858f030200448eb85b523b200ac016803d00e6049467c8865214a3ca42ac832a80e70c4c1c18247213a21948498ee105fa001201ec02d1e0a3c0c472827b1db500b67278e4d08ce391a015c02b1cae39742338e5a80573b3476a83831da500464e98009012e070c0f84003814212f426a80031e2606042c781c3001205a40ce8011113a05940ac81f5014204040158fa91cd20c0447490b5213a3d4401682411ed201cca84943f059e1874344824d065900b62c78fa90602239c49d81f5007a16dc7d886d9015a19fc35480810d561f1c99a820d1f5a0d4c51b840106520acc0c58f69005a0b6c1e6403da12a3da436e80ad0d5635147d6402b8302163c0e1800902d20674008816501423c443578383060223b448e92e71cbe542463086d51ce202b4a2f8771048e39bc6a28e5880233e247c78f910706398a001c1690386028426a84bd02fa00240c081b5007a4c440b8801100063bba008c1c3014212f400885bd0012) (q (ReplayFast.packedGroup 6 0x13611b812d10ba1c5c1fc40498d920a42011c19d00710016024817903ae070c02680050046046c0ab956728662632002c179024e001402a404d809205e40f984210422001409395dd016d012601181790e320014036826f0361008e093817901da00160d28004803b028c09781f50215006e6d1817b0b2a379c7c3823b1eb9001e01c8071046e001c0bc847d0e32022c6ca4007826e01c411b8039037206cc1c58113000e0ccc97980492622279499f92f1009a4d6c1dc803b011a1a2409a801b210654a415281870fda01da00dc231027a00742a58022800f00e40dc838b036601c411b801b03ea001c9ab82d70b7a187c0478c5506da46bca94832f064642a2047c113026e023c38c400780e2006c0038237007202448708c54812301c400d80390366044c0dc838b026e08dc8eb800f011f011c0aa8076800f00e40dc8237026e09fc14282d70fa60ee48eb800718a9006e01c8071026e00dc00d8c5520fe477417c82491aee363c2c98d92803700e403882370e32006c25d907f02e5006e03882370e3204dc01b80390366044c0dc838b0036472c36184db02aa04d403bc08f020501c601c809100da06c403b815503ae1d6c03881271e4901b60bc806c812300e40dc81b302aa044c1c58137011e2d9c58a8c75190e0ebc14c93472875023e21988a51096023c0ee94411689023ea208cc280ef0e2c09b83b515b22d9c0ee8b7680e304dc486889f07da074a036c12700aa02648cd80b6807301b40788005007204d410c406d826e001401c8161036a044c8c6807d00e201b4637407380ba2d02038c06d164a0f2c0aa8cac80db030c80481c4807300e423b801123a100e60028137007203f408a852f004200dc03882f9003608ac039806d001206d2038c0390a5e008409b8037000a055c00d406d89fa188c1ea937c8073001415f803902ae035201cc137000a0afc00d8036800b05e40e191d1024e00140ca8070800b070c0bc91d1026e00dc0f98127035e06ac0eb918d0302023c04b90f322d20e5c97e8e8700ee0244034806d1da200e400294510fde108402c4077a3a2023c09b80371e424bf41a28045030201dc0508ed100720014a2887ef01a2055407781c71e4503be22684931c5500e62cb8e491dde3c4c01c8f1881a31a8c81c937b0485015602a802f01a103b604c80b681ab474406a40e38d1a40c2051c1c303ea067c235810a813b04dc04e813101de03b40eb818703ea094c10d8543033e4aec25c88cf0f5e1194258802701c607040b581de813b075c07794cb013a108417d83ab2052040491b409d83ae061c0ad812901de532c09880f7205206d404e80932552028c088869081ef03bca6581d7006e04c407683070716099c0d980f7000a020c3f7909519921fcc4b482ef05e2016412a94ab29c205fa07bc1550a9e03dc016cc63190a102401640f781ee040e6378beb190d03de21983ed114a212c2749107189632b450287bf0f82102431b949926c61acc397814281df03dc08181d70262041413381b501ca01ac0f780ef01fa13f42bd826326ed041609881d70366041407b810308d6061c10c80fd02160422088c25505dd042e03183d882134cf4083c05f1b2a3ca422a8f12820b040c0eb8131020a0ed438c4105a05209c407241038262075c164827f0206274c081813103ae067c8e8822a8207075c098819f037606cc1da871902d903de29780ef830e075c10c40ed826a0b02055c543035a02aa074c5231c69030643d80c1177502b66d180ad07c205ea072c1bb008a52ca06dc0f10a3900e61aa803881ab3c3c0748f1c819b183c09440c5845a0fea05cc1c3054502660bc81c30132566c06840b79e1e046478f40b582a219d2059c38d0112363a058c05f1b2902be6b88d7308a235ba056cd811afa119c6c140ab83c2033c09a81e10075028e0c3812b110d026e2a181e1030e07d444a87cb01410216931906903f501de03b952708dd01dea93910d01de4d9408f405b806a17ea02cc2f106220bba01ac1cb03ae00d409380a51b2100d6044808b14bd00ae2308208801b3c846cb800d024e3c5422a8f2a801b00340178d9708f23cca006c00d006a016442e807701363e140f2805b014608dc0428109047e4bf409d80612b7a08bc73d8e0f091a4cf4892924726961b547628e4100563ce41ad81050156041a051c0a31a5a005c7f240a390ba3e140788d2d1fde3f9427e80a71e72028c99e88930b2a3b12051c6e71a5a163c0fa86230b5e3b141ad818510e2210c46591c505d239ec8ea8ff4813701dc0068d2d2b3642b4005956702ea13f410a4077806a00bc7e2400d9a5a3c1c31681f501360a2c006800b2116249c344846d0af60a2202cc0351b8a379436186ef00b234dc23840598d8634b4acd90ad001611cc0ba84fd1bad00d669686fd00b2371401a8de11bae01dc6f491d51aea02b407884fd014e217479c8db30146163c0fa83c70c4604242d786811b0902b6366872308e20034005862d124e0b9203bcdd71a5a01dc79c85b3014e1bdc9a5809b2116002c14540a781e213f41274077806a37846eb86fd1a5a1dec03b80f109fa21746d980a30b1e07d41e38623021216bc0a58d848147224c99e85951b0901de37e8d2d2176369c290854f10ba042406d8d750c5a07d404d4035814616a401a92f707ba01da01ac0a303c2) (ReplayFast.packedGroup 6 0x44010813705860234285850d2a1600fc27e8cf51bbe004c0ba803708ba2ad2009ccf51b9e05d4009403f811a0b0c110823727be100409c808b015e014423e8d94806b0efc8a14021824e04dc01080350022000c05b4035846e1c64015c1370041009e1fb8ac8804308dc0058021077a0efc17d813505de0bc420e8027246e0044078862106e21cb4673851d054e338a010c011026a08dc01082ef05e2009c015803f19d600d201fc0f12472086201ac237153640d44f2402b804208dc17782f1004e004409a800f0489009e20e81350022000c16882cf0452089c4e6815d0e8e0634015846101960b9c02d829f004d008611b82ef0042004416a82d102b6154a010c23700160a6c09a80031f1a08dc005829b002200840438035046e002c14d81351f3500d6005823705de0a6c0088135156a03a416782d307ce09140ad8872804304d46db4011846e010411b800b008603c4052804b002208cc008800b046e029402180f10042135c0fe4021846e002c0349523059e01240924011801608dc5fe8137001608dc0528011099a135c0248021007e48a4178800f0249008600882370016010c05284cd0a36420402d84d7006a012419282f1205e0d843a382ad024a0d14114830521510046005823700860044010805500b2146c1788747247e1bc4026405981e2485c0664055846e002c01080a500860b8c13c80608023002c11b832502ee0124052804300061364413922900aa0b8c9538011112501560018049001608dc19281770086029426c88272452118401b801121024a9412d4049846e10fc17882370016010c02a80f103fa08dc005806700b20294021804880cf549c4844059801608dc192817700aa10fc001805905aa1c243f7808080b3010c21f8037051e029427a806b0042003c1de83bf1da21074183808500b24724033406b808610fc05288272452013202ac43f00a901865e381f680ab08dc0058043014a133402a805b8c4233c414a4055877e48c41de4043826a0292010c4cf0149002e00180050016008409a804309b20b9c007826a808700140108135001608dc021804f8e2e096a021c00b046e56f2010c00b046e00844f2809d25f90086001800b000a08dc38c808d0086002401194b28017013c005823700420154267871880ab001409b82f100aa0abc13c82b080ab03c400280cc809f000c02d800b000a013c11b8923000a0b9c3618237239604dc02a405ba5b6002a027c00b004308dc09a871880170014001800b00420b0c286808c8043002c002813701e208dc01f8009004600e4035834d026a04040fe8cdd05de0bc415588e3021a42a409240118402013c010400b8006002c00480110249013e12382411e8a49bc7a14021804201fc11c8f810b263dc2010cf571eaa164c74d4011809e000c09a800509b2118400581010126209c09b8021006e002411b82ef05e20b1c16682cf11c6004476886f900c2091c02d80de80c304dc0108037000a0c2c02dc10d07ea096a027c0030016008c0048005046e006e0728484801700141618135011602c2001c00b026a000c259801781e20862001c00b002e000c09a81f721ca006c027827880a310e4564404f8df608dc002828d087e0ef491983be8037002c00b820900061d1c027801b051a10fca85404f808e41fa024c0f10095006e09a827903ed005e09b950b0016005c00d86ef0e8e12fc09a8048809b0bbc21280588037005c00581350036130415780498c1e097a00dc0170006002c09a80cf032e006a00bc237025a000c00584b501e2032c0648505002e006e83f8c54802f07d42458976802303c40c687472b7d000e11b800b000604d407886ef096a1b140c684ed0cd60acc1584003801611dc11b801100de12dc02195230006420c344800f04150046008800b026a08dc067846108c64a946a2825a802304dc005823709660bc4007c2a9054e0822005c137002200bc005885d046e3d1c0078017000a4524aee83850536049c0d04017801600bc00882371e8e00ea007c00f2696491c036400f846e00447a3802f0016003c002803a801f08dc0088f47005e002c00795dd0075003e0088237077e0c841de8f47005e002c00781910036107491b400f846e0ef442e9149001e0bba008c00b005e005c23b82370022217462a401180220292007c00f083a020200dc23705dd005e42e823723a24d2c99e81370036005c01b401b800a016a00bc0ad1b46006c2ca846707c2372200ac0a501360052005c237237608dc096885d002e1bcc024800b009a2a6c027843f01e2147442e8a9b1a82431403c9247046e0ff407d82f10596001400c404f846e04b424a885d1a82491c0fa80f10c464be413f404d8da24bf495289aa80174314005924703ea08dc096885d009a08841e38ceb25fe0184117404d8a1a431403c8237025a21746a08a9b014e499c21f93df080226741dc4017846e04b442e804d00a2350400b8da3009e4d2c99e889300360f840a6823d05e636a2027c85d046e04b46a08a9b0a1a142c27e80f103ea499c1e8843f00b24f7c1e991bf0d1205d4311847307122a6c11b804f00e2549c05c83b680e308dc3f4840105024f7c60583570189014611b86d100a2082c4e6818d0dee04dc036c23700ab039c177404d846e013402a86d125fa4a9401a825a80ab217411b812d18a9)))) (q (q (ReplayFast.packedGroup 6 0x229c42583a32882504c3be8113004e2f2461b840f041e0e7c03d400d80420004655800b24ba035c00983ed081200345648431115200b441a807d01fd00360ad840908520e547fc9209114a229c66683a304c2083c0a3803680030054214800b24ba035c0de801307da008431b8839017a02ec00b800d140a401c1ba8c4b231a109c82b8409028200dc218936329fe2294454872d0e5e1e444258835288203fc089807d000200fc007942f1846048401a8890801f312c2148b7307720d749e3894d17d9003600b800d002610a4005925d01ae20e405d80bf017a504431b801507da006ca208113003e2a4c4b28a710066003c2048abd114622949b194ff2896045c2aa81490f321e4c470872d0e5e1e445438065285e0d1c01b8203116a0bba00bc15b002610a4005925d01ae20e400a83ed0042060400b801b28824c1400788a9106a03fc46e80890306063c0238135041e3a1c01b944301822df40ea82e12891005e31b94d9107202ec8038c4b184610241ca8ff926c653fca9588a50e5a1e44043884b00922dca00ac00b037a004c2148021292618dca0880150226510420b884b10a6006c5f688a512ae03d41ba82e1062e10ca00ac00b29260fb492e80d70026005c00a80ff106620d442588a9001e510200bc15b282202d49dd9493083e06f41ba8a71006603c455e944b150e081481a810e802b004c31b8021010e0224a6c8015086e308c2078b72802b056c009863729b2504400d820f260a005a007c113282206f447584330862003c00c818f14fe0054538401982b6101c09f9411001e059c07f883309d223cc81587910716006453880250326049c6c84019803208145e84025971e2e4c014825c801f10240078b9c803f056c005925d01ae0fb40028275292600e40af912503aa00b4108807d001207c407f8255106a251c843401b8026002c92e80d7107202eca0883ed109e212c4298835114a255c07f88eb086610c4967807d0e5a00b420484070036007c5388b9d0112078c2318208803f0064007401ba23629fc06d8135011100660de8015a06a0b8422c400f88520a6c1708946801b002c92e80d7002650445d98021193a003c55a800d10962294475940f028a2fda007c021193a002c1f6949318a600b4204807d28ca10c2006c15b28222ecc31b8429156a53649828c2b19661004107808901fe54ac419838b0eaa0102005c01307da10a4010800d193a32fc59682070c6e1034a2a83cb26c6228c45281130e5a4064425916300160ec40e68037028209840038cb328f62ad2005c0bb165a32fc20d80f905c22ddc00180e3001611f478f8d95024e003c00a804323a2006a005c15b04be0824266800a801b056c00983ed08520084015801f001a2c94116863728222bb4017840904d20b8456c800300621a34380801905a21f7c012822512ad00be00983ed0056007ca088aed0c6e00341168021164a10c4a7f88a51096458c07c801982b610a41708ad90006038c00c9537005e09d400380eb1b2a47fc77a402f877a3bc40218d8a8033056c34682e10f220a0438087cd05a24a043c78025113e187c1d580188057508c5a0400d82b6004c1f684290042007c5928839282202ec05e8aed005601f4000803115b2076c09a808914aa0014003802f0a160034397803b04d210840b78211021100ee0a08637130a10a4204843129fe22943c8884b2882044ca17889f160200740908891006e00d63e08380806301f4005808a80575044576842901fe54ac4198835071623cc42584e911522c04a20902b08621004089879108124d9c134401387da330c00994231689004e0ad83ed006231942108021195a10a4a49918d27762b340a08037015200ac03e81d1199e083c1088013045500ae1f68cc3006231949dd80a9085200dca498acd0166056c21483ed006231949dd803724ba035ca498acd231a0084656820f026a00ac6678d911c9618c406c80870272389c4a794d9010a2e1c0ff8ed08063056c6618021195a102421888a3114a22a480c884b106a32845a2925d01ae03fc03e802d159a5454044820f199d00b60ad8427000a09d427c8211020d008627a802106ea04dc1258031292600b401a8c86805b13d40108375026e092c01894930e6200b201ac03518c900c60188c8700ba2d12018c4f5006225cc1e48c84806313d4039801f036d008627a824b004200c43988707181900c660786a7026e321a010c4f5049600c467080c717960b8c643805d12ea00845a24031818613d412583c928ce204c4258bc9114a00c41718c848063503c1708b84805f00c4017803a8093587ca17404582b6027c0f080570155010604a8ab4807300e40d9403f800a06ea017c4bb005d00d6204829680570474667400b826a002a010c0d70465005e5be8c2f03ce2eea009c0451735004629c863101b204742bb8c86801f00248c7400b8016001400b400b801608dc00180e305de0bc416682c7001e004c200945306e2084c0084013846e00d2008c237225233b411383bc801f1a34078800f254a1c5c15289e50a3a1884a29400b846e000c071868d05e23154952800b009e003a005c23705e2000c07182ef18aa0a9434692a5050203c4005846313ca351417f89d10c421d944bd829d05360b4c703400b801e3152001c02b046e1c6401080110006017c04580030016) (ReplayFast.packedGroup 3 0x11c12f8135041e00dc2e1841318f600444ad8e4b08a6463439682b90a35002e0008c87004231bc213815b0112060463a81bd027e050400593bb008a104c06980528017005401b40038002000c09b8c8728222e8a001c00b000204dc6438c75162a0dac00682e116ce000c46e8031106652fc42584e90532510481587cd08261e44940400d98ea2c543288be501ba04d40c4400b8002008409b8c6e8003056c214802107da004c0058001195632fc0068c63083e524c9dd80b5159200dc0a0864d001e23aca078c0d170a005412f820f0b86333415d827d133e30da00ac45d00ea0e3416281271e21003e0ad8ac9114a)) (q (ReplayFast.packedGroup 2 0x10aa006c15b04ea549c079842504220034a0187f8801b056c13a87ef00c6020c01b838d0079002e0008137190900060aa80008013055409b815b000200846378c7500162a740028275005a415c21384f904220024011803704560e340728e491e263bbc13183a51d9d002e0ad8001004231bc92e8c870016) (q (ReplayFast.packedGroup 1 0x4001813718e9000e0ad800b0ca2038400480030042000409b8a9d190e31bc002800704ea05040e7885709d24b3c0068e23029231ec00e8037267a) (ReplayFast.packedGroup 0 0x48001000604dc58a400382aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32188 : (runProg 6 (evenMask 217) (s32188,get4 s32188 0) p32188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h14 h16 h40 h60 h72 h80 h88 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3306 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z4604,Z924,Z924⟩,⟨(R u93 Z1531 93),Z5570,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2297 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3538,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u93 Z1070 93),Z4977,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1787,(R (R Z5740 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2494 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3759,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1292 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,Z6074,Z1954,Z1954⟩,⟨(R Z2649 u60 60),(R (R (R Z7445 u16 16) u40 40) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z565,Z4236,Z565,Z565⟩,⟨Z1408,(R (R Z5405 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2182,Z6772,Z2182,Z2182⟩,⟨Z2916,Z7612,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z4656,Z969,Z969⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5619,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2326 109),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3613,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1125 88),(R (R Z5018 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1827,Z5797,Z1827,Z1827⟩,⟨(R u113 Z2518 113),Z7326,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3813,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨Z1976,(R (R Z6310 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u49 Z2688 49),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z595,Z4322,Z595,Z595⟩,⟨(R Z1437 u60 60),Z5459,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2219,Z6795,Z2219,Z2219⟩,⟨Z2971,Z7712,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R (R Z4722 u60 60) u124 124),Z998,Z998⟩,⟨Z1659,(R (R Z5660 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u109 Z2361 109),Z7158,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3645,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R Z1171 u24 24),(R (R Z5044 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1853,(R (R Z5833 u103 103) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z7377,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z512,Z3856,Z512,Z512⟩,⟨Z1355,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1355,Z1355⟩,⟨(R u45 Z2096 45),Z6378,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2759,Z7490,Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4428,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z6841,Z2241,Z2241⟩,⟨Z3019,Z7751,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1026 88),Z4952,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨(R (R Z2456 u40 40) u64 64),Z7238,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z309 8),Z3716,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u88 Z1228 88),Z5211,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1869,(R (R (R Z5869 u60 60) u120 120) u124 124),Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,⟨Z1385,(R Z5359 u120 120),Z1385,Z1385⟩,⟨Z2158,(R (R Z6716 u16 16) u80 80),Z2158,Z2158⟩,⟨Z2797,(R Z7580 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z776,Z4528,Z776,Z776⟩,⟨(R u93 Z1494 93),(R Z5534 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z6864,Z2269,Z2269⟩,⟨(R Z3182 u64 64),(R Z7798 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,(R (R Z4611 u60 60) u124 124),Z931,Z931⟩,⟨(R u29 Z1554 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2303 45),Z7002,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3559,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1083 93),Z4991,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,(R (R Z5758 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2506 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,(R (R Z5255 u60 60) u124 124),Z1309,Z1309⟩,⟨Z1961,Z6126,Z1961,Z1961⟩,⟨(R Z2653 u60 60),(R (R Z7449 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z573,(R (R Z4243 u60 60) u124 124),Z573,Z573⟩,⟨Z1412,Z5424,Z1412,Z1412⟩,⟨Z2186,(R (R Z6780 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u113 Z2933 113),Z7688,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z35,Z3355,Z35,Z35⟩,⟨Z980,(R (R Z4664 u60 60) u124 124),Z980,Z980⟩,⟨Z1606,(R (R Z5628 u103 103) u120 120),Z1606,Z1606⟩,⟨(R u45 Z2332 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3617,Z194,Z194⟩,⟨(R u88 Z1134 88),Z5024,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1834,(R (R Z5808 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2522,Z7347,Z2522,Z2522⟩⟩,⟨⟨Z489,Z3826,Z489,Z489⟩,⟨Z1342,(R Z5287 u103 103),Z1342,Z1342⟩,⟨(R Z2001 u40 40),(R (R Z6322 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2719 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,(R Z4338 u103 103),Z605,Z605⟩,⟨Z1441,Z5476,Z1441,Z1441⟩,⟨Z2224,Z6804,Z2224,Z2224⟩,⟨Z2989,Z7734,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z4926,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5675,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),(R (R Z7193 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z283,Z3656,Z283,Z283⟩,⟨(R u88 Z1177 88),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1857,(R Z5843 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2554 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,⟨Z1359,Z5320,Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R Z6418 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,Z7496,Z2777,Z2777⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4458 u60 60) u124 124),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2247,Z6846,Z2247,Z2247⟩,⟨(R Z3025 u63 63),(R Z7770 u40 40),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z4959,Z1030,Z1030⟩,⟨Z1755,(R (R Z5714 u60 60) u124 124),Z1755,Z1755⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7248,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z340,Z3726,Z340,Z340⟩,⟨(R (R u88 Z1249 88) u120 120),Z5217,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u45 Z1885 45),Z5974,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2591 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,(R (R Z4111 u60 60) u124 124),Z551,Z551⟩,⟨Z1391,(R Z5378 u120 120),Z1391,Z1391⟩,⟨Z2166,Z6735,Z2166,Z2166⟩,⟨(R Z2813 u63 63),Z7588,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4542 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),Z5553,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2275,Z6875,Z2275,Z2275⟩,⟨(R u128 Z3198 128),(R Z7808 u40 40),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R Z4627 u103 103),Z936,Z936⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2314 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3575,Z175,Z175⟩,⟨Z1102,Z4997,Z1102,Z1102⟩,⟨(R Z1814 u103 103),(R (R Z5780 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3771,Z455,Z455⟩,⟨Z1318,Z5261,Z1318,Z1318⟩,⟨Z1967,Z6178,Z1967,Z1967⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7454 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z580,Z4258,Z580,Z580⟩,⟨Z1416,(R Z5439 u120 120),Z1416,Z1416⟩,⟨Z2197,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2197,Z2197⟩,⟨Z2946,Z7699,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R (R Z4684 u60 60) u124 124),Z985,Z985⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5638,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7089,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R Z5030 u103 103),Z1139,Z1139⟩,⟨Z1845,(R (R Z5819 u103 103) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2526 49),Z7355,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z501,Z3831,Z501,Z501⟩,⟨Z1346,Z5293,Z1346,Z1346⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6338 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2744,(R (R Z7472 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4358 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1450,(R (R Z5484 u103 103) u120 120),Z1450,Z1450⟩,⟨Z2231,Z6812,Z2231,Z2231⟩,⟨(R Z2993 u124 124),Z7739,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z4932,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5682 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2397 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3677,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1181 88),Z5197,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1861,(R Z5853 u120 120),Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z532,Z3876,Z532,Z532⟩,⟨Z1368,Z5333,Z1368,Z1368⟩,⟨Z2144,Z6534,Z2144,Z2144⟩,⟨(R Z2781 u120 120),Z7522,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4496,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2255,Z6853,Z2255,Z2255⟩,⟨(R u127 Z3043 127),(R Z7774 u40 40),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1034 88),(R (R Z4963 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1761,(R Z5726 u103 103),Z1761,Z1761⟩,⟨(R u128 Z2469 128),Z7261,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3733,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5224,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u109 Z1917 109),(R Z5998 u40 40),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2605 113),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,Z4196,Z557,Z557⟩,⟨Z1396,Z5385,Z1396,Z1396⟩,⟨Z2174,Z6757,Z2174,Z2174⟩,⟨Z2841,Z7599,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4577 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5560 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2283,(R (R Z6932 u16 16) u80 80),Z2283,Z2283⟩,⟨(R u128 (R u127 Z3243 127) 128),Z7821,(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,(R (R (R Z4638 u60 60) u103 103) u124 124),Z959,Z959⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z183,Z3589,Z183,Z183⟩,⟨(R Z1119 u24 24),Z5006,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1820,(R Z5790 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2514 113),Z7311,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z470 14),Z3794,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1325,Z5268,Z1325,Z1325⟩,⟨Z1972,(R (R Z6294 u16 16) u80 80),Z1972,Z1972⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7458 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4296,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z5445,Z1424,Z1424⟩,⟨Z2210,(R (R Z6789 u16 16) u80 80),Z2210,Z2210⟩,⟨Z2963,(R Z7707 u40 40),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,(R (R (R Z4710 u60 60) u120 120) u124 124),Z991,Z991⟩,⟨(R u128 (R u88 Z1641 88) 128),(R (R Z5650 u60 60) u124 124),(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,⟨(R u109 Z2356 109),Z7133,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3639,Z244,Z244⟩,⟨Z1165,Z5036,Z1165,Z1165⟩,⟨Z1849,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z7364,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3848,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1350,(R (R Z5300 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6358,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2750,(R (R Z7481 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z616 u80 80),Z4378,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1461 u124 124),Z5489,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2237,Z6833,Z2237,Z2237⟩,⟨Z2997,(R Z7744 u40 40),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1022 88),Z4937,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1735,(R Z5694 u120 120),Z1735,Z1735⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7206,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z302 8),Z3688,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1186,(R (R Z5205 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1865,(R (R Z5860 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u49 Z2577 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z542,Z3881,Z542,Z542⟩,⟨Z1377,Z5354,Z1377,Z1377⟩,⟨Z2151,Z6574,Z2151,Z2151⟩,⟨Z2785,Z7547,Z2785,Z2785⟩⟩,⟨⟨(R Z771 u80 80),Z4506,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2265 u60 60),(R Z6859 u40 40),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7779,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4973,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1770,Z5733,Z1770,Z1770⟩,⟨(R u128 Z2478 128),Z7273,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u8 Z354 8),Z3739,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1278,(R (R Z5232 u60 60) u124 124),Z1278,Z1278⟩,⟨(R Z1946 u40 40),Z6022,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2616 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z561,Z4218,Z561,Z561⟩,⟨Z1403,(R Z5395 u103 103),Z1403,Z1403⟩,⟨Z2178,Z6765,Z2178,Z2178⟩,⟨Z2893,(R Z7607 u40 40),Z2893,Z2893⟩⟩,⟨⟨Z907,(R Z4591 u103 103),Z907,Z907⟩,⟨(R u29 Z1509 29),(R Z5564 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2291 u124 124),(R (R Z6937 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z4608 u120 120),Z926,Z926⟩,⟨(R u93 Z1533 93),Z5572,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z148 8),Z3540,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1076 93),Z4985,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,(R (R Z5744 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2495 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z406,Z3760,Z406,Z406⟩,⟨(R u93 Z1293 93),Z5251,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,Z6078,Z1956,Z1956⟩,⟨(R Z2650 u60 60),(R (R Z7446 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z567,(R Z4240 u120 120),Z567,Z567⟩,⟨Z1409,(R (R Z5409 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2183,Z6773,Z2183,Z2183⟩,⟨(R u113 Z2921 113),Z7613,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z4660 u120 120),Z970,Z970⟩,⟨(R u93 Z1593 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7075 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z191,Z3614,Z191,Z191⟩,⟨Z1128,(R Z5021 u103 103),Z1128,Z1128⟩,⟨Z1828,(R (R Z5799 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2519 113),Z7344,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3818,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1336,(R Z5281 u120 120),Z1336,Z1336⟩,⟨Z1996,(R (R Z6314 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z599,Z4326,Z599,Z599⟩,⟨(R Z1438 u60 60),(R (R Z5461 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2220,Z6799,Z2220,Z2220⟩,⟨Z2978,Z7716,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R Z4723 u60 60) u124 124),Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5669 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3649,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R Z1172 u24 24),Z5045,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1854,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z7378,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z518,Z3857,Z518,Z518⟩,⟨Z1356,(R Z5308 u120 120),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z6406,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2768,Z7492,Z2768,Z2768⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4442,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1469 29),(R Z5499 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,Z6842,Z2242,Z2242⟩,⟨(R (R Z3020 u60 60) u63 63),Z7752,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1027 88),Z4954,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1751,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1751,Z1751⟩,⟨(R (R Z2457 u16 16) u40 40),Z7239,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u8 Z310 8),Z3718,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u88 Z1229 88),Z5212,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1870,Z5962,Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,⟨Z1388,(R (R Z5360 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2159,Z6726,Z2159,Z2159⟩,⟨Z2803,Z7581,Z2803,Z2803⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5535,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2270,Z6866,Z2270,Z2270⟩,⟨(R u128 Z3195 128),(R Z7799 u40 40),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R (R Z4612 u60 60) u124 124),Z932,Z932⟩,⟨(R u29 Z1555 29),Z5579,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2304 45),(R Z7009 u40 40),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3564,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1088 93),Z4992,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1800,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2507 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1315,Z5258,Z1315,Z1315⟩,⟨Z1962,(R Z6138 u40 40),Z1962,Z1962⟩,⟨(R Z2654 u60 60),(R (R Z7450 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z574,(R (R Z4244 u60 60) u124 124),Z574,Z574⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨Z2187,(R (R Z6782 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u113 Z2934 113),(R Z7689 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,Z4666,Z981,Z981⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7079 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1135 88),(R Z5025 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1838,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z7351,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z495,Z3827,Z495,Z495⟩,⟨Z1343,(R (R Z5288 u103 103) u120 120),Z1343,Z1343⟩,⟨(R Z2002 u40 40),(R (R Z6326 u16 16) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2731 u125 125),(R (R Z7469 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z606,Z4344,Z606,Z606⟩,⟨Z1442,(R (R Z5478 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2225,Z6807,Z2225,Z2225⟩,⟨Z2990,Z7735,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z4928,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5677 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2386 45),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z292,Z3665,Z292,Z292⟩,⟨(R u88 Z1178 88),(R Z5052 u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1858,(R (R Z5844 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z525,Z3873,Z525,Z525⟩,⟨Z1360,Z5321,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6422,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,Z7513,Z2778,Z2778⟩⟩,⟨⟨Z724,(R (R Z4460 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1476 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2249,(R Z6848 u40 40),Z2249,Z2249⟩,⟨(R u127 Z3037 127),(R Z7771 u40 40),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z4960,Z1031,Z1031⟩,⟨Z1756,(R Z5717 u103 103),Z1756,Z1756⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7257 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z343,Z3729,Z343,Z343⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z5218 u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨(R u113 Z2602 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z554,(R (R Z4112 u60 60) u124 124),Z554,Z554⟩,⟨Z1393,(R (R Z5379 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2170,Z6742,Z2170,Z2170⟩,⟨(R u127 Z2828 127),(R Z7589 u40 40),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5554,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2277,(R (R Z6902 u16 16) u80 80),Z2277,Z2277⟩,⟨(R u128 Z3199 128),(R Z7809 u40 40),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z4632 u103 103),Z941,Z941⟩,⟨(R u29 Z1567 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2315 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3581,Z176,Z176⟩,⟨Z1114,(R (R Z4999 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1815,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨Z1321,(R Z5264 u120 120),Z1321,Z1321⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7455 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z581,Z4270,Z581,Z581⟩,⟨Z1418,(R (R Z5440 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2198,(R (R Z6786 u16 16) u80 80),Z2198,Z2198⟩,⟨Z2952,Z7703,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R (R Z4698 u60 60) u124 124),Z986,Z986⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5640 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),Z7101,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R Z5031 u103 103),Z1140,Z1140⟩,⟨Z1846,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1846,Z1846⟩,⟨(R u49 Z2527 49),Z7360,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z505,Z3841,Z505,Z505⟩,⟨Z1347,(R (R Z5295 u60 60) u124 124),Z1347,Z1347⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6342 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2745,(R (R Z7474 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4360 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1451,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1451,Z1451⟩,⟨Z2232,Z6813,Z2232,Z2232⟩,⟨(R Z2994 u124 124),(R Z7741 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z87,Z87⟩,⟨Z1019,(R Z4933 u120 120),Z1019,Z1019⟩,⟨Z1712,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2409 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3680,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u88 Z1182 88),Z5201,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1862,(R (R Z5854 u60 60) u124 124),Z1862,Z1862⟩,⟨Z2574,(R (R Z7404 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z536,Z3877,Z536,Z536⟩,⟨Z1369,Z5335,Z1369,Z1369⟩,⟨Z2145,Z6542,Z2145,Z2145⟩,⟨(R Z2782 u120 120),Z7532,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4498 u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2257,(R Z6856 u40 40),Z2257,Z2257⟩,⟨(R u127 Z3044 127),Z7776,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z4964,Z1035,Z1035⟩,⟨Z1762,(R (R Z5728 u103 103) u120 120),Z1762,Z1762⟩,⟨Z2472,(R Z7265 u40 40),Z2472,Z2472⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3735,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1254,Z5229,Z1254,Z1254⟩,⟨(R Z1920 u103 103),Z6002,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z558,Z4198,Z558,Z558⟩,⟨Z1400,(R (R Z5387 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2175,Z6758,Z2175,Z2175⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7601,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4578 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5561 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2286,(R (R Z6933 u16 16) u80 80),Z2286,Z2286⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7833,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R (R (R Z4639 u60 60) u103 103) u124 124),Z960,Z960⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5605 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2321 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3591,Z187,Z187⟩,⟨(R Z1121 u24 24),Z5007,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1821,(R Z5791 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z7314,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3797,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1327,(R (R Z5274 u60 60) u124 124),Z1327,Z1327⟩,⟨Z1973,(R (R Z6298 u16 16) u80 80),Z1973,Z1973⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7459 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4301 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,Z5449,Z1425,Z1425⟩,⟨Z2211,(R (R Z6790 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2964,(R Z7708 u40 40),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3410,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R (R (R Z4712 u60 60) u120 120) u124 124),Z992,Z992⟩,⟨(R u88 Z1643 88),Z5654,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2357 109),(R Z7147 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨Z1166,Z5037,Z1166,Z1166⟩,⟨Z1850,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z7371 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z509,Z3850,Z509,Z509⟩,⟨Z1352,(R Z5303 u120 120),Z1352,Z1352⟩,⟨(R u45 Z2089 45),Z6362,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2753,(R (R Z7483 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z617 u80 80),Z4396,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5491 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2238,Z6834,Z2238,Z2238⟩,⟨(R Z2998 u124 124),(R Z7745 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z4940,Z1023,Z1023⟩,⟨Z1736,(R (R Z5695 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z7208,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z305 8),Z3708,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1191,Z5206,Z1191,Z1191⟩,⟨Z1866,(R (R (R Z5863 u60 60) u120 120) u124 124),Z1866,Z1866⟩,⟨(R u49 Z2578 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z543,Z3946,Z543,Z543⟩,⟨Z1380,(R Z5355 u103 103),Z1380,Z1380⟩,⟨Z2152,Z6578,Z2152,Z2152⟩,⟨(R Z2786 u120 120),Z7552,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4518,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u60 60),(R Z6860 u40 40),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7784,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1056 29),Z4974,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1782,(R (R Z5735 u60 60) u124 124),Z1782,Z1782⟩,⟨(R Z2483 u80 80),Z7278,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3741,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u93 Z1281 93),Z5233,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1948 u40 40),(R (R Z6042 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2617 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z562,Z4220,Z562,Z562⟩,⟨Z1404,(R Z5399 u120 120),Z1404,Z1404⟩,⟨Z2179,Z6766,Z2179,Z2179⟩,⟨(R u49 Z2895 49),(R Z7608 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z908,(R Z4592 u103 103),Z908,Z908⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5566,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2292 u124 124),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3318,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,(R (R Z4609 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1535 93),(R Z5573 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2300 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z157,Z3542,Z157,Z157⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2496 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,Z5253,Z1304,Z1304⟩,⟨Z1957,(R (R Z6110 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2651,(R (R Z7447 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z568,(R (R Z4241 u60 60) u124 124),Z568,Z568⟩,⟨Z1410,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1410,Z1410⟩,⟨Z2184,Z6774,Z2184,Z2184⟩,⟨(R u113 Z2927 113),Z7618,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R (R Z4662 u60 60) u124 124),Z971,Z971⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5626 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2330 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3615,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1132 88),Z5022,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1832,(R Z5803 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2520 113),(R Z7345 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z483,Z3821,Z483,Z483⟩,⟨Z1337,(R (R Z5282 u60 60) u124 124),Z1337,Z1337⟩,⟨(R Z1999 u40 40),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2713 113),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z600,Z4328,Z600,Z600⟩,⟨(R Z1439 u60 60),(R (R Z5470 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2222,Z6800,Z2222,Z2222⟩,⟨Z2979,Z7718,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R (R Z4724 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,(R (R Z7191 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z263 8),Z3651,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1173 u24 24),(R (R Z5048 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1855,Z5838,Z1855,Z1855⟩,⟨(R u113 Z2552 113),Z7383,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨Z1357,(R (R Z5310 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z6410,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,Z7494,Z2769,Z2769⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4444,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z6843,Z2243,Z2243⟩,⟨(R (R Z3021 u60 60) u63 63),Z7754,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1028 88),Z4957,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1753,(R (R Z5705 u60 60) u124 124),Z1753,Z1753⟩,⟨(R (R Z2458 u16 16) u64 64),Z7241,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z316,Z3719,Z316,Z316⟩,⟨(R u88 Z1232 88),Z5213,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u49 Z2589 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z548,(R (R Z4109 u60 60) u124 124),Z548,Z548⟩,⟨Z1389,Z5361,Z1389,Z1389⟩,⟨Z2164,(R (R Z6733 u16 16) u80 80),Z2164,Z2164⟩,⟨Z2806,Z7582,Z2806,Z2806⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5539 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2272,Z6869,Z2272,Z2272⟩,⟨(R u128 Z3196 128),(R Z7803 u40 40),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z4616,Z933,Z933⟩,⟨(R u29 Z1556 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7017,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z161,Z3572,Z161,Z161⟩,⟨Z1091,(R Z4994 u103 103),Z1091,Z1091⟩,⟨(R Z1812 u103 103),(R (R Z5771 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,⟨Z2664,(R (R Z7451 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z575,Z4246,Z575,Z575⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨Z2188,(R (R Z6783 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u113 Z2939 113),(R Z7697 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z983,(R (R Z4682 u60 60) u124 124),Z983,Z983⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5630 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z218 u13 13),Z3619,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u88 Z1136 88),(R (R Z5026 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1840 u40 40),(R (R Z5814 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2524 49),Z7353,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z499,Z3829,Z499,Z499⟩,⟨Z1344,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1344,Z1344⟩,⟨Z2067,(R (R Z6330 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2734,(R (R Z7470 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z607,(R Z4356 u120 120),Z607,Z607⟩,⟨Z1445,(R Z5482 u103 103),Z1445,Z1445⟩,⟨Z2229,(R Z6810 u40 40),Z2229,Z2229⟩,⟨Z2991,Z7736,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1016 88),(R Z4929 u103 103),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5678,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2393 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3672,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u88 Z1179 88),(R (R Z5054 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1859,(R (R (R Z5847 u60 60) u120 120) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z530,Z3874,Z530,Z530⟩,⟨Z1362,(R (R Z5324 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2133,Z6426,Z2133,Z2133⟩,⟨Z2779,Z7515,Z2779,Z2779⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4482 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),Z5515,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2251,Z6849,Z2251,Z2251⟩,⟨(R u127 Z3038 127),(R Z7772 u40 40),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1032 88),Z4961,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1759,Z5719,Z1759,Z1759⟩,⟨Z2466,Z7258,Z2466,Z2466⟩⟩,⟨⟨(R Z347 u72 72),Z3730,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z5219 u60 60) u124 124),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u109 Z1905 109),Z5986,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,⟨Z1394,Z5380,Z1394,Z1394⟩,⟨Z2171,(R (R Z6749 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u127 Z2831 127),(R Z7597 u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4544 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5556 u60 60) u124 124),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2279,Z6907,Z2279,Z2279⟩,⟨(R Z3209 u125 125),(R Z7813 u40 40),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z957,(R (R Z4635 u103 103) u120 120),Z957,Z957⟩,⟨(R u93 Z1580 93),(R Z5600 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),(R Z7060 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3582,Z181,Z181⟩,⟨(R Z1116 u24 24),Z5000,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1817 u103 103),(R (R Z5786 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),Z7307,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3774,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1322,(R (R Z5265 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R Z2677 u120 120),(R (R Z7456 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z585,Z4275,Z585,Z585⟩,⟨Z1419,Z5441,Z1419,Z1419⟩,⟨Z2199,(R (R Z6787 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2953,(R Z7705 u40 40),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,(R (R Z4699 u60 60) u124 124),Z988,Z988⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5644 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7120 u40 40),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1146,Z1146⟩,⟨Z1847,(R Z5823 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R Z7362 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3843,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1348,Z5298,Z1348,Z1348⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6343 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2748,(R (R Z7476 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z614 u80 80),Z4362,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1453,(R Z5486 u103 103),Z1453,Z1453⟩,⟨Z2235,Z6816,Z2235,Z2235⟩,⟨(R Z2995 u124 124),(R Z7742 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z88,Z88⟩,⟨(R u88 Z1020 88),(R (R Z4934 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1729,Z5688,Z1729,Z1729⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7200 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3684,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u88 Z1183 88),Z5203,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1863,Z5855,Z1863,Z1863⟩,⟨Z2575,(R (R Z7405 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z539,Z3878,Z539,Z539⟩,⟨Z1370,(R (R Z5337 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2146,Z6546,Z2146,Z2146⟩,⟨(R Z2783 u120 120),Z7533,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z767,(R (R Z4502 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1486 93),(R Z5524 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2260,(R Z6857 u40 40),Z2260,Z2260⟩,⟨Z3045,Z7777,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,Z4968,Z1039,Z1039⟩,⟨Z1763,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1763,Z1763⟩,⟨(R u128 Z2473 128),(R Z7266 u40 40),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3737,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z5230,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z559,Z4206,Z559,Z559⟩,⟨Z1401,(R Z5390 u103 103),Z1401,Z1401⟩,⟨Z2176,Z6759,Z2176,Z2176⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7605 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z905,(R (R Z4579 u60 60) u124 124),Z905,Z905⟩,⟨(R u29 Z1507 29),(R (R Z5562 u103 103) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2289 u124 124),(R (R Z6935 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u128 (R u127 Z3245 127) 128),Z7834,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3335,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R (R (R Z4640 u60 60) u103 103) u124 124),Z962,Z962⟩,⟨(R u93 Z1590 93),Z5611,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3595,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1122 88),(R (R Z5009 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1822,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z7321,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3799,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1329,Z5278,Z1329,Z1329⟩,⟨Z1974,(R (R Z6306 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2681,(R (R (R Z7461 u16 16) u40 40) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z593,(R (R Z4302 u60 60) u124 124),Z593,Z593⟩,⟨Z1427,(R (R Z5451 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2212,(R (R Z6791 u16 16) u80 80),Z2212,Z2212⟩,⟨Z2965,(R Z7709 u40 40),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R Z4713 u120 120),Z993,Z993⟩,⟨(R u128 (R u88 Z1647 88) 128),(R Z5655 u103 103),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,⟨(R u109 Z2358 109),(R Z7148 u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3642,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1167,(R (R Z5039 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1851,(R Z5830 u103 103),Z1851,Z1851⟩,⟨(R u49 Z2532 49),(R Z7372 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3854,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,(R (R Z5304 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u45 Z2090 45),Z6366,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2754,(R (R Z7484 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u124 124),Z5494,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2239,Z6839,Z2239,Z2239⟩,⟨Z2999,(R Z7746 u40 40),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,Z4942,Z1024,Z1024⟩,⟨Z1737,(R Z5698 u120 120),Z1737,Z1737⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7209,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z307 8),Z3710,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨Z1867,(R Z5864 u120 120),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z544,Z4070,Z544,Z544⟩,⟨Z1381,Z5356,Z1381,Z1381⟩,⟨Z2156,(R Z6606 u40 40),Z2156,Z2156⟩,⟨Z2787,Z7555,Z2787,Z2787⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2267 u60 60),(R Z6861 u40 40),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3158,Z7785,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3531,Z141,Z141⟩,⟨(R u29 Z1057 29),(R Z4975 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1783,Z5738,Z1783,Z1783⟩,⟨(R u49 Z2490 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3756,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1286 93),Z5238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,Z6058,Z1951,Z1951⟩,⟨Z2628,(R (R Z7442 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z563,(R Z4222 u103 103),Z563,Z563⟩,⟨Z1406,(R (R Z5400 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2180,Z6769,Z2180,Z2180⟩,⟨(R u49 Z2902 49),(R Z7609 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z920,Z4596,Z920,Z920⟩,⟨(R u93 Z1527 93),Z5567,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2293 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3319,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,(R (R Z4610 u60 60) u124 124),Z930,Z930⟩,⟨Z1553,(R (R Z5574 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2302 45),(R Z6984 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3543,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1082 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1791,(R (R Z5750 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u49 Z2505 49),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3762,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1307,(R Z5254 u120 120),Z1307,Z1307⟩,⟨Z1960,Z6114,Z1960,Z1960⟩,⟨(R Z2652 u60 60),(R (R Z7448 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z569,(R (R Z4242 u60 60) u124 124),Z569,Z569⟩,⟨Z1411,(R (R Z5415 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2185,(R (R Z6779 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z7621,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R (R Z4663 u60 60) u124 124),Z979,Z979⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5627 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2331 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3616,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1133 88),Z5023,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1833,(R (R Z5804 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z7346,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z488,Z3823,Z488,Z488⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨(R Z2000 u40 40),(R (R (R Z6319 u16 16) u40 40) u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2714 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z601,Z4336,Z601,Z601⟩,⟨Z1440,Z5475,Z1440,Z1440⟩,⟨Z2223,Z6801,Z2223,Z2223⟩,⟨Z2982,(R Z7733 u40 40),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z4922,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5674,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3652,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u88 Z1175 88),Z5049,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1856,(R (R Z5840 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z7386,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,⟨Z1358,Z5317,Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z6414,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2770,Z7495,Z2770,Z2770⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4452,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1472 29),Z5501,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2246,Z6845,Z2246,Z2246⟩,⟨(R Z3023 u60 60),(R Z7769 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,(R Z4958 u103 103),Z1029,Z1029⟩,⟨Z1754,(R Z5713 u120 120),Z1754,Z1754⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7242,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z320,Z3725,Z320,Z320⟩,⟨(R u88 Z1238 88),(R Z5214 u103 103),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 Z1873 45),(R (R Z5970 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2590 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z550,(R (R Z4110 u60 60) u124 124),Z550,Z550⟩,⟨Z1390,(R (R Z5370 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2165,Z6734,Z2165,Z2165⟩,⟨(R Z2809 u63 63),Z7583,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4540 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,(R (R Z5548 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2273,Z6872,Z2273,Z2273⟩,⟨(R u128 Z3197 128),(R Z7806 u40 40),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z4624 u103 103),Z934,Z934⟩,⟨(R u29 Z1564 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2313 109),Z7022,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z165,Z3574,Z165,Z165⟩,⟨Z1095,Z4995,Z1095,Z1095⟩,⟨(R Z1813 u103 103),(R (R Z5776 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,(R Z5260 u103 103),Z1317,Z1317⟩,⟨Z1966,(R (R Z6174 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2670,(R (R (R Z7453 u16 16) u40 40) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z579,Z4248,Z579,Z579⟩,⟨Z1415,(R (R Z5428 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2189,(R (R Z6784 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z2942 u125 125),Z7698,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3370,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R (R Z4683 u60 60) u124 124),Z984,Z984⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5635 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),Z7082,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),Z5027,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1844 u40 40),(R Z5818 u103 103),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2525 49),(R Z7354 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z500,Z3830,Z500,Z500⟩,⟨Z1345,(R Z5290 u103 103),Z1345,Z1345⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6334 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2736,(R (R Z7471 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z611,(R (R Z4357 u60 60) u124 124),Z611,Z611⟩,⟨Z1447,(R Z5483 u103 103),Z1447,Z1447⟩,⟨Z2230,Z6811,Z2230,Z2230⟩,⟨Z2992,Z7738,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z4931,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5681 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2395 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3675,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u88 Z1180 88),Z5193,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1860,(R (R Z5850 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,⟨Z1365,Z5325,Z1365,Z1365⟩,⟨Z2136,Z6510,Z2136,Z2136⟩,⟨Z2780,Z7516,Z2780,Z2780⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4488,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5516,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2253,Z6850,Z2253,Z2253⟩,⟨(R u127 Z3042 127),(R Z7773 u40 40),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1033 88),(R Z4962 u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1760,(R (R Z5722 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u128 Z2467 128),Z7260,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3732,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5220,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u109 Z1906 109),Z5990,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z556,Z4194,Z556,Z556⟩,⟨Z1395,Z5384,Z1395,Z1395⟩,⟨Z2173,Z6755,Z2173,Z2173⟩,⟨(R (R Z2836 u103 103) u120 120),Z7598,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5557,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2281,(R (R Z6917 u16 16) u80 80),Z2281,Z2281⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7818,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R (R (R Z4637 u60 60) u103 103) u124 124),Z958,Z958⟩,⟨(R u93 Z1581 93),Z5602,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z182,Z3585,Z182,Z182⟩,⟨(R Z1118 u24 24),(R Z5004 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1818,(R Z5789 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z7309,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3793,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1323,Z5266,Z1323,Z1323⟩,⟨Z1971,(R (R Z6234 u16 16) u80 80),Z1971,Z1971⟩,⟨(R Z2678 u124 124),(R (R Z7457 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4288,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨Z2209,(R (R Z6788 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2956,(R Z7706 u40 40),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3397,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R (R Z4700 u60 60) u124 124),Z989,Z989⟩,⟨(R u88 Z1637 88),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7129 u40 40),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,(R Z5034 u103 103),Z1148,Z1148⟩,⟨Z1848,(R (R Z5824 u103 103) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z7363,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3847,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1349,(R Z5299 u120 120),Z1349,Z1349⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨Z2749,(R (R Z7477 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z615,Z4364,Z615,Z615⟩,⟨Z1460,Z5488,Z1460,Z1460⟩,⟨Z2236,(R Z6831 u40 40),Z2236,Z2236⟩,⟨(R Z2996 u124 124),(R Z7743 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1021 88),Z4935,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1733,(R (R Z5690 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2412 109),Z7205,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3686,Z300,Z300⟩,⟨(R u88 Z1184 88),(R Z5204 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1864,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z541,Z3879,Z541,Z541⟩,⟨Z1374,(R (R Z5349 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2150,(R Z6571 u40 40),Z2150,Z2150⟩,⟨(R Z2784 u120 120),Z7546,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z768,(R (R Z4503 u60 60) u124 124),Z768,Z768⟩,⟨(R u93 Z1487 93),Z5525,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2264,(R Z6858 u40 40),Z2264,Z2264⟩,⟨(R Z3049 u124 124),Z7778,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R Z4971 u103 103),Z1042,Z1042⟩,⟨Z1765,(R Z5730 u103 103),Z1765,Z1765⟩,⟨(R u128 Z2475 128),(R Z7267 u40 40),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3738,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1261 29),(R Z5231 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1943,Z6018,Z1943,Z1943⟩,⟨(R u113 Z2615 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z560,Z4210,Z560,Z560⟩,⟨Z1402,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1402,Z1402⟩,⟨Z2177,(R (R Z6764 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7606 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z906,(R (R Z4580 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2290,(R (R Z6936 u16 16) u80 80),Z2290,Z2290⟩,(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z4644 u103 103),Z967,Z967⟩,⟨(R u93 Z1591 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2324 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3596,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1124 88),Z5010,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1826,(R Z5794 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2517 113),(R Z7324 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z475,Z3800,Z475,Z475⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨Z1975,(R (R Z6307 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z594,Z4314,Z594,Z594⟩,⟨Z1430,Z5458,Z1430,Z1430⟩,⟨Z2217,Z6793,Z2217,Z2217⟩,⟨(R Z2970 u60 60),(R Z7710 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R Z4716 u120 120),Z997,Z997⟩,⟨(R u128 (R u88 Z1650 88) 128),Z5658,(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨(R u109 Z2360 109),Z7153,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3644,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R Z1169 u24 24),(R Z5043 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1852,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z7375 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3855,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1354,Z5305,Z1354,Z1354⟩,⟨(R u45 Z2095 45),Z6374,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2757,(R (R Z7486 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4412 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u124 124),(R Z5495 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2240,(R Z6840 u40 40),Z2240,Z2240⟩,⟨Z3015,Z7748,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z4949 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1749,(R (R Z5699 u60 60) u124 124),Z1749,Z1749⟩,⟨Z2435,Z7218,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z308 8),Z3715,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1200,Z5210,Z1200,Z1200⟩,⟨Z1868,(R (R Z5866 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2586 49),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z545,Z4080,Z545,Z545⟩,⟨Z1383,Z5358,Z1383,Z1383⟩,⟨Z2157,Z6630,Z2157,Z2157⟩,⟨Z2793,Z7579,Z2793,Z2793⟩⟩,⟨⟨(R Z774 u80 80),(R Z4522 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z5533,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2268 u60 60),Z6863,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3181 u64 64),(R Z7797 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3536,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1065,(R (R Z4976 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1784,(R Z5739 u120 120),Z1784,Z1784⟩,⟨(R u49 Z2492 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3758,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1287 93),Z5242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,(R Z6070 u40 40),Z1953,Z1953⟩,⟨Z2647,(R (R Z7444 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z564,Z4234,Z564,Z564⟩,⟨Z1407,Z5401,Z1407,Z1407⟩,⟨Z2181,(R Z6771 u40 40),Z2181,Z2181⟩,⟨(R u49 Z2913 49),(R Z7610 u40 40),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z923,Z4602,Z923,Z923⟩,⟨(R u93 Z1528 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2294 u124 124),(R (R Z6940 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32188 ok32188)
