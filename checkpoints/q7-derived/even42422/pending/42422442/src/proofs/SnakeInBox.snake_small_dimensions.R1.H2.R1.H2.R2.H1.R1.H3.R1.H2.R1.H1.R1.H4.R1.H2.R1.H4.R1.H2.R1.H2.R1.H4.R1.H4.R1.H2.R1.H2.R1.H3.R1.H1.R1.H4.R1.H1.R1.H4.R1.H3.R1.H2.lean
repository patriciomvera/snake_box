import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s21102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987273641295900) (lf 57349) (lf 57349)) (node (lf 9076653868811560468630) (lf 9371909859828724056118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282196222757367775272) (lf 747687701318516772) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162451)) (node (node (lf 12147925125) (lf 9150359772062875484200) (lf 12147925125) (lf 12147925125)) (node (lf 1597507) (lf 1117010363385905238) (lf 1597507) (lf 1597507)) (node (lf 68727597867061) (lf 1153055658313941062) (lf 68727597867061) (lf 68727597867061)) (lf 107213658325020)) (node (node (lf 127005338443943) (lf 94562832351276) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832836757) (lf 1130512369261789222) (lf 14832836757) (lf 14832836757)) (lf 136905775554777) (lf 1135014320024813612)) (node (node (lf 91276186993368266130636814) (lf 963865984212058158) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1892581) (lf 91262015356936) (lf 1892581) (lf 1892581)) (lf 3293453) (lf 136352529055808))) (node (node (node (lf 7158066364012550996100) (lf 98961281417244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1007679) (lf 139646433067072) (lf 1007679) (lf 1007679)) (node (lf 68726792429613) (lf 140749837746214) (lf 68726792429613) (lf 68726792429613)) (lf 3490145)) (node (node (lf 153937533648904) (lf 92364077531176) (lf 153937533648904) (lf 153937533648904)) (node (lf 47834058006599) (lf 16845832200) (lf 47834058006599) (lf 47834058006599)) (lf 139104664461493) (lf 13086867484)) (node (node (lf 57727649128485) (lf 94564443078700) (lf 57727649128485) (lf 57727649128485)) (node (lf 65426780905495) (lf 17181925424) (lf 65426780905495) (lf 65426780905495)) (lf 9445854497302812360888) (lf 95668451147822)) (node (node (lf 3691421747) (lf 98960878862388) (lf 3691421747) (lf 3691421747)) (node (lf 7047258149) (lf 17180262408) (lf 7047258149) (lf 7047258149)) (lf 3162407) (lf 117660831105100))) (node (node (node (lf 1543577607) (lf 6442975260) (lf 1543577607) (lf 1543577607)) (node (lf 4362575917) (lf 117653516157000) (lf 4362575917) (lf 4362575917)) (node (lf 69826438094895) (lf 140750776483888) (lf 69826438094895) (lf 69826438094895)) (lf 3285391)) (node (node (lf 1466531) (lf 963862685677174824) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 138004279394316) (lf 48933166964745) (lf 48933166964745)) (lf 113039213253971786519593046) (lf 92369916067880)) (node (node (lf 1400875) (lf 810743595673223214) (lf 1400875) (lf 1400875)) (node (lf 6510288983) (lf 1130537660042870852) (lf 6510288983) (lf 6510288983)) (lf 9445872513899808129212) (lf 963869282075697204)) (node (node (lf 103916265447589) (lf 1144013269854945332) (lf 103916265447589) (lf 103916265447589)) (node (lf 15369543845) (lf 140753326931976) (lf 15369543845) (lf 15369543845)) (lf 3424565) (lf 1135024762163740739))) (node (node (node (lf 24740957888523) (lf 117654187327516) (lf 24740957888523) (lf 24740957888523)) (node (lf 8523358271) (lf 117654187327564) (lf 8523358271) (lf 8523358271)) (node (lf 17248919785) (lf 140753327554668) (lf 17248919785) (lf 17248919785)) (lf 3416479)) (node (node (lf 8412526040113757855906) (lf 9371729710346070769708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 61028197523471) (lf 1130511268676403222) (lf 61028197523471) (lf 61028197523471)) (lf 9372063017957968363734) (lf 810742501865848876)) (node (node (lf 59926672416781) (lf 963865983540789294) (lf 59926672416781) (lf 59926672416781)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (lf 17249050873) (lf 1116992771199623222)) (node (node (lf 11437512784544503578662) (lf 100062001102902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15638257863) (lf 17181376526) (lf 15638257863) (lf 15638257863)) (lf 3547567) (lf 1144052852273938499)))) (node (node (node (node (lf 1106053) (lf 819750793317302300) (lf 1106053) (lf 1106053)) (node (lf 136901614280873) (lf 9298276005921082507318) (lf 136901614280873) (lf 136901614280873)) (node (lf 16712016101) (lf 1044925280483147812) (lf 16712016101) (lf 16712016101)) (lf 3408215)) (node (node (lf 5838921751) (lf 783718698971414568) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 9372062999808240975958) (lf 680003) (lf 680003)) (node (lf 139104933028083) (lf 1153052362060709992) (lf 139104933028083) (lf 139104933028083)) (lf 107214061027356)) (node (node (lf 8486322024707362447522) (lf 94564442964012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098999269854691524) (lf 1130537658029604902) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 141303956299961) (lf 810743593928343587)) (node (node (lf 1071961176664260774) (lf 1116988373153349678) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925351) (lf 140747420631048) (lf 1925351) (lf 1925351)) (lf 3424537) (lf 139646432968739))) (node (node (node (lf 4630585349) (lf 1135006070465789980) (lf 4630585349) (lf 4630585349)) (node (lf 1564861) (lf 138546787237952) (lf 1564861) (lf 1564861)) (node (lf 15906726061) (lf 1153049059096592422) (lf 15906726061) (lf 15906726061)) (lf 3195235)) (node (node (lf 1279055281468424204) (lf 92364211814440) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 98531217821735768226848834) (lf 138004279394312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2023543) (lf 6442999836)) (node (node (lf 10920940892388331929636) (lf 963864884700430380) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119311441748119) (lf 138004280049768) (lf 119311441748119) (lf 119311441748119)) (lf 1040507) (lf 1135002774548742190)) (node (node (lf 12282405043) (lf 98962489475124) (lf 12282405043) (lf 12282405043)) (node (lf 7852564549) (lf 17181376520) (lf 7852564549) (lf 7852564549)) (lf 3457321) (lf 13087014988))) (node (node (node (lf 4764852231) (lf 6443040796) (lf 4764852231) (lf 4764852231)) (node (lf 4094074909) (lf 1117010363385823304) (lf 4094074909) (lf 4094074909)) (node (lf 16040943791) (lf 140753058463792) (lf 16040943791) (lf 16040943791)) (lf 3277173)) (node (node (lf 88255274378863047984037892) (lf 1134999473396383784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 17181925388) (lf 57729259970569) (lf 57729259970569)) (lf 136905775538359) (lf 107213658619944)) (node (node (lf 11611234443) (lf 9371756733043346669614) (lf 11611234443) (lf 11611234443)) (node (lf 6510288969) (lf 1130531063107223622) (lf 6510288969) (lf 6510288969)) (lf 1720444884832141374) (lf 107214464090164)) (node (node (lf 134702591025317) (lf 9150548929844295155764) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986815079) (lf 12348424204) (lf 7986815079) (lf 7986815079)) (lf 3506487) (lf 136352529055840))) (node (node (node (lf 42334217805837) (lf 136347495694364) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292335) (lf 136347495694412) (lf 12819292335) (lf 12819292335)) (node (lf 140753462198504) (lf 8560181070686570725444) (lf 140753462198504) (lf 140753462198504)) (lf 3539325)) (node (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 140754333909014) (lf 1728595) (lf 1728595)) (lf 9372063017957162926262) (lf 94568939257900)) (node (node (lf 90673421238059478307651596) (lf 1144009971319963694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1126021967398977738) (lf 1130534364192292972) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3260675) (lf 1144021519950659638)) (node (node (lf 93696104730988573316399126) (lf 963870381587365942) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16040911015) (lf 140753461166094) (lf 16040911015) (lf 16040911015)) (lf 3293509) (lf 963862685005709340)))) (node (node (node (node (lf 1597573) (lf 963865983540641820) (lf 1597573) (lf 1597573)) (node (lf 136351858475176) (lf 117653516124224) (lf 136351858475176) (lf 136351858475176)) (node (lf 7449976939) (lf 1153030367264423972) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 14429642887) (lf 6715425583125804515368) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 1144052852273938528) (lf 1728707) (lf 1728707)) (lf 139104664576181) (lf 107214597963804)) (node (node (lf 1384489) (lf 94564443029548) (lf 1384489) (lf 1384489)) (node (lf 1098999269451923604) (lf 138001863180336) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 141303956283609) (lf 95668450885678)) (node (node (lf 26941189365801) (lf 9372062977818008420398) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925315) (lf 101166210138120) (lf 1925315) (lf 1925315)) (lf 3473693) (lf 117653516124227))) (node (node (node (lf 2483200005) (lf 963870381587218460) (lf 2483200005) (lf 2483200005)) (node (lf 1564851) (lf 1135024762163740736) (lf 1564851) (lf 1564851)) (node (lf 139104127590573) (lf 127555697705008) (lf 139104127590573) (lf 139104127590573)) (lf 3359079)) (node (node (lf 1335331) (lf 1134999473396187176) (lf 1335331) (lf 1335331)) (node (lf 117661100425350) (lf 138005219033096) (lf 117661100425350) (lf 117661100425350)) (lf 66528440279127) (lf 138549404860444)) (node (node (lf 128105521160359) (lf 1135001672419639340) (lf 128105521160359) (lf 128105521160359)) (node (lf 135804250415255) (lf 135252279255158) (lf 135804250415255) (lf 135804250415255)) (lf 2056427) (lf 98960341893155)) (node (node (lf 16308920467) (lf 98962489540660) (lf 16308920467) (lf 16308920467)) (node (lf 16443580645) (lf 140750642249736) (lf 16443580645) (lf 16443580645)) (lf 3359023) (lf 139651063988300))) (node (node (node (lf 11208417415) (lf 6443073564) (lf 11208417415) (lf 11208417415)) (node (lf 8389107741) (lf 138546787385416) (lf 8389107741) (lf 8389107741)) (node (lf 140203773452463) (lf 891820490707484740) (lf 140203773452463) (lf 140203773452463)) (lf 3375481)) (node (node (lf 95119098552453) (lf 6715398563727063498796) (lf 95119098552453) (lf 95119098552453)) (node (lf 7181295691) (lf 138001863180302) (lf 7181295691) (lf 7181295691)) (lf 136905775440087) (lf 92369916264488)) (node (node (lf 15771984011) (lf 7896026214343152943150) (lf 15771984011) (lf 15771984011)) (node (lf 16644776150) (lf 1130538759688732742) (lf 16644776150) (lf 16644776150)) (lf 9445881521099734106334) (lf 1144013269854748707)) (node (node (lf 9002857885867424759972) (lf 1135006070466150452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449927751) (lf 1044943972181000204) (lf 7449927751) (lf 7449927751)) (lf 3522875) (lf 139646433230915))) (node (node (node (lf 5570207763) (lf 1144050653250650140) (lf 5570207763) (lf 5570207763)) (node (lf 17114325167) (lf 1144052852273938508) (lf 17114325167) (lf 17114325167)) (node (lf 7986896979) (lf 1153049061109858372) (lf 7986896979) (lf 7986896979)) (lf 3441023)) (node (node (lf 30239724199943) (lf 819749694476828716) (lf 30239724199943) (lf 30239724199943)) (node (lf 1761491) (lf 1130531060825522212) (lf 1761491) (lf 1761491)) (lf 66528440393817) (lf 107213927071788)) (node (node (lf 129753983303844) (lf 963865983540887598) (lf 129753983303844) (lf 129753983303844)) (node (lf 2089183) (lf 1130538762373087342) (lf 2089183) (lf 2089183)) (lf 3482023) (lf 13086867520)) (node (node (lf 135801968418983) (lf 963870381587398710) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076870068535266164902) (lf 140747420860436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975) (lf 783720896249823260)))) (node (node (node (node (lf 1204363) (lf 1144009971319816220) (lf 1204363) (lf 1204363)) (node (lf 499739) (lf 117653516156992) (lf 499739) (lf 499739)) (node (lf 1941613) (lf 1044926379994775590) (lf 1941613) (lf 1941613)) (lf 3375457)) (node (node (lf 5972877333) (lf 7896026211044618059816) (lf 5972877333) (lf 5972877333)) (node (lf 11953940559313576148996) (lf 137998775795720) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16712114405) (lf 10939334684)) (node (node (lf 26940786663433) (lf 1116987273641558060) (lf 26940786663433) (lf 26940786663433)) (node (lf 48934106488855) (lf 138004547862576) (lf 48934106488855) (lf 48934106488855)) (lf 141303956185273) (lf 107214061273134)) (node (node (lf 1369121227842879528) (lf 7896026217641687826484) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1876069) (lf 12348424200) (lf 1876069) (lf 1876069)) (lf 3195173) (lf 138551552344136))) (node (node (node (lf 13221666949) (lf 4832362524) (lf 13221666949) (lf 13221666949)) (node (lf 2056371) (lf 139646433230912) (lf 2056371) (lf 2056371)) (node (lf 69826438324271) (lf 891820483057057840) (lf 69826438324271) (lf 69826438324271)) (lf 3309929)) (node (node (lf 417827) (lf 1134999473396219944) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 137999715434508) (lf 48933166964805) (lf 48933166964805)) (lf 69826975162455) (lf 774711505823563816)) (node (node (lf 127554691580068) (lf 9372080991117006307372) (lf 127554691580068) (lf 127554691580068)) (node (lf 9076798002144061571222) (lf 1130522266879852612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224719037) (lf 107214463926324)) (node (node (lf 11363464594523139899412) (lf 963869282075770932) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 15906676933) (lf 1044953867785797640) (lf 15906676933) (lf 15906676933)) (lf 3277107) (lf 138551552344142))) (node (node (node (lf 4899282953) (lf 6443089948) (lf 4899282953) (lf 4899282953)) (node (lf 138551150149804) (lf 6443089996) (lf 138551150149804) (lf 138551150149804)) (node (lf 1958125) (lf 1044943977549987910) (lf 1958125) (lf 1958125)) (lf 3187075)) (node (node (lf 99517413499013) (lf 7895990184446622285868) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 81372115238932) (lf 59928551661581) (lf 59928551661581)) (lf 140204310421687) (lf 1134999476013858856)) (node (node (lf 26941055131661) (lf 9371765740242601426990) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810635) (lf 1130534362850115672) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054) (lf 107214598045750)) (node (node (lf 9002857885867424645268) (lf 100060390490166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6912794663) (lf 140748628738062) (lf 6912794663) (lf 6912794663)) (lf 3440961) (lf 1135043458626453624))) (node (node (node (lf 1946329107) (lf 774711499179786280) (lf 1946329107) (lf 1946329107)) (node (lf 175926223028284) (lf 138546787385422) (lf 175926223028284) (lf 175926223028284)) (node (lf 9224480056519836713138) (lf 8707908146763358076998) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939293760)) (node (node (lf 88859811120682653817520134) (lf 819749696624312364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443449555) (lf 140754334023716) (lf 16443449555) (lf 16443449555)) (lf 13872496543863466164312) (lf 94564442988588)) (node (node (lf 26941189316623) (lf 1144009971320061998) (lf 26941189316623) (lf 26941189316623)) (node (lf 2883681) (lf 107756703023112) (lf 2883681) (lf 2883681)) (lf 3211529) (lf 6442999872)) (node (node (lf 9076653869361651925158) (lf 1144014369366573110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13282196222757368004680) (lf 1153030366324899862) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457357) (lf 94563100622876))))) (node (node (node (node (node (lf 155653) (lf 1135001672419213340) (lf 155653) (lf 155653)) (node (lf 101717107974313) (lf 1116992771199860790) (lf 101717107974313) (lf 101717107974313)) (node (lf 13282196222757233557544) (lf 1153012775078117412) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3277139)) (node (node (lf 98966046916740) (lf 6641611585233067819048) (lf 98966046916740) (lf 98966046916740)) (node (lf 565315) (lf 1135024762163822678) (lf 565315) (lf 565315)) (node (lf 66528306044981) (lf 8781695132953935151192) (lf 66528306044981) (lf 66528306044981)) (lf 94568939094044)) (node (node (lf 127005875314855) (lf 94563100786732) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443449541) (lf 1130522264866586662) (lf 16443449541) (lf 16443449541)) (lf 136905775554745) (lf 1144008874291871788)) (node (node (lf 91277957943850287122169894) (lf 9150548926545760272430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1990885) (lf 107756703039496) (lf 1990885) (lf 1990885)) (lf 3244303) (lf 138549404860480))) (node (node (node (lf 872488965) (lf 963869282075574300) (lf 872488965) (lf 872488965)) (node (lf 417835) (lf 117653516173376) (lf 417835) (lf 417835)) (node (lf 68726792233005) (lf 1153030367398641702) (lf 68726792233005) (lf 68726792233005)) (lf 3514795)) (node (node (lf 237595) (lf 92365419708456) (lf 237595) (lf 237595)) (node (lf 56630687948871) (lf 138001863180296) (lf 56630687948871) (lf 56630687948871)) (lf 16980549813) (lf 117658683621404)) (node (node (lf 57727112224777) (lf 1116987273641574444) (lf 57727112224777) (lf 57727112224777)) (node (lf 12617969311018801217558) (lf 138001864130628) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 9187586568371679461560) (lf 95663954616366)) (node (node (lf 3691405331) (lf 98961147297844) (lf 3691405331) (lf 3691405331)) (node (lf 7852630117) (lf 107764488110088) (lf 7852630117) (lf 7852630117)) (lf 3211559) (lf 6443073571))) (node (node (node (lf 2617319431) (lf 136347495432220) (lf 2617319431) (lf 2617319431)) (node (lf 4362575901) (lf 6443073608) (lf 4362575901) (lf 4362575901)) (node (lf 13503584176538450182190) (lf 1044953867785797680) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3482023)) (node (node (lf 1351717) (lf 9298122875837170237480) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 138004547862540) (lf 57729259986953) (lf 57729259986953)) (lf 113038991888536552793096246) (lf 92363809120296)) (node (node (lf 3154485291) (lf 7896017207143898185774) (lf 3154485291) (lf 3154485291)) (node (lf 66526426882121) (lf 1130538759554515012) (lf 66526426882121) (lf 66526426882121)) (lf 9335178535360133824700) (lf 98962489376803)) (node (node (lf 103916265447573) (lf 98962489589812) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003074085041038983332) (lf 140753461166088) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359031) (lf 1135024766928781398))) (node (node (node (lf 42333143932939) (lf 1117010363385823260) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228309039) (lf 1117010363385823308) (lf 4228309039) (lf 4228309039)) (node (lf 1941737) (lf 140753864425588) (lf 1941737) (lf 1941737)) (lf 3441021)) (node (node (lf 8412490009117514285188) (lf 6715425585324827770924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1504262753983479878) (lf 1130522263792844822) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 9372063017957968363702) (lf 878300894926897196)) (node (node (lf 59926403915789) (lf 95663954591790) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728715) (lf 1130537662458789992) (lf 1728715) (lf 1728715)) (lf 141304291885304) (lf 1135007169977540662)) (node (node (lf 11437512784544503578646) (lf 1116992771199598646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15638257831) (lf 1044943972181000206) (lf 15638257831) (lf 15638257831)) (lf 3178821) (lf 1144052856904466556)))) (node (node (node (node (lf 1138821) (lf 95661806960668) (lf 1138821) (lf 1138821)) (node (lf 101717040857256) (lf 9372062982216054931510) (lf 101717040857256) (lf 101717040857256)) (node (lf 15638241449) (lf 140748494602276) (lf 15638241449) (lf 15638241449)) (lf 3424599)) (node (node (lf 12282159251) (lf 783718700582027304) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 9372081014206750490710) (lf 1614019) (lf 1614019)) (node (lf 16712114419) (lf 1153056760107286632) (lf 16712114419) (lf 16712114419)) (lf 98966985670684)) (node (node (lf 8486285992611741450374) (lf 1116987273641459756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990910679371776148) (lf 1130538757541249062) (lf 990910679371776148) (lf 990910679371776148)) (lf 136905775456473) (lf 810743601377476654)) (node (node (lf 130853629149350) (lf 1135002771931267118) (lf 130853629149350) (lf 130853629149350)) (node (lf 1990887) (lf 90163174998024) (lf 1990887) (lf 1990887)) (lf 3375389) (lf 139648916504640))) (node (node (node (lf 1409392645) (lf 1144013269854748700) (lf 1409392645) (lf 1409392645)) (node (lf 1548467) (lf 139646433083456) (lf 1548467) (lf 1548467)) (node (lf 16980484325) (lf 1153052357631524902) (lf 16980484325) (lf 16980484325)) (lf 3260771)) (node (node (lf 1564823) (lf 963862685005971496) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 138004547862536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69827109511283) (lf 13087014940)) (node (node (lf 10920940888539839889416) (lf 9150548925446248644652) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 122610110881991) (lf 138004548485228) (lf 122610110881991) (lf 122610110881991)) (lf 2072827) (lf 1135014320159031342)) (node (node (lf 12148170899) (lf 1116991671687970868) (lf 12148170899) (lf 12148170899)) (node (lf 7852564517) (lf 891820483057057800) (lf 7852564517) (lf 7852564517)) (lf 3309867) (lf 136352529055820))) (node (node (node (lf 2617434119) (lf 139646433034268) (lf 2617434119) (lf 2617434119)) (node (lf 8389107765) (lf 1135024762163740744) (lf 8389107765) (lf 8389107765)) (node (lf 17114718439) (lf 140753461166128) (lf 17114718439) (lf 17114718439)) (lf 3162487)) (node (node (lf 88255274414891845003001860) (lf 1144006672785342504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745161) (lf 137999849668622) (lf 57730333745161) (lf 57730333745161)) (lf 140204444672231) (lf 107213658636328)) (node (node (lf 15772000427) (lf 819750793988456494) (lf 15772000427) (lf 15772000427)) (node (lf 8120967257) (lf 1130533262130511942) (lf 8120967257) (lf 8120967257)) (lf 1720444884832075838) (lf 1116991674574110772)) (node (node (lf 103915996881045) (lf 9298122882434240004148) (lf 103915996881045) (lf 103915996881045)) (node (lf 7047274567) (lf 118753161773068) (lf 7047274567) (lf 7047274567)) (lf 3359035) (lf 138549404860512))) (node (node (node (lf 9887797121270128132100) (lf 138546787385372) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564855) (lf 138546787385420) (lf 1564855) (lf 1564855)) (node (lf 7986913395) (lf 1153030369411907652) (lf 7986913395) (lf 7986913395)) (lf 3359103)) (node (node (lf 30239724216359) (lf 810742497369554988) (lf 30239724216359) (lf 30239724216359)) (node (lf 7718232147) (lf 137999715532836) (lf 7718232147) (lf 7718232147)) (lf 9372058511608756486326) (lf 107213926957100)) (node (node (lf 90673421238057828838834188) (lf 95662746697774) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 2072797) (lf 1130537662727225452) (lf 2072797) (lf 2072797)) (lf 3293443) (lf 5100797987)) (node (node (lf 101717107859607) (lf 100062001168438) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577781959) (lf 738671705970737172) (lf 16577781959) (lf 16577781959)) (lf 3342661) (lf 92365419511836)))) (node (node (node (node (lf 1138823) (lf 95663954444316) (lf 1138823) (lf 1138823)) (node (lf 136351858458792) (lf 6443040832) (lf 136351858458792) (lf 136351858458792)) (node (lf 16040960235) (lf 1153049058962374692) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 14429905047) (lf 810740298346299432) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 9372081032898448162936) (lf 1613893) (lf 1613893)) (lf 16443662517) (lf 10939269148)) (node (node (lf 26940786663461) (lf 94563235102764) (lf 26940786663461) (lf 26940786663461)) (node (lf 1098999269854576788) (lf 138001997414448) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 141303956283577) (lf 107214061174830)) (node (node (lf 35737416622125) (lf 9372080992216517935150) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990851) (lf 882796790993436680) (lf 1990851) (lf 1990851)) (lf 3490077) (lf 6443040803))) (node (node (node (lf 4630683653) (lf 100062001020956) (lf 4630683653) (lf 4630683653)) (node (lf 1564843) (lf 1144031961552699456) (lf 1564843) (lf 1564843)) (node (lf 1135037413930598572) (lf 129754720993328) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178857)) (node (node (lf 303139) (lf 1144006672785145896) (lf 303139) (lf 303139)) (node (lf 126457193447558) (lf 17181925384) (lf 126457193447558) (lf 126457193447558)) (lf 66528440148023) (lf 138551552344092)) (node (node (lf 128105521160357) (lf 1144008871808598060) (lf 128105521160357) (lf 128105521160357)) (node (lf 135804116066455) (lf 138005219573878) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347516) (lf 98966985769012)) (node (node (lf 1482805) (lf 1116991671688036404) (lf 1482805) (lf 1482805)) (node (lf 15638241477) (lf 972886377069330440) (lf 15638241477) (lf 15638241477)) (lf 3178801) (lf 117660831105102))) (node (node (node (lf 13355901063) (lf 136347495530524) (lf 13355901063) (lf 13355901063)) (node (lf 12685058221) (lf 139646433230920) (lf 12685058221) (lf 12685058221)) (node (lf 1144045712696983726) (lf 1044942878038360132) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424633)) (node (node (lf 125905692598437) (lf 783720897457799212) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772246155) (lf 138004279394318) (lf 15772246155) (lf 15772246155)) (lf 136905775440055) (lf 92365419733032)) (node (node (lf 8633859947400709554314) (lf 819750796135940142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1558312546783019034) (lf 140750776918086) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 9445881521099734106302) (lf 1144013272338382900)) (node (node (lf 9002857885867424759956) (lf 1144013269855109172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449927719) (lf 140750776483852) (lf 7449927719) (lf 7449927719)) (lf 3350935) (lf 139651063988320))) (node (node (node (lf 10134659219) (lf 1144052852273938460) (lf 10134659219) (lf 10134659219)) (node (lf 2089151) (lf 117654187327566) (lf 2089151) (lf 2089151)) (node (lf 16577896691) (lf 8560262136579375169606) (lf 16577896691) (lf 16577896691)) (lf 3473791)) (node (node (lf 56628540203047) (lf 819749695282135084) (lf 56628540203047) (lf 56628540203047)) (node (lf 1990867) (lf 1130533259848810532) (lf 1990867) (lf 1990867)) (lf 66528440295513) (lf 963864889196724268)) (node (node (lf 129754989961386) (lf 95663954690094) (lf 129754989961386) (lf 129754989961386)) (node (lf 23623114840) (lf 140754334629998) (lf 23623114840) (lf 23623114840)) (lf 3514795) (lf 117653516058659)) (node (node (lf 135802505322663) (lf 100062001201206) (lf 135802505322663) (lf 135802505322663)) (node (lf 1908841) (lf 1153029266679037972) (lf 1908841) (lf 1908841)) (lf 3293511) (lf 810742494416699420)))) (node (node (node (node (lf 1597579) (lf 819754091852234780) (lf 1597579) (lf 1597579)) (node (lf 1007677) (lf 6443073600) (lf 1007677) (lf 1007677)) (node (lf 68726792478797) (lf 140748628820006) (lf 68726792478797) (lf 68726792478797)) (lf 3408225)) (node (node (lf 5972877321) (lf 819747497601056808) (lf 5972877321) (lf 5972877321)) (node (lf 11953940561512599404548) (lf 137999715434504) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 136905641205941) (lf 4832387100)) (node (node (lf 57727649128487) (lf 1135001672419475500) (lf 57727649128487) (lf 57727649128487)) (node (lf 65426915254295) (lf 138004682096688) (lf 65426915254295) (lf 65426915254295)) (lf 141303956054201) (lf 107214061289518)) (node (node (lf 1369129474381430824) (lf 819754094670823476) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7315726437) (lf 107756703318024) (lf 7315726437) (lf 7315726437)) (lf 3227941) (lf 139648916504648))) (node (node (node (lf 13221798021) (lf 5100797980) (lf 13221798021) (lf 13221798021)) (node (lf 2056363) (lf 1135043453861691456) (lf 2056363) (lf 2056363)) (node (lf 69826438291535) (lf 1044942872669356080) (lf 69826438291535) (lf 69826438291535)) (lf 3342697)) (node (node (lf 1351843) (lf 1144006672785178664) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 16844718092) (lf 57729259987013) (lf 57729259987013)) (lf 69826975162423) (lf 783718705078321192)) (node (node (lf 1044936279962468516) (lf 6715425586424339398702) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9076798001593970114710) (lf 1130531062973005892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131228) (lf 107214463942708)) (node (node (lf 11363716799950764785684) (lf 98962489573428) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15906676901) (lf 140751984590856) (lf 15906676901) (lf 15906676901)) (lf 3309875) (lf 117654187327555))) (node (node (node (lf 9740205152082650513412) (lf 136347495546908) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564735) (lf 136347495546956) (lf 1564735) (lf 1564735)) (node (lf 17248936169) (lf 140750777417798) (lf 17248936169) (lf 17248936169)) (lf 3219847)) (node (node (lf 125906229502117) (lf 783720899605282860) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495254455082893380) (lf 138001058529300) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 140204310323415) (lf 1144006675268616232)) (node (node (lf 59926403964941) (lf 95662343979054) (lf 59926403964941) (lf 59926403964941)) (node (lf 2056413) (lf 1130538760896692312) (lf 2056413) (lf 2056413)) (lf 141304359002361) (lf 100066497658934)) (node (node (lf 1499191) (lf 100060658925622) (lf 1499191) (lf 1499191)) (node (lf 108203214782563847118569510) (lf 12348424206) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473729) (lf 1144050653250650179))) (node (node (node (lf 1946329093) (lf 774711499716657192) (lf 1946329093) (lf 1946329093)) (node (lf 1441187619047702576) (lf 139646433230926) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2007157) (lf 8781695123058330501190) (lf 2007157) (lf 2007157)) (lf 13086818339)) (node (node (lf 88859811120685952352403462) (lf 9150404810258172526636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564352149) (lf 137999849750566) (lf 14564352149) (lf 14564352149)) (lf 1693419988264484952) (lf 107213927219244)) (node (node (lf 61026184060967) (lf 95663954706478) (lf 61026184060967) (lf 61026184060967)) (node (lf 23623114840) (lf 108856348868616) (lf 23623114840) (lf 23623114840)) (lf 3293449) (lf 13087014976)) (node (node (lf 9076653869361651925142) (lf 100062001217590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13282196222757368004648) (lf 1153040261929697302) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490125) (lf 94563234840604))))) (node (node (node (node (node (lf 286725) (lf 1144008871808172060) (lf 286725) (lf 286725)) (node (lf 136901614297269) (lf 1135007169977778230) (lf 136901614297269) (lf 136901614297269)) (node (lf 16712016103) (lf 101166076002340) (lf 16712016103) (lf 16712016103)) (lf 3293523)) (node (node (lf 1237015) (lf 6715398561528040243240) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1144031961552781398) (lf 581699) (lf 581699)) (node (lf 13724936103172250681444) (lf 1153049062452035672) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107213926793244)) (node (node (lf 100617059360903) (lf 94563235004460) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564237461) (lf 1130531060959739942) (lf 14564237461) (lf 14564237461)) (lf 141303956300009) (lf 1144008871808360492)) (node (node (lf 91277957943850287122169870) (lf 9298122879135705120814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1876163) (lf 127550328258568) (lf 1876163) (lf 1876163)) (lf 3375385) (lf 138546787147840))) (node (node (node (lf 1409359877) (lf 98962489376796) (lf 1409359877) (lf 1409359877)) (node (lf 1007667) (lf 6443089984) (lf 1007667) (lf 1007667)) (node (lf 13429720636300764741676) (lf 8560262118987189125158) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3539297)) (node (node (lf 10478020865789331144716) (lf 1134999473396121640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 47834057990151) (lf 138001997414408) (lf 47834057990151) (lf 47834057990151)) (lf 16443547829) (lf 117660831105052)) (node (node (lf 57727649128457) (lf 1135001672419491884) (lf 57727649128457) (lf 57727649128457)) (node (lf 12618104419557713690646) (lf 138001998348358) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9445854496202495295672) (lf 107214061436974)) (node (node (lf 7717969971) (lf 98961281515572) (lf 7717969971) (lf 7717969971)) (node (lf 7315693637) (lf 108863999754248) (lf 7315693637) (lf 7315693637)) (lf 3309863) (lf 10939531340))) (node (node (node (lf 4764803079) (lf 138546787123228) (lf 4764803079) (lf 4764803079)) (node (lf 8389140541) (lf 6443089992) (lf 8389140541) (lf 8389140541)) (node (lf 13503516619794991923246) (lf 1071975465952673840) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3178869)) (node (node (lf 29140078370853) (lf 9371909852132142661672) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 138004682096652) (lf 57730333745221) (lf 57730333745221)) (lf 140204444672243) (lf 107213658587176)) (node (node (lf 90068884478223274941366282) (lf 810743596881182766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401673) (lf 140754334285892) (lf 5973401673) (lf 5973401673)) (lf 2089087) (lf 98966986031156)) (node (node (lf 134702859493557) (lf 1144013269854961716) (lf 134702859493557) (lf 134702859493557)) (node (lf 1892455) (lf 101166075904012) (lf 1892455) (lf 1892455)) (lf 3408183) (lf 1144031961552699459))) (node (node (node (lf 24740957888517) (lf 1135024762163740700) (lf 24740957888517) (lf 24740957888517)) (node (lf 8523341879) (lf 1135024762163740748) (lf 8523341879) (lf 8523341879)) (node (lf 2105581) (lf 140753998643318) (lf 2105581) (lf 2105581)) (lf 3473789)) (node (node (lf 8412526037914533249156) (lf 810742495222071340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1504245711217672206) (lf 1130531059885998102) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 9372063017957968232630) (lf 819749693805658147)) (node (node (lf 90671650296583557193433100) (lf 1116988373153087534) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 2056403) (lf 1130538761970434152) (lf 2056403) (lf 2056403)) (lf 3162371) (lf 1135014320695902262)) (node (node (lf 11437512780695877238806) (lf 1135007169977516086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577847527) (lf 1071975465952673806) (lf 16577847527) (lf 16577847527)) (lf 3195205) (lf 92363272028188)))) (node (node (node (node (lf 1204357) (lf 95662612267036) (lf 1204357) (lf 1204357)) (node (lf 136351858475188) (lf 9372080996614564446262) (lf 136351858475188) (lf 136351858475188)) (node (lf 16712016041) (lf 1062950678135930916) (lf 16712016041) (lf 16712016041)) (lf 3473751)) (node (node (lf 14429642899) (lf 9297942731852075089960) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 1135043453861691488) (lf 1630403) (lf 1630403)) (lf 136905641320629) (lf 107214463729692)) (node (node (lf 8486322021408760414342) (lf 1135001672419377196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1098999269854691476) (lf 140754334040102) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 136905775456441) (lf 819750800632234030)) (node (node (lf 130854635823274) (lf 1144009971320225838) (lf 130854635823274) (lf 130854635823274)) (node (lf 1892547) (lf 140748494503944) (lf 1892547) (lf 1892547)) (lf 3391773) (lf 139651063988288))) (node (node (node (lf 2483134469) (lf 100059853537308) (lf 2483134469) (lf 2483134469)) (node (lf 1548459) (lf 117654187327552) (lf 1548459) (lf 1548459)) (node (lf 15906676909) (lf 108863999754288) (lf 15906676909) (lf 15906676909)) (lf 3309923)) (node (node (lf 1827007) (lf 92365419773992) (lf 1827007) (lf 1827007)) (node (lf 98531217821732469624815622) (lf 138004682096648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69827109511255) (lf 136350381572124)) (node (node (lf 101716168335525) (lf 9371909854331165917228) (lf 101716168335525) (lf 101716168335525)) (node (lf 135804250415303) (lf 138004682702958) (lf 135804250415303) (lf 135804250415303)) (lf 2089211) (lf 1144009971319816227)) (node (node (lf 16308936883) (lf 1135006070465888308) (lf 16308936883) (lf 16308936883)) (node (lf 6778560549) (lf 972885277557686280) (lf 6778560549) (lf 6778560549)) (lf 3391789) (lf 138551552344140))) (node (node (node (lf 4764917767) (lf 5235114012) (lf 4764917767) (lf 4764917767)) (node (lf 4094009373) (lf 1144031961552699464) (lf 4094009373) (lf 4094009373)) (node (lf 16040911023) (lf 140753863868464) (lf 16040911023) (lf 16040911023)) (lf 3252619)) (node (node (lf 88255274414894044026257412) (lf 9298275998224501112872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532535098123517960) (lf 16844718094) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 140204444672215) (lf 963862690173468712)) (node (node (lf 11745452171) (lf 819750794793762862) (lf 11745452171) (lf 11745452171)) (node (lf 8120901705) (lf 1130534361642156102) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529086) (lf 1135006073083625524)) (node (node (lf 134702322458773) (lf 9371909858729212428340) (lf 134702322458773) (lf 134702322458773)) (node (lf 7047274535) (lf 129754720993292) (lf 7047274535) (lf 7047274535)) (lf 3391803) (lf 138546787385411))) (node (node (node (lf 43433863536647) (lf 139646433230876) (lf 43433863536647) (lf 43433863536647)) (node (lf 17114325175) (lf 139646433230924) (lf 17114325175) (lf 17114325175)) (node (lf 7852679251) (lf 8560262135479863541828) (lf 7852679251) (lf 7852679251)) (lf 3383707)) (node (node (lf 56628003282983) (lf 9297969755648862617644) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839151123) (lf 138001058660388) (lf 5839151123) (lf 5839151123)) (lf 2039929) (lf 107213927022636)) (node (node (lf 103365704237220) (lf 963865983540854830) (lf 103365704237220) (lf 103365704237220)) (node (lf 17114587351) (lf 140754334613612) (lf 17114587351) (lf 17114587351)) (lf 3416479) (lf 13086851136)) (node (node (lf 135802102669479) (lf 1116992771199664182) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577781927) (lf 101165002260500) (lf 16577781927) (lf 16577781927)) (lf 3162439) (lf 1134999473395925020)))) (node (node (node (node (lf 1335431) (lf 1116988373152940060) (lf 1335431) (lf 1335431)) (node (lf 516157) (lf 139646433034304) (lf 516157) (lf 516157)) (node (lf 16040943819) (lf 101166210220070) (lf 16040943819) (lf 16040943819)) (lf 3440987)) (node (node (lf 963870385950048390) (lf 9371756729744811786280) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940561512800755778) (lf 16844423176) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16980582645) (lf 4496818204)) (node (node (lf 22542605918217) (lf 963864884029259820) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 138003205521456) (lf 1761367) (lf 1761367)) (lf 136905641238713) (lf 95668450951214)) (node (node (lf 35737416622121) (lf 819754092523339828) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990819) (lf 1071947978161569800) (lf 1990819) (lf 1990819)) (lf 3522845) (lf 13087014984))) (node (node (node (lf 4630814725) (lf 1135007169977434140) (lf 4630814725) (lf 4630814725)) (node (lf 2056383) (lf 136347495694400) (lf 2056383) (lf 2056383)) (node (lf 1957999) (lf 135252279214128) (lf 1957999) (lf 1957999)) (lf 3211625)) (node (node (lf 319523) (lf 92364211847208) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 16844439564) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 69826975260759) (lf 139648916504604)) (node (node (lf 101166412513444) (lf 9298276000423524368428) (lf 101166412513444) (lf 101166412513444)) (node (lf 9076798002144061571270) (lf 17181925560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436586065756220) (lf 107214463828020)) (node (node (lf 64324987412517) (lf 1144013269854912564) (lf 64324987412517) (lf 64324987412517)) (node (lf 15638241445) (lf 1044943972181000200) (lf 15638241445) (lf 15638241445)) (lf 3244337) (lf 13087014990))) (node (node (node (lf 13356032135) (lf 138546787221532) (lf 13356032135) (lf 13356032135)) (node (lf 16980091061) (lf 1144050653250650184) (lf 16980091061) (lf 16980091061)) (node (lf 16040960233) (lf 140750643200068) (lf 16040960233) (lf 16040960233)) (lf 3449251)) (node (node (lf 125906229469349) (lf 783720898263105580) (lf 125906229469349) (lf 125906229469349)) (node (lf 128656485138570) (lf 138004682096654) (lf 128656485138570) (lf 128656485138570)) (lf 136905775308983) (lf 107213658783784)) (node (node (lf 1417261) (lf 9150404811357684154414) (lf 1417261) (lf 1417261)) (node (lf 1827037) (lf 140754334302278) (lf 1827037) (lf 1827037)) (lf 9445881521099733975230) (lf 1144013269854871604)) (node (node (lf 9002839869819446395028) (lf 9372062981116543303732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986798663) (lf 140753058463756) (lf 7986798663) (lf 7986798663)) (lf 3375425) (lf 1135043456478969976))) (node (node (node (lf 945853788350218387) (lf 6420241649148895789096) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1441187619047702576) (lf 1144031961552699470) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577880275) (lf 8707836089169320017990) (lf 16577880275) (lf 16577880275)) (lf 3506559)) (node (node (lf 88859811120685952419553314) (lf 819749695416352812) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16309215443) (lf 1130534359360454692) (lf 16309215443) (lf 16309215443)) (lf 66528306077785) (lf 94564442800163)) (node (node (lf 129754989961380) (lf 1116988373153185838) (lf 129754989961380) (lf 129754989961380)) (node (lf 23623114840) (lf 140754334679156) (lf 23623114840) (lf 23623114840)) (lf 3547567) (lf 117660831105088)) (node (node (lf 135801968320663) (lf 1116992771199696950) (lf 135801968320663) (lf 135801968320663)) (node (lf 66527500754985) (lf 1153030366190682132) (lf 66527500754985) (lf 66527500754985)) (lf 3342663) (lf 819749693805658140)))) (node (node (node (node (lf 1335443) (lf 98960341893148) (lf 1335443) (lf 1335443)) (node (lf 516147) (lf 136347495530560) (lf 516147) (lf 516147)) (node (lf 68726792478765) (lf 882806693175001126) (lf 68726792478765) (lf 68726792478765)) (lf 3440993)) (node (node (lf 5972860937) (lf 9297978760649094119464) (lf 5972860937) (lf 5972860937)) (node (lf 125357547602052) (lf 137999849668616) (lf 125357547602052) (lf 125357547602052)) (lf 16712114357) (lf 13086818332)) (node (node (lf 57727112241161) (lf 1144008871808434220) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003847) (lf 138005084799024) (lf 65426781003847) (lf 65426781003847)) (lf 136904835801273) (lf 963865988708352046)) (node (node (lf 1369129474381414440) (lf 9297978767246163886132) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852597349) (lf 108856349163528) (lf 7852597349) (lf 7852597349)) (lf 3260709) (lf 139651063988296))) (node (node (node (lf 1105927) (lf 5235015708) (lf 1105927) (lf 1105927)) (node (lf 1126004373065187498) (lf 1144050653250650176) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 69826438291503) (lf 140750642249776) (lf 69826438291503) (lf 69826438291503)) (lf 3309933)) (node (node (lf 1368227) (lf 92365419823144) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 16845832204) (lf 40136939708425) (lf 40136939708425)) (lf 69826975031351) (lf 810740302842593320)) (node (node (lf 127555698237606) (lf 810743594733699118) (lf 127555698237606) (lf 127555698237606)) (node (lf 1777753) (lf 1130533261996294212) (lf 1777753) (lf 1777753)) (lf 9445872513900345131196) (lf 963869282075574307)) (node (node (lf 101716973740197) (lf 1116991671688069172) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443547845) (lf 1071984262045827080) (lf 16443547845) (lf 16443547845)) (lf 3326259) (lf 1117010363385823299))) (node (node (node (lf 1006739467) (lf 138546787237916) (lf 1006739467) (lf 1006739467)) (node (lf 4362592311) (lf 138546787237964) (lf 4362592311) (lf 4362592311)) (node (lf 1958121) (lf 140751985377368) (lf 1958121) (lf 1958121)) (lf 3375485)) (node (node (lf 125905692565637) (lf 9150368781461153497132) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495254455082893324) (lf 1130534358286712852) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 140204310323383) (lf 783720896249823267)) (node (node (lf 26941055082509) (lf 95662612414510) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827027) (lf 140754334449752) (lf 1827027) (lf 1827027)) (lf 17249067261) (lf 100062001127478)) (node (node (lf 65424633159703) (lf 100060793143350) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040927463) (lf 118753161773070) (lf 16040927463) (lf 16040927463)) (lf 3506497) (lf 1144050657881211000))) (node (node (node (lf 3557007381) (lf 774711500119310376) (lf 3557007381) (lf 3557007381)) (node (lf 175926223028272) (lf 1135043453861691470) (lf 175926223028272) (lf 175926223028272)) (node (lf 68727597867123) (lf 1153049061244076102) (lf 68727597867123) (lf 68727597867123)) (lf 136350381572163)) (node (node (lf 100617059377319) (lf 9297978762848117375020) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832836805) (lf 138001058676774) (lf 14832836805) (lf 14832836805)) (lf 141303956300021) (lf 1116987276527599660)) (node (node (lf 61026184060943) (lf 1135002771931119662) (lf 61026184060943) (lf 61026184060943)) (node (lf 843877) (lf 127550328242184) (lf 843877) (lf 843877)) (lf 3326217) (lf 136350381572160)) (node (node (lf 9076626847213796245654) (lf 963870382258569270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13282128667113555558440) (lf 1153049058022850582) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359055) (lf 963864884028997660))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810743593928343580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 136901614297257) (lf 1144014369366736950) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638257833) (lf 972867685371478052) (lf 15638257833) (lf 15638257833)) (lf 3359063)) (node (node (lf 5838659591) (lf 783718698434543656) (lf 5838659591) (lf 5838659591)) (node (lf 614467) (lf 9298276023513268551766) (lf 614467) (lf 614467)) (node (lf 13724918087124272316468) (lf 1153056759033544792) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 95668450738204)) (node (node (lf 127005875364007) (lf 963864884029161516) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443285653) (lf 1130534359494672422) (lf 16443285653) (lf 16443285653)) (lf 141303956299993) (lf 1144021519279570988)) (node (node (lf 104465350082726) (lf 9371909855430677545006) (lf 104465350082726) (lf 104465350082726)) (node (lf 1876131) (lf 17179983880) (lf 1876131) (lf 1876131)) (lf 3408153) (lf 138551552344128))) (node (node (node (lf 2483101701) (lf 1116991671687872540) (lf 2483101701) (lf 2483101701)) (node (lf 94905178124558540946620442) (lf 136347495546944) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980484331) (lf 8781623047872106397734) (lf 16980484331) (lf 16980484331)) (lf 3162467)) (node (node (lf 1279055281468424212) (lf 1144006672785080360) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 56630687883271) (lf 138003205521416) (lf 56630687883271) (lf 56630687883271)) (lf 9298276040563618513076) (lf 10939531292)) (node (node (lf 10920688686960707141640) (lf 1144008871808450604) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12618104419007622332438) (lf 138003206307928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1024123) (lf 1116988376039227438)) (node (node (lf 92487031301390908245950482) (lf 963869282075672628) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7315693605) (lf 127555697704968) (lf 7315693605) (lf 7315693605)) (lf 3326247) (lf 6443073603))) (node (node (node (lf 2617368583) (lf 139646432968732) (lf 2617368583) (lf 2617368583)) (node (lf 4094074925) (lf 117654187327560) (lf 4094074925) (lf 4094074925)) (node (lf 17114718443) (lf 140751984590896) (lf 17114718443) (lf 17114718443)) (lf 3195253)) (node (node (lf 88253503491431971867082756) (lf 1116985074618466344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 138005084798988) (lf 48933166948361) (lf 48933166948361)) (lf 136905775538391) (lf 92369916100648)) (node (node (lf 11745468587) (lf 9297969756748374245422) (lf 11745468587) (lf 11745468587)) (node (lf 8120901719) (lf 1130522267014070342) (lf 8120901719) (lf 8120901719)) (lf 1720444884832141422) (lf 98962489499700)) (node (node (lf 101716973625493) (lf 963869282746941492) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449944167) (lf 972867685371379724) (lf 7449944167) (lf 7449944167)) (lf 3424567) (lf 136347495694403))) (node (node (node (lf 42333143932933) (lf 1144031961552699420) (lf 42333143932933) (lf 42333143932933)) (node (lf 8523341871) (lf 1144031961552699468) (lf 8523341871) (lf 8523341871)) (node (lf 2105577) (lf 7969885260326791331908) (lf 2105577) (lf 2105577)) (lf 3506557)) (node (node (lf 8412526040113556504708) (lf 810742496161595436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1504262753983479822) (lf 1130534358420930582) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 9150697582724241866934) (lf 94562295316515)) (node (node (lf 90673421238059478307651620) (lf 1135002771931004974) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 2056395) (lf 140754334580840) (lf 2056395) (lf 2056395)) (lf 3187075) (lf 1144014371850010678)) (node (node (lf 11437512784544503480342) (lf 1144014369366474806) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16040911047) (lf 140753058463758) (lf 16040911047) (lf 16040911047)) (lf 3227973) (lf 92364211552284)))) (node (node (node (node (lf 1335429) (lf 95662746484764) (lf 1335429) (lf 1335429)) (node (lf 1116994424628740264) (lf 5100863552) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1117020816129425576) (lf 140749837729828) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490135)) (node (node (lf 12282159239) (lf 9371729708147047514152) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 1144050653250650208) (lf 1663171) (lf 1663171)) (lf 16980549875) (lf 100066497314844)) (node (node (lf 8486322024707295297670) (lf 1144008871808335916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098997070428668052) (lf 16845832240) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 136905775325369) (lf 95661806960675)) (node (node (lf 130854635823270) (lf 9298276001523035996206) (lf 130854635823270) (lf 130854635823270)) (node (lf 1990891) (lf 91262686642184) (lf 1990891) (lf 1990891)) (lf 3440925) (lf 13086851144))) (node (node (node (lf 4630618117) (lf 100060658843676) (lf 4630618117) (lf 4630618117)) (node (lf 2056381) (lf 1117010363385823296) (lf 2056381) (lf 2056381)) (node (lf 16980484269) (lf 118759604551728) (lf 16980484269) (lf 16980484269)) (lf 3342691)) (node (node (lf 14899724438) (lf 1116985074618269736) (lf 14899724438) (lf 14899724438)) (node (lf 126458200121538) (lf 138005084798984) (lf 126458200121538) (lf 126458200121538)) (lf 69827109511223) (lf 136352529055772)) (node (node (lf 128104447402149) (lf 1116987273641721900) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311441649815) (lf 138005085356148) (lf 119311441649815) (lf 119311441649815)) (lf 2056435) (lf 1144021519413788718)) (node (node (lf 16308953267) (lf 1144013269854847028) (lf 16308953267) (lf 16308953267)) (node (lf 15906709733) (lf 1044942872669356040) (lf 15906709733) (lf 15906709733)) (lf 3457325) (lf 139646433067075))) (node (node (node (lf 4765048839) (lf 117653516156956) (lf 4765048839) (lf 4765048839)) (node (lf 8389107757) (lf 136347495694408) (lf 8389107757) (lf 8389107757)) (node (lf 17114718383) (lf 140753998102576) (lf 17114718383) (lf 17114718383)) (lf 3277175)) (node (node (lf 99517413531813) (lf 6641611587432091074604) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302231115) (lf 16845832206) (lf 5302231115) (lf 5302231115)) (lf 140204444672183) (lf 92365419511843)) (node (node (lf 15772016811) (lf 819750794927980590) (lf 15772016811) (lf 15772016811)) (node (lf 16711885015) (lf 1130537660177088582) (lf 16711885015) (lf 16711885015)) (lf 141304358953199) (lf 1135014320561684532)) (node (node (lf 6936804533563976614036) (lf 1116991671688233012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7986864231) (lf 17181376524) (lf 7986864231) (lf 7986864231)) (lf 3506491) (lf 138551552344160))) (node (node (node (lf 9961593105863866925062) (lf 1135043453861691420) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564847) (lf 1144050653250650188) (lf 1564847) (lf 1564847)) (node (lf 7852679219) (lf 1153040265016705092) (lf 7852679219) (lf 7852679219)) (lf 3408255)) (node (node (lf 56627600613383) (lf 9371756731943835041836) (lf 56627600613383) (lf 56627600613383)) (node (lf 12470512451469747699730) (lf 1130512369127571492) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 66528440393833) (lf 107213927055404)) (node (node (lf 1062952877763674276) (lf 95663954657326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827031) (lf 1130537662861443182) (lf 1827031) (lf 1827031)) (lf 3449251) (lf 5235015715)) (node (node (lf 135802102669463) (lf 1144014369366540342) (lf 135802102669463) (lf 135802102669463)) (node (lf 15503777959) (lf 1098959680723877908) (lf 15503777959) (lf 15503777959)) (lf 3211591) (lf 1144006672784883740)))) (node (node (node (node (lf 1597575) (lf 1135002771930857500) (lf 1597575) (lf 1597575)) (node (lf 499763) (lf 5235114048) (lf 499763) (lf 499763)) (node (lf 9224444023324234301610) (lf 972868784883105830) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163)) (node (node (lf 1543675913) (lf 819747495990444072) (lf 1543675913) (lf 1543675913)) (node (lf 97926681079912863791333380) (lf 16844439560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104933028021) (lf 13086752796)) (node (node (lf 57727112241189) (lf 94564443062316) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426915254343) (lf 138004279394352) (lf 65426915254343) (lf 65426915254343)) (lf 136905641107641) (lf 107214061240366)) (node (node (lf 35737416605737) (lf 819754093328646196) (lf 35737416605737) (lf 35737416605737)) (node (lf 8929278100447367282850) (lf 140748628738056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789) (lf 136350381572168))) (node (node (node (lf 11074183301) (lf 1144014369366392860) (lf 11074183301) (lf 11074183301)) (node (lf 1466539) (lf 138546787385408) (lf 1466539) (lf 1466539)) (node (lf 69826438324303) (lf 17181376560) (lf 69826438324303) (lf 69826438324303)) (lf 3260777)) (node (node (lf 352291) (lf 92365419806760) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 137998641561612) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 69826975260727) (lf 139651063988252)) (node (node (lf 1044936279962468516) (lf 9372062976718496792620) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8191327264458147414166) (lf 1130512371275055172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436586065690684) (lf 107214463893556)) (node (node (lf 64324987297813) (lf 98961281613876) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443613413) (lf 140750776483848) (lf 16443613413) (lf 16443613413)) (lf 3162419) (lf 136352529055822))) (node (node (node (lf 2751537159) (lf 139646433067036) (lf 2751537159) (lf 2751537159)) (node (lf 16980091053) (lf 1144052852273938504) (lf 16980091053) (lf 16980091053)) (node (lf 17248936173) (lf 972886383511928902) (lf 17248936173) (lf 17248936173)) (lf 3539321)) (node (node (lf 125905424130181) (lf 783720898397323308) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928551710733) (lf 138005219033102) (lf 59928551710733) (lf 59928551710733)) (lf 140204310421719) (lf 1116985077504344104)) (node (node (lf 26941055131685) (lf 9297978763947629002798) (lf 26941055131685) (lf 26941055131685)) (node (lf 1810643) (lf 1130531064315183192) (lf 1810643) (lf 1810643)) (lf 9445881521099197104318) (lf 100066497396790)) (node (node (lf 9002857884217955877012) (lf 9372080995515052818484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986798631) (lf 972868784883023886) (lf 7986798631) (lf 7986798631)) (lf 3408193) (lf 1135043453861691459))) (node (node (node (lf 1220629) (lf 6641602578033813061672) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702576) (lf 136347495694414) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577880243) (lf 1153040265150922822) (lf 16577880243) (lf 16577880243)) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 7896026213243641315372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309182611) (lf 1130537657895387172) (lf 16309182611) (lf 16309182611)) (lf 1693419988264583256) (lf 94568939520044)) (node (node (lf 1433647) (lf 1135002771931103278) (lf 1433647) (lf 1433647)) (node (lf 23623114840) (lf 140754334695542) (lf 23623114840) (lf 23623114840)) (lf 3178761) (lf 10939531328)) (node (node (lf 7010591510958326464662) (lf 1135007169977614390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66527500509225) (lf 140749837615126) (lf 66527500509225) (lf 66527500509225)) (lf 3457353) (lf 94562295316508)))) (node (node (node (node (lf 1597587) (lf 98961147199516) (lf 1597587) (lf 1597587)) (node (lf 516123) (lf 138546787221568) (lf 516123) (lf 516123)) (node (lf 68726792429645) (lf 1044936279760633894) (lf 68726792429645) (lf 68726792429645)) (lf 3473761)) (node (node (lf 153937533648916) (lf 92363809095720) (lf 153937533648916) (lf 153937533648916)) (node (lf 1630279) (lf 16844718088) (lf 1630279) (lf 1630279)) (lf 16980549861) (lf 13086851100)) (node (node (lf 26940786647049) (lf 963864884029276204) (lf 26940786647049) (lf 26940786647049)) (node (lf 47834326425623) (lf 138005219033136) (lf 47834326425623) (lf 47834326425623)) (lf 9445854497302812360920) (lf 95663954444323)) (node (node (lf 1466419) (lf 9371765743541136310324) (lf 1466419) (lf 1466419)) (node (lf 7047258181) (lf 127550328537096) (lf 7047258181) (lf 7047258181)) (lf 3309861) (lf 117653516156963))) (node (node (node (lf 1006706695) (lf 117653516058652) (lf 1006706695) (lf 1006706695)) (node (lf 4362575925) (lf 1144052852273938496) (lf 4362575925) (lf 4362575925)) (node (lf 61029808201775) (lf 1044943972181000240) (lf 61029808201775) (lf 61029808201775)) (lf 3162479)) (node (node (lf 1400995) (lf 1134999473396236328) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 138001997414412) (lf 57730333745223) (lf 57730333745223)) (lf 65427854778423) (lf 92369916002344)) (node (node (lf 127555698237604) (lf 810743595539005486) (lf 127555698237604) (lf 127555698237604)) (node (lf 66526963769431) (lf 1130534361507938372) (lf 66526963769431) (lf 66526963769431)) (lf 9445872513900345000124) (lf 963869287243235380)) (node (node (lf 99517816152213) (lf 1135006070465986612) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443547813) (lf 140753058463752) (lf 16443547813) (lf 16443547813)) (lf 3391797) (lf 1117010368419266646))) (node (node (node (lf 13557383307) (lf 139646433083420) (lf 13557383307) (lf 13557383307)) (node (lf 4362592303) (lf 139646433083468) (lf 4362592303) (lf 4362592303)) (node (lf 2105583) (lf 140753059119208) (lf 2105583) (lf 2105583)) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 9297942734051098345516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124496039062568972) (lf 140754333892628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 140204310192311) (lf 783720904101576748)) (node (node (lf 59926672416805) (lf 95662746632238) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (lf 17249067257) (lf 1116992774085738550)) (node (node (lf 11437260579116744491030) (lf 963870381587300406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577798375) (lf 17180262414) (lf 16577798375) (lf 16577798375)) (lf 3522881) (lf 1144052854756982908))) (node (node (node (lf 3556941829) (lf 774711501327269928) (lf 3556941829) (lf 3556941829)) (node (lf 175926223011888) (lf 1144052852273938510) (lf 175926223011888) (lf 175926223011888)) (node (lf 68727597867109) (lf 1153052359779008582) (lf 68727597867109) (lf 68727597867109)) (lf 92369915805724)) (node (node (lf 96218610196615) (lf 9371765739143089799212) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443482329) (lf 1130511269750145062) (lf 16443482329) (lf 16443482329)) (lf 136905775554793) (lf 1116987273641484332)) (node (node (lf 61026049777679) (lf 1144009971320078382) (lf 61026049777679) (lf 61026049777679)) (node (lf 106994141370981130044981282) (lf 17179967496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301) (lf 136347495456832)) (node (node (lf 9076653869361651826838) (lf 9150548930943806783542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108807751456828358694338600) (lf 1153056754604359702) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457359) (lf 94564442800156))))))
set_option maxRecDepth 524288 in
private def p21102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190c2d445c18caa17022e6c6610b9916e633085b887b719b41ed43538cda0d4a2e1c66d0b8516ee32085ba8ad319042b446038c82193a177c65905dd16de32c85b68acb19642b243db8c620f6a1bfc62f06fd1806316837e8b9f18ac1bf43538c220d4a2e6c61306a50bbe30082ee8b7b181417745bb8c060bba113c5cf044d16e62e68226834f16ec0d345b78b6e069a2d5c5bd034d15a62dc81a6828b16ac0a240078ad2001a2b2c565000d15ae2b580069a930f9c0ec42ab80920aaa698c04f1a9107ce16081f2874f02ec69842f38a5e0bca064c3a701910ac602982b0856b014c15a44798a5e11e20a9c0bf02a5154629685508aab14b42aa45578a5a155a085c0bd0215042605e810885ab0a3c16a40e78176039a072c0bb01c9038605d80e081c702ec07144178a62105a29fc52b0a7d14f6295853c8a7714ac29d40df8176037a2a1c52b0a85358e1288cac853b0a2c14e41f580a207d2674c05119d133fe2968cfe99b30a2c66c4d4180420e3408542a987960a146a082a8855f0bc419a417583de0aba0b8c171045a05d26b0c39f07f90a6601982989a27046c6894d1587ce0aca64ec2691939169e2e985a69a2702d40bd8d1499d7344c1fe4cd186da33aa0fac0bd03ea33426a8c0bd1aa1357e28d83509a730fac69c429985060e7c14c4d5d994a09d218cc285063134fe141829881f302d407c410f80a202f40fa810e86330c641564615816a34fa305c3530c16195430a4d5b873e0f1c1fe4d5187da35426acc6390af7185c2bd805a9a5315f469483fc9aaf34a42be4d558b4e0dfc2e9862e9aa7014c6a942fb85f60da2212c161074a0b642124d478b4206620cdc0b50335172e33685cb044d331605a81191a8d17c6170806f05570f4417082aa862702f4662430f861e0d5c1894583855601be03785830be134461b1835f0669066e07b819b0b4334442d04425882210926a9c3e10569350e14281dd046235242f9cd430be5196e262839683e701146a241f183e207cc11e46298cb618a41bf410d817a0432325c6590c9535460f6810c9a9f0a0c01482989a9b053c11e4d4b805234f21ebc0b507ae077407c4d49816a0f6407c4ce987c633a2221c4110885351e0bc80f69a8b0a141ea8317055918ee31d85a69a87185c2d24d4187fe341c3194d3f82f603da69ec28307520a6264bc055192d34ee17883388c9b0774326463b8ba618ec1fd423187aa0c8415641ff8c2e15ea0fec1fd046207fa326c0b51a75160e32685829a770f3402580f8855f11cc28184e683b30a3415741d583b208ac0ea4cc580aa331269cc32d055d23b6122823f048223b269bc35b06aa09b42aa4d35899e3392039c073010516be32185ae9a670f2c1ff4d318782039a697c4731a5b0ef42534d2b84d207da694c5d30c750326059802d02c60322274c52d0a56158a272c4e5071613a2087c3ed021d174611385e10ba1349e0f18d258ce2171e32a85c69a47138c27081f5066d0bce17984788c8f196c3234d21817e05240104d1f802a0e5a155c28505553476142804f0559346e2ce86498c82192268cc0bd07d20e5a68bc5df0aed166602d85990cb615e22dac64d0b6934561fe80f71a27177c3194d118cb216ca2f6c05b0bda19642bb4d0f828e061a23ac3970a5e11d41b44d0d844e175433685ca8cbf097c13b456d8cbe15b430d83769a17097c13c4663848609e2329c66309ee15be2b78652852f0a0c14b4d09850a0aa2683c6590bd9341605980c88a67149c2994d03873e0b141ff4d01894614fa67fc37104e6155a67accf506ed337612f8cdc99fb127c247839699f714a4256854699f3093c211853699ef0de467ac27b19e7188431185dc8a8314ac1b584950a850ede295853f0a8211cc1db8396856f014c15b4cf18a5a13142aa835d08f133be1bc854b19db19ac30c45898caa162215bc28d06660fac15b4ceb84e21562674c0bd03d604c40864ce78742032215ac28d05693396136855299c706bc11e4ce1893a148a66fc1a903f13376122827a8ab314b42ac42b1851a0ac266dc28b017600ec010463f8cb218fa56acad506d133661e0803b053917a630b85e899af196c2cc42b1865e0ac2669c3e105650ad619782b485670a341594c97851a334a2ffcc970bfd3356296810f07d20fb42ac4cd387de0aca668c3ed0219333e05e810e999b051c0c64ccb851a0ada664ccc106f1179e0a3842f02e515fe2f3864d0afd17f633685fc998f14ac2a045e58cb61792662c3ef0219181e33686069987163430d45718ae217fa2d6c6610b593306649861a8c1f188c3074cbf8c1e188c2e44cbd8b8219542c745538a5a154a65dc5e50cb618d24adc26104ce256a29ac481049614d265cc147031132de13f8666996b10646574cab849232aa659c21703c532c605f80c1047932be0a38172995b149c29a4cab8a4e120429a4ca984ba189a653cc9904f132962eb858d8cc21632651cc9904ed3286067825302d916fe33085be993f0a3c1488368993b06a464dc14704a608f2053c0a3014d326664985d68c4f06840f145df8cb216822bac5750bbd159e2b3862706fd325e32186728b6319b42d84c9585e20c32649c6610cbd19ae336866a9923094c0b74c8f86fe18cc32c86268b2709ec2b9c66b0cda175213fc5730b2509f613f821504f932360518243014d) (ReplayFast.packedGroup 6 0x126c2904e5988f6075a720c4dd1c8103fe07f818a8cab32c432a823c9c9f097c7274e57810a03a40f24e55994a09f2729c2111ca3033c09c4e4f84ba254a726c1ad04790e0e1c1838109cd392e11e8cb102960e5a724c0db02e1006600c80949c8f02140f141bd837a08f2722c645090d390e1b882730ab1390626c83969c7f09746534e3d8aea09e271dcd6300ee11ec1874e3984d608f2708c253019e38440eb4e37872e38cc08381f89c6b06a46b94e338992134c1cb430183520c02718c0cf027d38be12980db028e05ba716c449089a0e5a677c52919dd37fe1e68dfe9c1309146f742dd849a0b722f6c2c10bd917c602485f08337046c0cd4da7873a3822675c3ab19d535961d98d649b3b09246ce4d7384a6369a200c1231ae5011e02384008b7b0a242de42ef85120bba2ddc2890b7516de05c85b6834f02e40d345ab817216aa2b4c0b90ad1051605b81449be309346f84d9184ca3642709c2551c2538ae12880a881c30efc0704d4b858e352a019c0331a7935f61da8d7c8c63046c3184d39851a34e2118c04d046119b601d866c8c5b015431643a780760e9a714cd5d1be1389e13c8ca51be13896124834b06ee330c6ce4da384a2163464980a71b46358a695c0fd1a55388e13084ad1ba209f2710c40d0c85387e2278e1d8abe33fa70dc34106f538661bb8ced99da15226c1c2691b05385e1b882730aa9385667983789c27125c29e4e11846e08ac067816e9b2f094c10480cf1b2e369a707c271089e154a32dc27306e233fc2aa844b0cb5190e0678209027d079e139864283cb079c10e81e48cb3010c32c4d7f8bca35fa706c3df0a16103a705c34d06960d1c5234e09879213bc1ff4ceb836e032a07bcceb01ed381e24a853e8c470e7c16286229a0b00d41d68d049a3f005c68f4d678262359a702c39f1c070f341fe4e0189be08022c1c2e10b0515ee2bd86168b330eb401a85991a0937fe1cd811d07f937f612885369a8701546a1463d804618f26fdc17b1a8e18526bbc59b1aed37e62ad853e8913122423c45ed808a17b40f94df5805237d26b9c0451ae501be02e82e100dd160e02485829aef04846bb4d7188263462694c3c909e60ffa31ec0450736049416183cb1add16d61cd812505860f2c6948d708aff0b642bf42978c7a17a414b459b8b6a166a6fbc3e3021516860bd83d3008606642d080f69beb016c6ab8d609be70d3c19a4cf9824233e430845e186d609542f040e1839203826f8c06901510b7603482dd015137be65385369bdb0dbc26a8093067137ae12e81df04f237a62e385d89bcf023404880209bcb14a405185cc9bc705340c64de18856109c1cb4491892212841cb4ddf9b1a377667683768c1b15c43064ddb99860de26ecc0fd0315375612081931ba9063e266836d0aa9062e0c782330315375e2b686049bab050c0b442dd859e0b726e9c44f04e2155a6e8c5730a91368e03b8da29b9f055c0dc4dcd842e077a6e5c4cf0aa9372624b853e9b8f04146954dc58ad618026e1c42d08520e5a6e0c2611b5536fe13085489b7b10d41f984689b770a7c19a4db9819e04d26dbc1a903a536d625484f987e613e2651cca31959174e13b8c990a6d0b6e2e982da9a4b34942a44db3859e0b6a6d8c3e9021136be2278271031936b6335854a9833045460c46578aea195a6d5c4ad0a91043e087813c9b53094420c85369b4f033c0e84da585e20cda6d1c47b03a5368616782e6867f0cfc1bd45ff8bfe0b8a65fccbf0649367e220854a9b3b01f40534d9b8a9617fc1734d9983ae365e11b816e9b2b15bc33842f985f20da26c9c2a10649364625e85489b1f02240f14d8d84ca12bc2a44d8b87c6042216ec2dd0bf216426c4c4a90a91174e2e986669b0f0c2401c862e81bf00dc06f4d85810a12a40fd4d8381fa061a6c0c3a107f915ee2bd85a49aff0eb43304d7d825e03926bdc05103d604326bcc037077e07340724d77874200b26bac5d704f116d62da81989ae70f2c1618027074235ba6b8c023007e016a6b7cd2900b535b61d5802c8c2b0f4c30a4d6b838e03926b4c05319a5345e68b80f69acf0f846b2c51d081d350e1f7810a805b00b40ae8d049a470e041594d1384a632ba680c3b501c533e666b863507f9066e0238179079a066a673c10d0216039464e80e299ab0f040724cc5846605ca336c3c101c5198601a8d3e8cb30f3408e80f6860309ac0fd42fb86020bea18cc04d06310aae1bb85cd0c3501be02482ab02fa01ba31bc4c30c0618da32ac14f072d0df665d837c8c9f1274184457f874a0174017816100d615fc14b440387ce332a200c17901ed0df6201837d0801190e1b880ae8c8308dc1004631808e05e41e680f68be717cc698462f87720a72316c3ef199518ae1f68d228c470f346894621817a335230bc0431989184e0278d4284630a1411846118166339a302c52719f117862958d00819b02cc06640c78166031a065c0b3019502a605180a8814b028c052429585060a5214dc283053503ee05a80fa855b0a1415640f7816a03da07ac0b501e91536294854c8a9314a42a445478a52151a29ac5270a6914de29385368a9714a42a54299858a0a622cac5e10b2917ee31186208ba7188c2fd45ab8ba616aa2bec5d30af916f630b85bc8ad7185c2b545818c2e16022fcc6430bf117de32185f68b53)) (q (ReplayFast.packedGroup 6 0x33046b14f5983423b927abc2451eab09847a9ce3d06f13d461228f4e9c7b38f431246538ca63a227a7c2791e3a17727a6c3e103b13d2e1bd8cf31de53d062b08eea9d3308fc13c4c3b84ce386261ccc3b05920b0c61c4e69840a3a62714c2091cd1367e1218e2899d7099c6cf42f7806233aa0d8c1b105ed36b6132894a988b090c7a04c279b5a0dda60bc26104be09744ac4be586960d044954bdd83a20c1c0e74bd7982e2f5c5f2817b17b9305e6138c45182d3d261278cac9e8f09340544f458c0a1fda714c24d1c51350605e8d409e8737c44784f41981202a279fccb70c093cf66d1823702e53cee1f783969e7307d419a415182a2105a62ccba305762e9261dcc3b057a30fa5dccc53057a31625d9cc67175b2eb45d98bb89e6f2e7c5cd82bb17390c361b1835906193c7e78f867499db33b41bc4dad9b5a186279ac26119ed3cce1bd8cf304f93cc608e8afa9e5f09846774c3198622c3a714c2511219389e1268e2698e710bc2a14c31954204945944b91972230c2636c2430151319e6338c6d057a31ca5d9c2bb1765319e16182c918cd03ce12280f29a4b0eec21941e99a4a07a260fc24d032e38a25c8cc1f1e5e046c5c84f2f983e2e9a793c0bb1e4d3cb612f872a839b33640e64f21838e3c8217fc4a503ad073618581cd06110be617f82f89e57094c0e94e4b84a6392a794ca1d121637c44214f27817a04d2792c58d1be136661298d989e47091413c4803848609041228802837b07040de4c31982a2e6408e8c309e4333640e4830e9e3f17ec1bc4c2782fa05e46134c4582fe3112651c24519452f2e5e58163180d078612e81e09e3b17ec1bd4f1b869613ea00cc341069628ba009c01300313c666f88ca51d813bae1b58eea9e2f06440a181829e2b0dac67e853e9df709446498efb0a6d3c4e1df84a69cf7082473d4f1184e63a540c780949e1f07bc1064ee184ba3b82786c36b198d3c2e1b583089933326432f4d959b2a13ea60dc11d18353b1e1328ec69a770dbc69d4f0982fe306a6aac23f037503d605a8d5501e93c1e12285369e0b11ec28f447587d611d2781c4a909ed3c060a182470b71395672a8d9c9dff3a446f481e49dfb034c0b84ea788163a9a77dc41902e1398e1a38e629dbb092403e8edd1b3939961308ef69a1f03f41348d0e88f3098473242f785ee11e2693c2651d8e12f40448d269bd706846f54ef9847e3bca77bcc091b393bd605d80bd026d381e1b58e069dcb02247724ef384c209e2778c5d50cd636aa777c25d04c2281a743c26d1d0d3bb61f083969dd7125429d4ee98ab63a5275ac26b1d6934ae6c182371a553afe75f858e9dcf157c74a4cab99563672772c265097a349c6c8415782ae089a072c3b501c9122e24582f29dc70ed40b84cab8b2a19a46554ee199523b7e6f48274996b09446498cb50a6d335601d8cd49dbb163c2e081b89db702244c04cbd997a06ea76cc66704fe3672299c2510a6638aa76bc55d1ce527f676a89fd140d3b5676a8a8f09662a1276ac4af097a2a02769c24102cd3b462c58ecf8cd61522766c25500221244765c1d3006e0742632c4e518c9150e12a84a306d6150a6e3c3b5076207521c7c38f0712139a047c08f1b8d399673a854a979330cc60281631791038e0e78e6501c53b26080818a9d8f12f42a64d4d8a623532045c08f01160082762cec300a301440c34e4d8a5e3932761c18d030e0fa40864df984aa125c6fc4d8f8966363a760c24104f53afe2c4809e9d2709ac7494ebd8f4a1ea40104dcb84da372a732c1cf077e074a730c053012938e60d48e389b8b07441dd8e6082d339940b440f384c209ea078c0f301e23712759c2671d6532561a78c949d770dbc0574eb9899e07ea75bcc991ac53ad61b78093015d3ace6cf89209d6309fc33a41659cca0592299c5950a653abe1b2835b06153a961b88c9e98330f747524c09994a09e25c5cb8b181230645cf4b8b971604740918c00876f14ac70b8cff06e20f941db41159742306c08a8c0a97172e2c08b8b8e8863094c25084310a79307e0928119183d3ab612880a69d5711ec0e842f585ea131c24681ac94072efc0908b8c93fb280c25689fc9d532e5c5d0811b177d3a3e1288e8e8a6719a42994ea7880e0e5a752c3df0ab13a8e0e78ea1846e05b274fc2671b5506fe0df823c9d3b170c2c54e9b81d62e4274cc1a9099e07e274bc4a90a993a562678e16993709bc64d4e2f885a38ba749c4d5012607ea73fc1a91cde32742978e7e9d23097413c4e8f814e358c72cc0771cb13a3604484bd03c9346e68d84868c430dc413986209cf339e45024e8b846e075a744c24519593a1e26f85589d0b03a40c54e83848609043ff4e81885e1584709412781d6049a73fc1a9193a09a42988e369cfb033c0b84e7b893603540ea465b99fe111c32d43b7993e0eda228c27108a206241f68e429cf32324075898a9cef10d42548e429ceb38f433b4e5d818239726d7c1471b5d39ce2278cfe9ce314c40a5823c9cdf094c06d849b03a139b61f9813c9cd7157c69a4e69881a033c09b41ab8356326a733c251014e32dc6b14dd59baa39962d785908217014408546218c4201440574e638112027a32ac237045a19520d6c1ad08f139860e881d3006e038a37dc6f70df60e5a72fc1ad091a33c2668c4cd19a139760d580209cb7) (q (ReplayFast.packedGroup 6 0xfec31985df01f2076c158803b15c207745a149558aee2c8a1f5c0fb0736336459e8465168907de2bd80fb87d60b2405d80fb0c7a0b1454e852f0a620a341cb83e706c20d6c1b3847515622a9c011823504720ac454c820103ba2ab454e823b046a062454f811b12a903ee1f582c505920efc1dd839f050608d411c8d23007a014c02a8a99153a2a9c5558aaf152e0f340738aad082205fc07d8ab10b4a07dc01d40fb816a11ac0ee837f0b4e03ea1f5c71707d62aa238bc0bb076a1c5a1f5c2c7004608ec11a8b57165216945b282b115ca0fac1898b0503ba039c5b08b17031204644aac17b11090fae2d282350472325c100403b8a5e14b41f58f708047008c64b803a929f117c5aa403b8076008c0968b248c7b14c4297828d1e75185e22f8ab28077008c096803b154115e6519844112c1001620d80050c5100ee011812f007604b4594440788be2d9a01dc023080e00ec0968b0f0c5e2af431e8b2a880f0b0c1e58045004604b40888df516450ad6297852d07da1382011c111080e008c15a8a9d19b22bfc164837d1602358431a85e5056a008c54e8cd90afa2bfa1bec2c906fa2c0c2bb8b090b4a2c2c2bc8da68b4b14bc296850f0c250df614682c90a620d9c1b0835b017616945858475077e2c246a584f506f91696164839f1a5215e631a85e50af90ad601182b5153e15e431985df0c622a5a023c52f0a56011a2bcc2b50af215ee66c8aa28af30ad401183cd02220e7c2bc8aaf07f604442bd8aa70a5e14b427684ef1562169415d8aa50c270fac19684e08b4b04446b0457b89ea340a2bcc2b500460f3420381110a5e14ac0e48f130aee3dca15ac2b50bbe18cc2d185e50046101c088857919b2169468e86130af62d0427a8b388c270f341fd45a58a5e14ac0e48f130a262d142bec39f0af515e666c84070aee0ad42ef86330b46179401183cd1a3a15e42bdc2c91a9d15e668e81110a5614b41fd84ed0ac62d1215ac0430046044415a82c9058633645888b370c2a039c59f45778a5e14ac0e485171e250ad60118407022214bc2958cd9056a07247898513168a00a425542b58222101c0118cd9026615dc31c81ff056a0444203802319b204cc3188ad08aef34740888e0282670f340218b11005212ac58e813300523562255c39f0a5e14ac0e48f1309da34fc65d8cd282670e741fe40f587fa355c7b1404783923c4a011c40702662c5c5548b05008e03d47b283c50046169430b8ad28047010c01140f581ea011c203813315522c140218b17022214c411d82350a5a2cec014818715a6114c1e2857a87a717d42be8f6281eb011c20381331552044407a42b580523d8a07acb0500862c5c5b086150b4a008e0ff80231581011e023840702662aa45828b17022208ec11a8cd916763d7c1638b5701ce06245b0817b160a0f4c14182350a5a08e41588d3915ca08045b281dd12aa25644a784ab086e2d9c07a83a508ca2d7a073c531047608d429683e7030e114a023c40702662c1411d822f0412011c57280e7056a2cec01d8f77074d0ad67bf8aa881cf08240998aa900862c5c08885310a5e02ec0738b3b0052016c2bc85770bca177c30a8b610c262d2414682b48c27184c04d8b650a1e2d5a073c3a71eea2d243098f7b16c9011e2038207041204cc5828aa9162e04447be8b3b0052011c7c080e71ec60a345548043022214c429780bb0af215dc2f285df0c2a2d8415ac3e7072e0e646a740e7858e2d5c19782b51cc20e0400680e69f0304442038133155208247be8047051a2cec0148b0500862c5c298852f0176034c1cb83e716c218542d281ff1ec63dfe1638b670a362d5a023caa9167600a45828b1716923d7c1ec8ad3008e16940ff8f629efb3de41d34f7b8a122d9a7bcc03b047608bc7bbc62f02e53dd67b283e716c205540218dfb162d17ce297852d09c2138c18a81db0be53bb62568b768be717cc2124e6d88ce2aca38bc5310a5e0a3477644078e2e2c8c7b28e6d080e2ca238bc13d15423dd459282bd01760ed42038b0f15fa14c411d852f046a0e5c7bb8189165a05ec38b4f7788b62cd27bac5310a5e02ec1468e6d16520ed47764f7389da340c5534f71865a13aa7b7c2c305922cda7b6c39b07f53dae5a282bd15653da62798b329ecf13cc5934f658a6214bc05d828b07820e5a702cafd1c0a2c8a7b0cb691ab62cf2580c3cb079a2c027afcb4916760af45544d1d873e0e745a04bc782be2f1a669c3cd07fd03de1e680f698c70ddc305ccf31d2117ae1308f508a1700a41d28d3e819b00c41d580cc8a0b14145db8c6b058e31da282c50517760af4637450585720b045d844ff88121434285850509fe17ac14e8c5d00122ea41608cd318b517ae28685051752142c282850d18ba182c28685050bd60adc62d45eb8a0a143463185eb1841318e20681f48bd714342828c630aee177c1ec850d0a0a17aa631c045179e30dc011c0231ec117ae5f08617186d13fe282850d186e31542858c5d09fe318c5d48d4b0bd615f40148f5f1ec6308468e80450082316c15b8bf69a3b016c0888d1c9ec7010c7b0c11900b5182e04d8bf6864f182c1934d1d813607d45fb442587b2347214bc2d9005e0a5c2124f5f8a1a141462a850b1ebe3172079c2611ba203ca73ace751b7d3c7e78f8dbe9ebf0b1c5d44f5d87ee01641664f5b86e6) (ReplayFast.packedGroup 6 0x31ac28d8c5085b70b6c6fe432d8b1a324c71582d91bf90c861a583410f7d03be3ca837901de0a2c30d83098b1a324c71d8eac853332dc6fe428188f601dc73340ef85320c5419e878f0146149c3ca83770c3616346498ead1c5637c46b18dfd00ee00ac16b80630dda106416c841f0836173417682eb08f619ec140801f002e0044145801b06a236742768737090e384468986450d8a35042b380ef0ac90a6619e878f0cf6028c2938281003e005c008828b00361e541bb861b0b1a324c7568e2b1be2358c6fe807700560b5c03186ed08f6106416c841f0836173423680710b76173c0038d9d0e6e384468986c51a8203be02b80ef17250a5e28a84a6852b118c0b841f780ba17c20bfc0bd072e347c0088ce6826730e479b40f782c237ea016c3ab02ba166c01640f589a20cd2002c32d000901be7b38f6916b500ee1288ca71bf900be7588cea8053010c08c8dfa804704741e680f4800b0014014802315521c5c55240238052001401181f71691008e014806f0e2e2c5c0178b610076008c11d8235192e03e4582406f8e2e2c5c08c8c97160900be0148717080d00a60178029167e117c5a24029805e00a430b8aac805300bc0028029129e2d32014c02f00520e6c01d8023026601bc07b8b6f073605fc5838dff0c6a1794285417f8626076c0f68b71079213bc23583f90c66192c26183150c5903de298852d07ce114c0bb8c9701ee049479840f780760df402180f6826700bc0738b2c80672c9c27a8b2e805f00bc5878133006501be0118d7900dd04ce01d8a9f192e2bec08e813280670014589402f805e0f1c014839b007600cc551812507fa18cc2ef863701c305ec32c403380520e6c01d829702fe2a5401d839b052e10640928d5b0c6a179401d8023047608bc0b980e1158e00cc55b81c701bd05fe01d83f31862356c319863f0c6a179401783c700521044011823b046a142c14a844502fe110a14ac17702f6350c54e417f886a110464b8189111100be014839b000a00ec59b8297157d00a60028029169611945aa4029807614c429780bb051a1c5c0148b3b16be0eec560863d072e2c5c0178b05078a0f9c5b0817b155204640218d171ec500a614685310a5e02ec01483e7072e0eec22f8b6c81cf325c07340298052325c0238afb023a2a7a023c11b024a2a72014c29502fe00a40238b68805300ec6ad86350bca011c14c802915550a661cf803b1a7d0a5601d8023047608d405d8b3d167e2c441dd863d15fe03e60c480f882ff0a3401d853106ce0d841ad80bb02fe3d846ad83bb158a18f423a802f160e38145b884ab1b4e2dba0bfc17f16321194590417f8c66177c31a85e5051a00ec011853106ce0d841ad80bb052a2da41dd8ac50c7a11d40178b0716e2193457382b116b20a6469e817e852b325c11d822f046a062414a846502e50a5601d802301f22c32037c5771d5d011e298852b1a490016002833d00460fac002833d0af5001629680230076001414a804700de30c214ac8b3115a0dcc30c866b1b7e227a02acafd023a2a82023c047000a01545bb82318a3613a202ac055008d083e297852d07da07b427140558a1e13a42bb835b06ca0c44287806f0076008c30981c70702083c0f6805515522c142f98119162d01565598b0d023a17ca023c00506b60d945ad83090a06011a002c95507aa01bc01d802306b60d941908577000a2cec02a8d1d07f218cc683823115c22a8c1888613070235ec57f811d168a146c4574005875201bc2c180230aee0f54142835b06ca00143098310800b0e7c01d802307020eec6bd8005155e2dac5848d4f197637fa002c39f08d613bc1fc86350bca191c2be8d3f052a12140028aaa875301bc2c180230aee0f54142835b06ca2d8c55483a908d625642f183110c260e041dd8d7b16be2c1405a85670822101c5b04959875200ec6a7458389520a7c1b083650676160c6af8b668b070d8401d84a906ca0a7c19d83d5073e160c1fc86350c66179468382310afa2a622c1cd5f0b050c86254806f053e00ec011836106ca2d5c19a8aa712d62b8c1908959115525ae59c806f16ae2554553803b004625641b0829f09520d9419a83d50a5a358445988ab0c6612f42ef8d31112e07ac5814959824a2c524aac95500de2ca24aacb2300de30c41ea803b1ac218d42f2857d1541160e2c1857e8c2700dc6b545838aee2cd22bfcb6709de2dd22bdc36506b60c221f5cd791d5d05fe5b78d7915b901be22e82350476063401d806f15762b1455a817d05c225aa037c023076a117411a823b031a39b401d853106ce14bc117836106b60d9405d846302e634040088009072e37dc1e2806f16362b5459f857f16d101be0378afb159a01740bf858280df01bc565811901f305ec444403b81f2336401d84671ed500ee01d80f903ef119c5aa40f981f200ec1968f5e81f73dbc55282bb154503e607c82c3057615ea07cc03b154a0b241968b36807707dc07d871700762cec38b80bb078218f458280230cda2c5c08c8f74807703ec16583eb01f200ec092811d0c2618de64b8afe8c2702ec1e0863d15f503e607c832d80463de433640f989da14bc2968b3900aa184c5a1405589da13bc5918047168100ee66c8023167225545a0803b15fe0c4c02a862d03b6345418a832d167e2d0c1e383fb08d618da01dc3cd0086)))) (q (q (ReplayFast.packedGroup 6 0x3bc177432d99d60cb20f4c1a103d11aae5ef8f0918951a86206813c8d131a8435b8ceb0d1115b62b68536888b08ec222430986120bba2b3c00502d90c2607785670f1a0c2422c83790c3618942c685750b36094c355825f04ba1cbc3b48147088a3272355c78d0cc61ada2cdc7b10e0e37c435b45678a5210d47978cef06f21db410f82650c32186c3ac866b0bfa151c3b882cf05c6173418e8eb50ee90c2618480ef086a159c3c08f2f0fb9159e22f80ef086a0d2c1bd861b0b1a1acc35585670b36367479786b68d671cd471286968613116422f83091dd61aae07784351e5e191a184c6ab08ba117c359833d06121e1c22e845f01de10d43ce8cef06f2085430c861b0cd6324c2a38cad09523c12359c6ab0d2e160c00d874e8d5f099467746ab88b2117c775469d97621a745db469f8d2e1bac6f8876c8d3b0aec5df4445800a05ba1d4c3a908891a4612a8dc88d1b03ec7af467b9bb637c2327c24d02c202a2323c7e300361ada31fc01f00220a2c148864f010518f61228cf48c6f08fc74845019bb63672196c68900361caa077c0ef0abe1594099832d0a02385a099c13306f90cb6077855f0c2e0cb474a8636865b0cf4077855f065a0a2c14883750c361634646807706220d541fc4637802e007c04a828d0d421a743528691054202245fc4565803e0044145829106d612542b246178abe1412309c5f30bef0d2c1bb45f3848a38f22f1c1971d81159e12b842f1e1903be196852d01de159a1b3c6af00361f62077c0ef06d60df2077c13306ce0dac077861b0c4a16342f185750be61acc34f82451bae0ff413c86850d22097c64e86888be7006c12180a90f5a3a4403487650e0209e464e8f2c8be31a8400d87b88bc7163464985b30d1a1abc29a86b28b67006c646807d0e9d166e39c86e31be21a32196c32d0acd16562ae85e0865b0dac196458386ea15f66618d9c8af7068476e457780fa027a2b3c52d1d4915962f080830621140e12b842f0a790bbe35582ef0ef6090c053858d0bae09e4281825f04c21c9476b87d28a1703140cb8c048a07140c3e7450584e6063a255c4ab17722e9a177c07705dd114e130845285df1aac03e82ef0e9112161388cb885df1214177450380361aaa27ac25503a5138e0d4826d1d7112ae62c82c305923142242c28b0522128c1b5831088eb11ec7814453847e3bc47794443994a029a1c9c33d07260dac1fc86ab0d661114221845301de18942ba86891a161a5a229c2450d2d111634f86b31bae1a12221c69f06d61acc355833d051a0a2c221868d04961204357834f06fa1a941bd861b192614dc35082a118d60b645e944438d560d6c64e86910d2e101e1228c6287fb091474843f9867a0dac1ad801b0f9e0ea41bd86190c361894335858d0aea36743a783f90e56374c64e87e30eca36346c887d9069e1f0a1fcc01b0f0e0fae1218d0a8753006c3d687011be2330c1bd43938726327a1cfc2611c310e4e295839306f90e6e0918ab287270a345aa828b1ed50e4634886b71b221a921c6c42305b90e161368e6886fb1e6400d869c86cf0d241a687c8865b1a5c00d878686130a2c18482b9057e31c2184c28d051631ac1628c7c85df006c3e742cd82be3412099c28b051a04cc0cc84670a09066663382c105960b1c6344133859a119c0998198859b0a2c146850482670a341458133033b0ae415f8bae82ff12540bf4199851a0a2c5d6417f85160a4478541339756046e1628bb481df0cf41bb401b81de06640ce86d500b2004400f801b002e3af41c8838d070a0e4c14582cd00d21bec3da811b08ce118c5d882d91781046e36a8391071a0e141468393051604cc17780fb07ee048408d87c918b20c245c6817f172d0c261c2828b08ca144c28d81710c260c3a177cbbf176a2e1422f82e117790b36146828b16f62dfc5bc82bb08ce2df20cec199033a1f246558749059a11ec6b1866704fe3ab403b87a907220e341c28017072637c437d8253019e328473e8237028e118c0e78e510406333a166c391071a0e1400f801700220e4c00d8ebd059a199c13f8ead1be201dc37d8253019e3a2c65042cd87220e341c283931bfa181420c8e7d0df50a6614c8eac833b06641c8838d070a0e4c0ce8ead0b2a19a46b18dfd08f6106416687491b2e1bec30287a8859b03bc128828d003e004414581b301060b345c48bf5057a2fca166c55f0fa639943bd419d8332067424e807d0e91067603b8391071a0e1400f801700220e4c00d8ebd00fa1d2410481d5019e1bec0cdcf3f1be10666077819906920dec30d858d192606747158dfd02c2066a0cec28d051604cc2338c41057a2e820cdc0ef06920dec30d858d19260cb46ce8dfd0e721bbc20c8e7d1a261b2438c81950ed90666077834906f6186c30f858d192617dc7158d9d1bfa10640ce81610332007c00b80110516006c378873b1cfa344c6a086cb0e3601640ca82cd1706066c5c94199851603bc1a4837b0c360c242c68e2b192637f40b084191ac60e8c75680791b3a187c2fb861904a2028c293836706fa066439c87ab0dde3d7473e86c883330d241bd86250aea187c2fb86190a4e0b3c6eb835308da0bbc2d98645090e3d740cc419d851a0a2c61e8467026506660ce8d0b03310df6276834f0f420b3c1a9846d06e70bbc7224367851a0a2c18a82a106a2) (q (ReplayFast.packedGroup 6 0x8c6118826111da09e42ea85dd0cd617ec6c88e1b13d508c64d08f5913b1083e01881dd06c214ac296836504620cd45268a4b14223d5c52341f38a5a03dc01880f903ba325c0f98117116614ac45881ff915a3d5c44f41f381f2001411d822f154a08c42328aa702de025c15f887a822f03e400282cb058603ec5778b4716a2016c28d830308ca2d3c5a584ef02be220207cc0050242049454d40f7808200c408b8afb153e077407c80f7024608c458f8b15059634a43198d0703e6325c58941dd8a12083a08bc0f9016603dc002852d01d20f3408b8a9f027213a427685130a12146c58e8b1f162a11ac16586c311660ffc31a86330c52177c22f865908722c6a07cc00515d503de00283a115d5031e78085d6813700141d0839d15ed026666983ff07922c2a04bc0051536057c5554045800a025c0228af2812f057c0ae8ac280b7001411d822f02d9008e0138022809b08c45ab4035874a00d40af8cf8808b058455c404188ce00c6148804500622d540268b3500822d9c04b813100b5025e0208b67166a00c45aa80451ed635941f180971619016e02d8b0c812f013c6b283dd16e6118c5908b6d01ee2b2202dc03116aa013c022804116ce2cd40028af915663dac590802707660c1456f8ac902ba016c2cb85df0c2a11745b9405b800a2be4297852b05ee031c5ba81b3052d01365ae82c1156501160208b6700622d5459a852d008a0c5404c804d161a04c415a88b31dda22ba026c011166a00c45aa804116ce011404c85310a5e14b40268b7307ba016c2058397012e1e6a04cc50d0a3a2ddc18b8b5c812f0c54297852d09c23bb43cb405b802201045b3804d16e60f74022831500622d540028af90a6214bc29686c111660e5c1cc83b3168a016c2d18d3103b612f42758b76809b013421a80e9047608d407c8b20809b004421a80e900822d9c298823b0a5e08d4590818902f61c54753404580822d9c0188b55166a025c0228b7307a201342fa85a701322c340278615164102661b0836519d20cec19b850f041d013621282ad161a01346748ae8808b004404b804116ce00c45aa8b35000a2be4298852f06c20d941ee80450d820e5c1cc83b3168a016c2f78425161a33a419d8409041d0116002804515f1025e0208b6700622d5459a800515f222ac022c131161a2acc5908425004e0f4a020c03116aa2acc161800515f201041e58d810586001457c8045004e3562020c00507362be2018c29101322d74020803116ce354c1828ae915be025c5594031966a02645ae8041000a2be41d081dd15be00c466b863501362ddc1e4800515f20e841f983030afe0fea018c00515f200c4297852b01960bdc0d98b750a2e34b20eec04101320c145ae405b8bca1982020cab303ba001457c8b4501322d74590805b16ce354c57480410b32057c5b6809916ba2cd4298852b075e359c22a8433161a2dcc0aa8dfa80b72acc59081dd000a2be45a283ad006a02645ae809b16ee0f240118d61161a18e431681ff065e016c0208ae883bb2d140ee8b6705922aca0eec00515f22d141d6803508c62db459082cd0b3e17a414d82d91591026604d8b7706c208d411c8365067a02645a282c515d20ce418d862d161a08040ee89e9058e2aca162c09901362ddc1628d6916cd0b160028af9168a0f2427982c51a060bbe6bf863481330be41f08b6705f6026c17c83ef07c20c445bb8b6709e62c3419e8361046a08e41b28ae90672080418d81dd13fe0264177851e85f30cf404d8b77000a2be41b0836505f22d9c1d083091a5218cc2ef832115d20ce4326862d16190c8604d82f906120c46559800515f22ddc5b383a11a5218d466b8027019606cc04e8adf007201ca184c2f916ce0bee1658ab285f314c429783b31a3e0aca04dcab3056e2ba459a85a501362d72177c30715bd0a46590800515f2047c559428f846e08b40e7428d824205746bb428b80220eec6b8417f832e09f2099c57501df090c74840e38aea0ff2056c2610c79007e1bb801b99e61aca008c30905de03bc00f80e3067a0d3c056826f199a04cc00d80110f0e1b142b2401185de007c07780e3067a0d3c056830904de333409983770c361634008828b0522323403b8311093a12542d9413386121a5c35b868504c20dec30c86250cd615d41c88ec1032e376434040ad81c60cf417780ef015a377434440ad81c60cf41778ddd0159038e00f801105160a4431f830a815b0bbc00f801101de0a2c148832d0aca05fc24a833d06220ddc03b861b0b1a3234362401f80220bbc077801f0a56327c1b7832106ee186431280ad0cd615d434480e30f1a0fac39740e381c61dc43d98dc10f6d038e67586b30e2502b6008801f0a56327c05680ef0c4a15d430d858d0612333434f859b04c209e435982410d09007e17780ef0612007a008c2ef01de0c241b58011003f0d9c1a5837707521864335832d002f09bc6664011802e00441b585f106b60d54146828f05f20d3c1c983f906fa320415086a4802f0dac099401186d604cc1b580ef0ac60bbc323835b06aa0c2400f801700220a3c19e82fb0a360d3c1bb86190c361894335858d0aea0cb413780af0316063404a80fd046e08b40a380e30d3e23b477946d5995e08a466646cb84c23c8a364c26f03191b1600d85610f0d0cb62f8832d0c8d1ace1218ef281df) (ReplayFast.packedGroup 6 0x9ac05e80c101263802168c6a30e7e1bcc38e81931ca9057619d8f27001e0074188820d0106096413583391962158c56f815d05a10c461b080b1034a3c9c101831110060d9613c85dd0bf617da058c1a506763c9c05e80b1018202ec37e867d04820d8435687270146064c0a1825f04ea17542eb858d192632340548d9d00ee01ec03c80610e96080c0eb875f04aa1f542938e091d12172c210841d02c611bc1b2436797e231340db8c0a844f118409c41a586763c9c374877d017a030405d83610eee1a4c388834b0346080c13587331b3a01f42c785890ade027c042813904020fcc2548f1a83471df41a58757041a377c3c5833904aa1e0c78e852704c6050c12680a30cf202f405880bb0cce089c6fe81a50346108420e83770c3616340538f470c9e00ac030816306cb03c46004361817a02fc137818686bf08fc12086e086b73674343433b817a02ec2068138867314b41398cb0866f1d9c3ad801f0d1d0cbe13c865709f505ee21a86ab02fa05ec5ec415d81762be4590815d15910cb65c6811918050c866068c3302ba2f3218dced91bf90c6614e830a862f33ac2b9865e8623097412f870c861312f4313430784ba05ba17dc0bd018209ac04984d504010be624a8c9485ef103477a42ef8cd215d474c42d18dc201f434142cd899613140228f40858b109c162855706aa0d7c663822d082d0b161148233198e0d6420b42b581363392156c4db03b90aa62278558853703f466f4099831a02640c34291833a2eaa145cebf1d59092e12f823983263c6211ac1930cbd08c626d84d70045083e0b0827c83ff09846d585730d6507e612285d283e7051c6668187195e0a2c0b641e98486110c35941dd86da15420c4c26102df08fc77b41378902194a090c3df08ee008a02dc389040a06a41c5838100b5045e20983e7004504067038f41045608a467885530896011207ac2f101e903ee23984fd09cd00460088e4a81f3004472e40f780223c52045c0110115039e00886548193004432d40b3802239fa04dc0111c8102660088d7080df00446e1405b802238da02ac0111c5901360088e32808f00446f3404580223782020c011092100ce0088d208063004468c4027802233f2011c011072d00860088020800303e4013804100460154000833d07e600c4002823b045e08d429582390a0e14440fc81d1026e061c57e8acf161e05e4446888b11062214443824b18c5008e02083f3004e001409f8023008a042c1f480330a5a30c44598889192e22a42208b4d15ea1004556404586c208d40574033804e010464b83f3000a30c409f868d00b600c40008027000a08bc11c830308ca0744182804d008a21da011c02308be00c2011c23b046a0632000c0010082009c00280b315d900060118c97004e011c00880410742009c011806f006614bc29880bd013203241de8397078a0ffc3198d070c6a335c295836506c20fb419a847b013614b45998b251a8a0c5c00088ab149a292c154861102023d244b6865d01c319ac67540c9802201041d08027004601bc04d8099006602f407483f3000a14c4297822f06c214b411c836503a203241dc8397078a0fb41ff83350a4618cc52488af14aa26cc6838103164a0c644f6831704ca07a2064c0271656009c02083a1004601bc0198b251a6618d466b80c91579026e0138b26813300cc0118041004e02640238b2300de2c9404d80b382422c3a04dc3a105de34ca037c52f06c214b41b284ed0c5601ba04ccc97004500ce01380330081008e0208027004600ce59382cb1541008e02080270066026c587800515da2a840118afc8067009c020805507e6001409d8033115e14ac4588031046a08e423d84fd03f2225c44f8035848a38fc74440338082009c002852b006208bc11c84ed00de00cc01a8307039e34ba01ac005164e2bb45878aa115fa2c8c1e680430c4600d459684571655025e33b85751d21011e0028aec80830104023404d800a2bb459781b715b50116002804515d62aec0b18b18808f2ca4013c0310082011c5548b17012e07745b28c97169201340028af1023e009c2f6409789d2144c5b1845f000a2bc45828043023e2d8430a85a319ae35b45604047806213a405980f7000a010404b8139008e00c427685130a12146c04d80990596045c5ad8b0301ce0f245ac863b01c1026605980f7000a010409c80470a5614b445881ff1165025e05980f7008200c404c80e7047608d40c48047000a08bc54e8139155a05ec232816f012e21d204cc0f70166011c018809901f2142407d8ab081f313a4018409981ee02cc020803109d2011c27685130a12146c04d80990c66177c07c8b0b0c622b5a07cc36506c20cd4002813901f22a945538317115502ce07b8031000a077407c8c9703e62a6c5588aa501660e841e4828501f613a427685130a3634cc5578aa70c6a18cc23583171a0e192c31484c309820ab46848265009210dc1688d9a81f72a9414283c9000a2a6c1d080b301f60afc553830308be11945578aad155613bc2358f6d0822323a0f9c03101ee325c07c81dd000a07cc07d82cb0586016c5a38aef16a2146c18180b307420f2422f8465169e2d345a584ef08d6057c7b684110dfe323a0f9c1f301d2083c0188005047608bc295852d09d21194103820902de08c452b89ef142a26d412280891bd5))) (q (ReplayFast.packedGroup 6 0x149c0518289050a0a1c193421984321aa21cdc36f07350bbe1778f06843308641a4869a875b0d043de43a986a60e9630c8378855b112c15643a186da09cc1cdc045015d0e661a985d4872b18140c98c9884331a5410c86a886070c0c635421985120a1c1bb83950c32086c10c8352834b069429a439585120a1c7a7821f04420aaa1c9c205036d0e1e07581e4856b0a2414282b486cf39dc171400180020da21b0c5fd05c50cee3e287411bf21ef219cc243065b35746ce42fb81120bea188c09309be34ea17bc2171b1d0b7e0d48e92856b04543048322853717e416f429786de3692118c09f1b0a13da0f4c34b144d07161a58f328387070c63882bd18f9070e16482c318d506de0d484f4822f367474e8626822b0a1c14485cc822708fc03e8c09014904062208cee81ef06a479540cb806e0392064cd1b0195003e007833a817f003c08040bd801e0a5a05dc00f056902ce00781168163003c118405b801e016a04dc00f01ed022e007808a8107003c064406f801e02ca02ac00f01350136007806e8097003c02a4047801e0132022c00f008d01060078044804f003c0204023801e009a010c00f004500760078020802b012c1eb400f8106119c00a801d001d00561b08014803b02f405d8b8a802b005400e4083801e02f405d8115001e02f40418113023e2e5a041c00f017a02ec1964015801e065c00a401d801e1c440c88014801f07a4058829b0726070c17b800f17e2007405d8c0b070e0e5425381b7038900760f480b1017e3282007c00f03d202c405f801d1942020a0e1c2f7001e00741cc856306220d9c19c81c301050e660f4829b01610c4617b81e901620e1c00783950ac60ce414e8253094e0d9c10683111abe0c3a1b3cf2703d10bde0f482f703d202fc0588ca1017605b412b81c5001e007404180bd02720e4c05d85190a2a0d9a0dbc1b718990e4e0f480b102aa00521c8c4cd1c8507a635f81e90db20d8435d867f04be0e420f4c6bf06c20e4c35d86d10cfe097c0b786bd04aa0ce436d8f4f03d20d2c1a080770dae09c4366439780fa2fb21c9c2430cfd0e461c886b903361b1a1c8c2450176055400a827b0bae3bec33f438b80d237546f8437d86263ce21afc4ad1b560d1c6ca40f981b203e21adc4c9035e07ea19dc36b092a15847a0842b084e14fc28f822b080a0bcc011433785e237b218dc3b1075e14ea006c00d0012025217cc8950fde232c462820184023672166c2690a5e33342988147030e00c421680f083e7095c2958269028e338c0f941018ab60b3424a8100858b09a411b81af01310aa619c83b6833b0b040ce41218aba0b12060c0c1024109c61b582f8846709c4154422f840a138a066c1b70199039e11980e681e308bc22240b5816a03c217dc23f1dc10b4611f8dea8477003c76640b3840a02ca0dec0050379039e11d80e68193157c064429786da08c42aa417b82f62fa40bc8c2a802b0a5c05d817106c20a5c1688419017e02ec217801505f61ca46fe866702da09fc129835b03890bee21780bf002a090c12f819505f61b6413c85d7194216346ce81c485f7097c2178015083200ea168c419052e02fc05d816d04ae094c3c1869306361cca14dc0bf0176095c0b642978dd202c435c819506c21b7a140c4af1d9d09660d08d54849b11640c541c5838a1cca100c58d0c36386a0e2c01501761d143a683790c3618942ba86b30ea60ce477d825882bb080c14d40ad83a20a040e740158d62005435682450d4e02b4351833f0c4a15d413c825f06c21a1a056c6b1002a1ab4353834b0bd61ad405683110d1d02b635880150d5a1a9c1a58406802b1ac435380150d6a071434780ad06820bec35140ad84c2091405f80bb06ee02b42b6862502ba10642ba8c911d321a2a0e2c24518c60d2434c40158d4e005400e855f04e6385c7888e95031e1a3c351808906822fdc2878bfa82bb057434141a599820cfa0aec1970cfe02c6058815d034a071437e84a30efa1ab43a5824106c21c9c6ce825f032635720e2c1a5092a02c20d2c0b11e4e06941c383950406081c25341a59e4e02c423d815d034a200c0e282090d5a1f54100875e844f3adc13c41c59e4e02c41c380bd072a02ec14b8138834b1df437486930412081c12687330eae367403e81a119790576058847b1e4e0e1c1ca84ed02ba129c10181c50349080675b8e90834b06943ab83390eee1e2c0f7c34b1bbd06964018339034a1a0c37b81b50e0506960d28e910bae324c0f78f490d6107be6b187cb0fbe06d61a5801e83470d1c25984f682bb13b4058847b1e4e02f406080bb06c2057437486930eee1c441a581a3040609ac3998d9d00fa163c2c4856f013e02141008db50271057627680b11e4e057419c827306e2071429c8555041a07bc057415d9e4e02c40ae83610a56003c05f801d01820694101826b010608f429c81b50dee1a9c3908745032601f45f841b586be0d2c1be8376834b1d6c1a5833682bb13b40ed84a3041902c60d280b102ba0d7c007801d01760d8437b87450d4e020c390807d0146097c0c9814317d62b645f78275036a34320aec0b1034a3c9c10183610dee1a9c3908e4f03263c643d240b182ba02c405d80bd0bc2089c2a140b186763c9c10681a506be02c41b0837d1d6a0cfc168437d8c3618942c6857504f2097c1ad870a8623) (q (ReplayFast.packedGroup 6 0x106c20f847d0b760f14003843f00da3682095cf451089033616783fb062a055418883790c32186c30f866b0b1a324c2d48ceb0802211c3c48a3f147a130405185271bfa358c7158ead0556106420d841f08fa019c03180791cfa16ec453859d078a001c1fa8057019a03b40954311898e030c265833d06960c4442189e3074215ec4d544cb87f6131c1ba861b0b1a324c75a8621074208342688d9d099638ac4d644d1908a210c29a881c899736740338063135a26ac4ca8ead1bfa358c20d841f00f20b6423e80b319b230721d0c2530852131c0b980d902920e821fdc3fb12ba20ec50b818f143a0d2c1ba85830c32268c3358595086333ac51043fb831e132c4b2880b06960dd430c866b086225a475a83fa886325941a583750c3616346f888d30b0610c449e44c5898a211a265c0bd0996289c0808a3c899702f4265883d0202211a265ceb5069607a41ba85830c32186c335858d1be233ac4d78c73121d02f6139855d0242385c05e84db0856008a250c255094214f2080c2670201063e1a7818f1e8108d61208234898f10a40b84395848a0e52209c41f07910fee20983fa898b20b40f7884283d3289c51589dd03d2377a169c8d3022a25720a8c2d302a1130e64984c2823330dc61081191751048e0918c0a898736a479e4125824a0464614411f824a047c60943af888e0082084c1091b620f8c234417b82f61aaa1b4c2f106d60da203ac3af1dc500ce11b807500650db61b68e868933205440b8535100d0eee06981388633126418c416d82e60eec0b641bb834201f40dd44c1869628f2193c209064d127e359897888630dbc139855d0aaa33fc218844701610b9616782e48923385477c448f85e20d3c6f643bd86da0ef2138c34f05e20dac12b849504e2361c2a04489888220f222bc82901de2672228c42f1e81111663b8bbb08870b0c642443b88ce2e42096c17102e604b4320442984e610a421680b1017a115c7214433832a09f216fc20505bd10967378010837f00140df43fb8a960fec22089651b1a252a210c2610827099c6d64401935e28f429a8a3e87ff31545d482bd18b5070e0e1869c87f7289c6c689dc87f3091479a43ef889e33421f6c0551c1d0f8612b85e687bf081c24b8e348733097c1cc43b7876e0f2215fcbb7057e2efa1eec40d0a410f5e77d85d687ab098412e8a0087a70e8c1e8c4870c920f121e5c52f19c502d623584c30c060f12059c0b30169001e0598006879302cc300437f81660dfa1e2c0b30b9d0ede059856a875b052404543a984de02ba0f8c14704de14b41b88e1f0466113c228823d197211dc0f884e6873309744a8433b84c6189a199c43b0a8e0f5417141ab9c6239441018620812b06ac64e8094864f103467043239256066c531430386a20c3214bc1a91b450a264188d9d13310a1e4c1853512850a16075819518290896211838a815b094c06781a90159086e2208478843309841208ceb0326164a0eec4411e5d04566648604812f091404b8d8c8167086c059834b060607743bf821b067a045410c80a305120a1c11283111c2e1d841db85d5050a0d4a112c1dd04360c0c3bf833d022a08640518289050e12a426f876104ba0c8c1db82970baa02142e18353044a078a191c11506060ccc0f3430383ba02cc1d6821a850b149c2ae87d684370a1410c80b301460a2414382ab0a4e088410d8f4f0f090a1608a82190166028c1448285050e0aac2ae8e17056a2d4a049c09303cd0456181811503ba0c8c3ed41dd8606086405980a305120a1c19381dd0fc2149c1d441dd864e0c0c0ee8f40864f086405980a305120a1c05f833b0a4e157c70b850509520aac19383490f210cee19d8785076e3b9c3b1433b8bae163410c80b30bba17ec2768e1b1b3a0e6430b83030f820dac19d4399843217540518289050e149c1a94323860608640598e250eaa150c0eec1dd0f5d045605983030432028c3f08527022a0a0a0eec1dd060702cc10c8289050e3794141c61b06f1077610c8283050e106421781dc80470dac011853a856b0adc0f3429b835e12220eec70500d237c414d8590831f003c215842709a2131c01040b3843202cc3e8852901460a24143839901661f4410c86b30ef102ce0c787cd016602fc3e340b38ef207743a3821901661eec1a3807d056a162c64642b585120a1430383b1064507760c785950f9902ce0c787cd0aba0ad41b68555045207740c787cd0a5a0a0c14282f106d614fc6638369093e123c05983031a210ede0778218856b135c26d818f0f9a0dac2ae80410a76008c090c4470241063e15a87bb04321de40c782f119561d1c12883c5044e00ec23d8419076e390c0d6844b088e00843d3819b1c921be21dbc3c90e4608643bc82b50f76063c12883c504f2175c2c68ead00ee00ec20c822708f632ac3a383b70b86137c3ae81e70952086404281e501d61e9c369819b1c221be21e4c779031e0ad43dd821919561d1c1db85c306e208cc22784a909be079c0c58e570eb90f1615a87bb06e21de412f825d0e461d741dec4df04650ede10c82510b16175432e8c6d04f209f429b825f02c210641db8722856b063c1d882b4831f09cc1b887c70abe15540c784a9064e1eea1dbcd130df10c9e19383b1810a079a15ac219050e0a2429380a306a619741288327056a13c465643278432) (ReplayFast.packedGroup 6 0x13be3fa8605106913a62c68847147e367465a8253135d138e4f1882d1c4a26521efc3df108d13866ce8df111dd137e6ce899e89ab0f3c1db44cd84c603ac78b41699be201a40b441fd927e367440641fb931e181446e41af9002377c3fa4103885a3922026c1fb03fa08dc0d78103009a05ca265cc931326264440c86050a6a23842618948899304fc260ccd903850fa61f4810a893f20246f888d0839720dc6f888fe837709240dd41bf839606fa184c26506110a6e264829a82bb09a40ae405b84d2016a140c2630501089e121822686130224184446d84860d9222bc25f04ba253221ec2411e9d06b62ae812104aa0fe401383570a7a10ac02080b1035910e6122824310a910c612f826112f1104e1218f4e87f70d2c61343f984aa009c29f43df9be2243a05ac41b083e02d21dbcd6308d6019e7158dfd00ce018c20d841f076d0f2643987ef100a20dc4158e89019e08240d482531d550e8620c8e7c851f1fbc40283df106d08c6147847b00ee08c21c8c6250aea342a1c6c2531df6130c067821086e738541fe433790e224dc0cd8a6e85bf243c423819b14410a7e50f88450cf62432138c37b0c32186c335858d1e5205145108ddf13b505166f881011b1a243a099cdf11b3a2392080cf43105901b6080806d02660514138897912ee0984122837906ca18944ba85751d320ff449f82df129909c612f827114be29741fc8245032a064c1bc8365116a244c30d862514b6324c2ba8f071d123a6420c847b1b2e26da138c27106f21864312866b0aea33ac11a891c84e3097c1bc86190c361894335857519d610cc74c8a71117627040678efb10ad0516099810100da05144bb83790c4a15d41fe809312990516099810100da051412f829f048a0d94138429f84be246c120819319ed09c612f8cf70326185c48c414582660404036825f06f218942ba84331d323c8c4df8271117104ce0368101062a0a7c0998145071a0de430d8c93066e0da640b86050fe10cde1bc861b1926163430c85fd0cd60b3c6f88c8d11c2237c36e80791e5e3c7c6f283331e0e10dc23881818b7a104a0a2c80304be0d940a283690302217442f87fb03260fe20c0c25f049605bc493892511ce0fe478f8195095221f41a78326828b097c401836503ba0de467b8625032615d449c893707fa0d3c19b88fe82670a7c0c0813306f218942ba8145102e1b2c40c414586f218942ba861b1926163430c82cf02aa0c540518243191a31b46ce807900c60dcc2938f071d120ff41a9841b08da16f40a281a70b963ad460b43738d66264a0c0c25f06e6060442e885f048a0fe41b2819506f2216c3f3861b0c4a324c2ba8f071d123a6420c847b1b2e20821b9c25f03ba0de430d8625192615d42198e990cc621cc3f7882b048a3c1c7448365083211ec6cb887085a7094c261429f853e0b4c1b9438d91ae25f40cd880e86e70de430d86250b1a15d475a82af1be2237c1fe88d085a7200c1694369924629f40cd885a85a7097c7a9429f86f23ad431285750c36163414f82af1b3a03bc1d0893a855f205c1fe8808853f0de475a86250aea097c74c843304f2091412184570fda09c62148e7c820302f4036810104e220341bc86250aea127a138c271053e1fe4426821910ad0a7e14f8a5f05a6244a14fc24304be0de467b8619032619ac675891c84e30604426885719d619d42fd837b069609c4429418184be0602080c0bd00da040414f83790c3618942c68575055e1fc440c831184823bca157cdf10d66238214fc29f055e1fec42f82d38482064c79a42af8496006c493429f84be07741bc86250aea0fac40281931d8106061218f528267203c4bf801b80360de2080c42f04ae14ac1b781730292052c16a8368819b04cc312406d87f601b427680cd12be1dbc41e8a290c2e28ac1338cef19da0de421c843d0c3616346498d9d1ac637f41d1846b07a1033603683fb019a0c544ae870f12ce202c16785270146185c4b483790c32186c33585fd06a6163464983331d5a358c6fe807908da0e8c20d85bd0791033603683fb019a040419e82f11bda276c30b8a2108821aba080c3750c3219ac30b8430819b13b418a80cd030204040f4c527059e0de430c861b0cd616346498ceb108e028c6fe8d631d5a36741a9841f08da01e41b94101820228fa0c0c33d059e0dbc2668391086a0de430c85fd05c60a7c15740cd859e0dbc18a83750c3219ac2fe80cd05e20d3c0f48847059e13b40c041e984ce11042a682e3095236ea0c0c58301460dd430d8c930b1a18643358ceb147e149c7568f5b1bfa0aac03c846d07460dca066c3750c3217f4167836f099a0e4421a82e3053e0bc46f9406d87f601b450b8a27107a28a40cd8cab120a26941d08eb503d101b61fd80cd12ba20ec3b58a1f143a32ac1bc834b1346186430d8f5b0cd616c42c68c9308fe11f46758e2b1d5a37f4510807b00f2024c4ed82630742240c0a1806102c210740598181030601b421f83b6819b0fec18a82cf019a1c3c4b389651016149c1a580a30b060b4c1bc8f5b055624f430c861b08fe11f433585fd0b1a324c7568dfd00f2106c1d085bb12d20ccc1e240cd87f60c5406683110696210c51d838d12150c4616783750c32186c2fe858d19263ca409580a31b3e37c405480a7121a1b9c033806300f2149c29b82ab195a))))) (q (q (q (ReplayFast.packedGroup 6 0x1814422883d0bfa19ac29482cf028a10d407b41458ac21b241168e06820317f4335826f0a52333441e8435059e03de2a5854705c6087c18e83528093012407b8e1b0682186430d866b0b1a04cc1ef8d91020208140d4805b028a15843488e1306ae0a6c02041458a5216346f885fd0cd6028c6cf890d015215b46d182d7045a0d4c3648435120a151c18e82e281ef19ec483404984de051c1f08ccd050610d40248e1b0682186430d8c270cd617f42c682150a8e367405384b900f203dc649858d0e6226b44d283b7059e0a9417140498ee628c451183a5059e0de433585fd06660b8c173861b0a8e01242c68c93076e01e4756406d800a006c0368019108e20fc4218377095a377c30c861d105a19ac2b78cfb086a37643f28f1b07ee20e2036c005003609bc00c83770c3616346ce806d07be26bc08ac14701ee3332036c01906ee186c2c68df11b3a18742b786190cd609bc03681151e5205142568cfb086a376443c8f1b07ee240208ac147199a10d467d89ab01ef38bc1298e4d009501b651789a7120e377c7178253028e33344ef83cb0095001600d8005108e20fc405834104ce1224613405790ca04543fe4005800a006c02b806d1466386c30d858d08a20f7a036c56100da386c30d858d08a21784099406d92c2099c228890701ee37c41bb858b067a19ac6c4800e80af006c00280a300da071c5198e1b0682186430d861d0b86163464985891b3a25a43c489e7147e0f7c4d780890a4e09447158ead0a6e3bec067807905ae229c1a980eb05d602840f28057097e019a0e3c01b000a01b40e38e1b0c3219ac6c8894b19d627720e3c01b038e001207bc61b0b1a37c4483406d80da28cc51f8e1b04a20b7c30d858d192636747568cad135e01dc23d820501ed01b627681c71c360d0430c861b0cd616346498d9d1be201b44868d9f0dce234c2b68cad1876106c20f8271896a07a625c83d080db07a44b3806d127907a667589a5040a094c2618a28838f13b4518896103d2288a036c20505a5001600d806d000a006c00c83770c32186c335858d1b3a071c13883df18e626ba138cdf11b3a09c474f88d318e624f2138c96119d6288a0e3c01b00320ddc30c866b12ca28f46758a26800b006c00281c710860d2c18a8846838f006c0028271038e0d2c18a82ff067e186430d866b0b1a05120e3c1c7066d09c6138834b062a28cc19f861b192628fc1c68400862b377c1bb86190cd6277c74f894a84e328f40e3c3790c3219ac5178d9113c5001600d800500da071c13882ff067e186c2c683de85ff2a2c0cd892c84e30d2c1bb86190c3619ac2c68df1120e3a7c46941c7834a386c30d858d1e5106961918a86800b006c002806d908e210c1a583770c3219ac41f8e9f1015001613580a300da28f41a58a330f1228fc4b4833f034a149c12883a50c3626bc2c68c931df606a412984c31c563ab429b8cad000a033c06c823d038e01e416b847d114e0524155808b05d200cc515803d00ce12c415183f501da10fc1ed407186a20c3a036c06d06960ddc30c861b0c3a19ac649856f00e20854133856312ce258429b84ad19f610646de8f1a80e30d2c1bb86190cd60fec6d58579144501b6036826712c901b667789650882289a022cd9d1345006e022818f00da01141f780711d6a006c51089f9087207be70a8e9080373ad40f7801b10aa0dcc41741ef90760de41a782f11d6a276c132826f1d760dbc30c861b0cd616342a585491b3a10d425489a303160c9c1be40e3943a07bc4ed404580da01c407180451d6a288453788570a1a27e2071c2ff1d6a01c41bc86250aea1514138831101c50bfe036814700e21b2475a84351e5e1abc4ed41af932e3674417418190a636744de40e3923207bc47940d78ff603bc47a40cd900223ec066837880e301c4036804586de08cc26d84d7089e0ef430b826f03161b240f38de303ea08dc11680e7008a102c06b813f041a020417f407181c6063c038806d1d6a09bc75d8085012206bc401818106f2182c27e429f8a12249a0c0c8031ea901c60368eb504de3aec042809101c606bc0c78315053e0b7c27a82cf06f2045430c861b0dce23c43fb866b0bfa16346498de50d5e09946cf854906663ab429b8471086e01c40c041af84de051c1f08ccd030e3b0c21a80e9194206bc79784c505a20dcc4eb44c5906e14044cf41af828e32840d7828389d20a0a0d7c6af06f220b42be899481c701b475a80e307c213140d782410a1e14444388a0b00d2144e12e8c448a1f09047aa41af835e201449b88ff0a1b090c28641af86f218942ba84e3069606d40d744e38d662002262c06d01c60f8475a8271898a09c41a58ddb1e51038e036826f1d76024475a80e309c5142642f819b14fd038e2b185091006038c28783370a230d2c1b2837b04ba186c2c681ca866f0cdc549450f84c204541bc83650c363c9443740e381c624dc47f850d84ba0d92071c26106f20d94312893501c623ea284c26f028e3334761844d1942083461b8be1179e117422c82b31752317c63085b518b5138e0368eb509c60554262819b053d138e1378ebb01223ad4271890f121607bc47844e384de051c6668ec3086a32841bc84e30c361abc2744505889a3b2227eca0d022a23fa0b6c16d0131026e22f809a89eb241441e818f033628a2279c2410fe5) (ReplayFast.packedGroup 6 0x94c71c814904da06a4738808103ae124c252801100aa112c7214081810204b20b6c52d04a638e40a480d9025b022c0f3404d84da094c0d48e711b463bec06d81c900aa04b2019cdaf0009003e6ed800e8033001400d801906e201fc1a083770c3a15bc30d8c930b1a02a440e89ab0066095c217855d0a7a11d470b4033992616344d68d631bfa3bec756847b083201dc01980d301a20134115822d025a01542238303082d04b672182f308960eba026c26d02e605240a5808b00aa04b402640a99b3a134404ec257024215741b582a880330dc441f89a7003201fe2af8dca803300642c1403399aa01c2007c83f1b3a269a002c00f000a006c019807f013a219c41b88050682097421e409d8486027470d861b0c4a16342ba8e91039502761ea8e27125901fe00d8005001e00cc04e834106ee186c3128c930aea02a44028605046a21cc40c807f04fa14ac12a8e39029a06a41358d4d032e1fbc093c2030a0a34ac11d808a80ff00cc04e834106ee18942ba8805046a206430c861b0b1a18742b785890bfa20ac74c817f043e088417c80fd0316040442f843505360b3c17182ab063a0a9415082a3063e13dc78d80a1013e120c03f8d6e8153003c002801b006602741a083770c36163427080a901e3150c23285e081530014121834106ee186c2c680a9191a01dc0078df109c2028c30c8c930bfa006c49c85271d1214dc23d82d705b20aac05a88e1035203c4102810103a60754116866d0d92117c62a40f18ac601c466c81a904d6075c0ea822d0d92061c21a829f03da07ac171831d063e2ffa05ac341024d0276433892d05fe02746f8858d0c360ddc1a585e10ac22a2204ec8671be2163c2e08243139a02d472a807d043a06e40af82dd14e900ce01980f1013a0d041bb86190c4a170c2ba81c702da206441b814704de097404481871d2203a46e6416d84a6073c209825b182e051c2a18e4d02d9073e12183770c36094c7a7825d182e32d450641c786820ddc31285750c32170c12f8433024e085c12188370fde02240ef8d8f01d238a4438412787220dda04ec0f104a6219c1ea8a0104863a442eb8c9318e62a2c29b809d083232bc4c3409d84863a442eb858d191a01dc2ee85fb0bb616a464980350a6e11ec1b2837b08322a2404e8d971b3223140618195024d03c6078834106ee186c2c681c704ba137c41b40f187aa02d2019c1cf03ba31cc1a083770462186c64981a9006620644398c9b048a14dc20c80f080670d041bb82310c3606a41298033007a06a44c981f3111d00ce1a083770c3608c40d48253007a264c01982051b4500f612981470ace326a019c25306820ddc30d82310c4a15d4121858d015209e4110825b191a01e403b80a30c3a15bc64989930e5a132c4c88e890a6e3bec23e82d701b206f4155814905d2022c019803d00ce12c41fa8f1a84630ddc31285750c3a15bc2c481a904a6076c0aa825f08660b3429584130fde0a3c1358e39019e080c6b9823110e10b361bb86250aea10cc12f861b192606cc0aa841310e60f24309887083e7080c6d141dd8352219c0ee8987059a326a0eec1dd18e62a2a0eec25f048606a412983651512081424e8da31ae6175c21988c4839f073c0ee834106ee186c2c6830103e607740e7834106ee186c2c6830106820ddc30c85fd002e10d418a885f059e0b8c150884a862b0d041bb86250aea186c649858d0c3217f405182431b3a323413c875113ae271403c8221059e0b8c1558311854a0a8c1758066860325246ce8818853721c46ce89d483bb27342808866839f097c05a8341038f0ddc31285751d32198c41540b5939a05bc433400f800a003c0e780b506820ddc31285750622071c0ae834106ee18942ba839f095a138a0e3c34106ee18942ba88031de503de2b483c4801f073c002801b001e3854188809591ee03bc3fe400f816a001400d8261038e077404a85d50bae1774335858d0bf636fc1bb84a9067a0d2c0078e2701ed025604a834b0d66218c0aec5610bc10256130839f06ee12a430d858d012a057435987fd0bc61fa20eec1c703ba0a6c2ea85d70bba19ac2c685fb1b7e0ddc254833d06960c04007c00f10c50c0612580f7991a2f9403b80f685cf23644c2819b10210b7e3fe839510c90a6e11a891e850725440778810839f073c63980b4842b0eb418041cf816a001400d81c7039e0d041bb86250aea09846138435050610cc10a428386820e7c25e84ad04c23d445048e211139073e0e38341073e12b41bb86250aea09846138435039e085613086b304f2091400b8816839f06a41bb86250aea186c2c6825303ba10cc2f58215040a22fc06781cf00ee323442e421584a621bc4668c8d019e080c03b8ea2838f385413086b304f2091443240b5800a006c05a8491038e0d041cf84ad042a11441a083770c4a15d413086b309e609e210ac01f104d071e2488261038e11444118e2711d1071e4e481b5104502d6002801b016a0d041bb86250aea3be40e3801f1051071e1a085ea828b08fc0cb80c51da6088c0dc40b584c23c7c1bc8f2f079e186c3128c930aea3be439e89cb048a184c1fe8537016a32b2080c20701fa1a8207bc4970725025646c8df110210146028809480db11ec0d14049945218144824005803600140368049108e20fc1a083770c32186c64981010fee)) (q (ReplayFast.packedGroup 6 0x1784022405b819a386c30d8c930b1a1864335862501ae0d04002801b01b606cc3b58a211076287c6c880a304a23ab47158dfd1ac6276c03c83a308f608140d4807f003208b4481815b083a038c4ae805b0202023c4508ccb142e1b2450782a100b2117c5db40e38a52099c61d85d1096a12e407b40db819a386c30d858d000a011206bc005019a035c07880d71c36186430d866b0b1a324c51085631076287450f80e3095a3a7c67d8ead1bfa257421a80770832344c481864f03163764082810708d2313c6a88dc7081d035e70d861b0b1a0116022883a819b001400d8a18816b0d24520407f840a0a5a036c23f04e9019e69a838507d208ba031c07d1d7d003e74a8e7300da003c1a083750c32186c2e186070b1a05fc096401399fe111c7398e1704e614b423984770a06004c11e405784a2108c0a181688027004c0a9403f8242113c6e983ed06aa10ac18d84688067095424b8e13040a06a421584271b8a011c1ee401984a609ac10281a91b6e3b2c0e88e711cde06fc0238214800b001401f806300ae00cc00c801b00fe090477480b506820ddc30d86250b1a15d411a8e9100cd02d60f7883080ff156c3fe83790c3218942e185751dd2385c3fa84a904ba02246598e9080c7015c01f80330032001400d806306820ddc312857500fe090411a8e910242157476b8cff1c2e202404ac44b09b20104011407f80fe3b5c3f8407f86820ddc312857504be3a642ae85e10fe5018e43187fd069609047a7825f04ba204407d883080af00fc0198019000a006c02b855b04863ba40318e1b0c3618942c685751be2367474885e111c5018e33d8e150129015e00c8033007e006c00280571c36186c2c686250aea0fac6ce8df10aba3b5c2f088ce80af19ec02b8ed711b1015e121825f04960d94495403f80660064002801b100600fc031805706820ddc30d8625192615d47488ee709dd018e01f80330032001400d80631c36186c2c688030c4a15d474880b500cf387c2af8e95093d018e1b883790c3618942c685751be201fc04a403f8066006440180050036018c1a083770c36189464985751d22036c01f836901f613ba01fc0190066006c002806301b6200c1a083770c4a15d4748861b0b1a37c46468079007e03341bb86250aea186c2c68df10c3a15bc64986190c0e0dc411980fb0952035c37288fd09ee11f40f38067010a0c9207dc37101f503361b880cd01f7113c11980fb03cd00fe1a083770c36163464680791be218742c48c930c32181c2fe81fb11ae1b7446f8e8908fa0ec403380a105ca0c9401f84b1076d036e40180b480c70dc41bc861b0c4a1634649857501b60b9c0f38063012a113c11980fb831637640fa40db9006097c16f8365034900ce002809d006502a612e82f71d210146139852d00a1012618882e28067006c002801900920d041bb80330abe02a474a806d01a718942ba80d3106a18dc41440d38c4a15d430d858d04863674748899c815300641a08377000a020c2af8e951b5e040c312857507fa02a4404881b0183097c74c40a98c4a15d41fe861b0b1a3bec6ce80d3127610cc44840338066006c002801900920d041bb86250aea186c2c680a90182205c6ce80ef128e00444ab40c186820ddc31285750c32170c12f8e99018221bc4148365042e363c008883481830d0420940a98036001400c804906820ddc30d8c930c4a15d405480c1055e004424c40c186820ddc30d8efb018205b41c640c18a4e0d0405183770c36324c783858d18da0b5c15582eb191a01e46ce861d0b12186430385fd12821c241d8806701420c9417182e5007e1352054c34106ee097c2f940498092157c6d780831d2a10b431083790732186c312858d192615d41418e99086602a44e58e29118502a674483fd08f60a246cb8898809336bc1bc861b0c4a15d40248f2310ca11b454340499926097c1cc8811130a013414340138026079a013c0890675006600c80050036009c054859506820ddc30d8c930b1a01246f88605108901261a083770c36324c2c686190c0e17f437387f7121a028c2938dfd1d5a38ac16b80790556012417583b100ce0d9c1924067854a0a8c03340a9920e19ec41f40639be2181443240278032001400d8027001e0d041bb861b0b1a04cc1a083770c3217f42ae8cff107a10d416782e3054220e2013c02706820ddc30d858d192604cc0954027907e241c0cd8a3080330064013806280a3051c02881e6804f001400d802700db040c041402780da0d041bb861d0b12186c013825303e21884054808901b6033c0f38135013e03ec03b8e1719fe06ac1c7838307ca03040ba81d681f7094c0f8837104e6027c03b81ab1832118422d8e1101f6390a06dc21101b6046621d811881b722941c687e4815320b41c689e480db009c41f83790c3628c41c68efb01b6020a013c55d0a06048470b8cff07ca009a031c019000a006c6d7800f06820ddc30d858d025a18742b78c930c32181c2e1817f0152018c4d5855d00da140a0bfc0890682157c70b84a9064a05fc4d282a1134105fe6ce862704c6202a096c9951b3a20b2031c34106ee18742b785890c36324c2c686190b8613440548995135624f44d680891cc6068c2598dfd1c5611f4050802500f211fc0f2841b00c602ca00cc01900220012040cc930b1a3a3a008c16d0a5a) (q (ReplayFast.packedGroup 6 0x21a440982350baa170c6c78861017a0a04436408f9066023c76b8eef009d023e727804680db3be443640238aba048470b8cff07ca008a02dc2470b7e373c2dc405590da37c4536404f9066389c4f9404d808e023c0268972808f254c11c89f2807f011c48489a900aa228c0628247108200fc50d8df10102164476e85af044605ac20c8f40807f011c4d480551146013c01f8a39146a3ad45168a1b108224240628df10b163b74335821d1b55011e027803f00b624cc0238eb50255016e027805b008f15841348f411c0e109c21582c5045a011c245809880b7013c01f805b13a620944e781ff1d6a271a02dc0550426013c01f8eb500b6065c28580cd01be0e5a02dc8c711961fac0ff88c0809f016c4d488411212015445180c512c606440a18247009e286a02dc05500b63ba403688db1266099c07e406d80b6015404d8ee9017203c403640b993a620941308f19137501b60368235017103c62eb85bf0b5a163404d80f1018a3d0420c81451da601f40a1881281fb23ac46d887f0ffe065419c409b832e064c445405b8226016c087405580aa03f40c585051b061124116809a825b210404080a4825723ac49784531251015602a812b040e103409f813d074e325c2558a13122221244b7895b0472290a095c055022624244b18a351d6a21041338a2d095a2894220854d0cde16346f88a1a822709840898989125e21a40c98f1914d1044e1308e8304f2175433581131d66236a089c26104f217543358dab02263ad44c0411384c209e42ea866b1b56086475a8a7280ab043c77480550aba385c78781e6821f26344998a390326097c4368f1914d901562ae81211c2e0154205810f03cd04161a18d9281ef263450380eb119503c645b8df10fd5038e05182610a52090435981130baa05642e540db84823a44069c5d50bae17642e185bf0b12034a06bc25d04820cb2069c1bb195213c42bb40cd90da21847118868818f0d141a38a4e814f01f405340bb90a20cb44dd40b984c22632053c58d014d023e051824100fa023a05bc82510c20bec41940b59dae274a054c4350d91025676b886c80e3157415681ac808304842ae80711a6e1374020408f80d23d1c2c785c104fe06840dc81571e31020648480691081018e05b80b90b95014601281d8809f01a40b28df0809b097c0d080c7046900fe2ae803e808b04f4728820c80672ecc0cc8290804b0f9c64b818a803f1204113401b832a3b7c1c340139c2e004c273400f80c63672002c045000a165400f4005809a00940028e1b0c4a15d4019800f10aa03bc50f400f9c3618942ba861b0b1a18642d88045003e001400d83fd10763ab403b8e1d0abe387c041800f086a257473d8903099a2282019c0050066013470d86250aea186c649858d068227dc4ed882f1e0e0114019801f000a006c209805104f9013601980050036299450c80b5080e27c2012c033000a006c02780810112386c31285750c3a15bc2c486190c0e170c1a0809f0142009404781a3015212cc50f83251e36079423f804c811f2874047885281030014019801b003e01140278e1b0c36324c2c6834113ee276c41789f51e0e104c0e2805188ae193c02888f2809f27c44278a630a1a2862026c3d9009e0b0c08e8d6e808b00cc00f800500360114026855b1c2e12a40408341012a0804417883b011218dc6f48ca8810327c442789b9060e2862026c033000a006c0268341010202564cb881f1346023e12e841281030d0404081a1012a097431b84130baa023c42940959076389450e408f8b86363a040c82f1c4a27d2026c04d109d011601980050102386c30d86250b1a15d402280d307fa06ba040c01b000a00cc53289f1109e26e46ce858d0bae0ff450c40718aba04841fc803d870200f2020c4d900aa010425040338066007c02dc55d024233fc04a8e16809b26e47128a62807b112c05d4033800a007c019883b10aa3b9c429861304be03ec40640338036001400f8033068200f450f841304be03ec4bb403d807a007c00d80050066386c31285750c36324c2c682511bfa013402d807106ca071412f864f01f62352038cee7123208d407d897480b7007c0268c931bfa16347158ee70682001400d890302c2058c02d807106a230ba038cee703820d44603405b809a324c6b1847b0b1a3ab403b8ee7035202046d182030cda01c201ec01b000a007c0198e1b0c3616346ce89a308723b9c0c0836504be03ec0fe403394ca28641228ee714c60d9412f80fb12e1007e02d8005003600f400f884f10ae0d0470d8261073e189425684bd0aea214c4178e990ac2207c7408032803f006c002805b007a14ac121808f0682386c30d86250b1a16b42ba8c8d1b3a3a4403b801f138227e412a854318e6128c0d48e39083224740db81d70282080c0618167032e22ea047ca6704c206d40b78a6302ba26e201ec439007a213c42b83411e9500f621c808f1c36186c312858d192615d46368d9d1d22033453889c113f23c1c01e8a6f0032083c48e403d9d2227e40d4836504fa10c40b0803d123903361a0801e8033127400c408f8f3e299c5328261036a062404789f107fa00d423c803b0baa0e8c208866b1b7e12dc25d83d0811f06d453181891372127400c8915016a098467a83770ada186c2c6864e80b7035c06680051c36186c2c6805b0ac2) (ReplayFast.packedGroup 6 0x3a4622803b0516062c0308065083a01e405981268277185c139836f015e021419880f90952004c0b180130275058e6cf8069033206b40c780c91dfe0d340748bd7031608ea09dc223041e057c09d82451d0a3bfa034c19b00d202ec28981f08277088c0b08125072a057a07cc617089e111c31080b101f20834108840b01aa04e207cc4470162113c310854f04e60dbc0578331056e004c07c83b307820ee45c8813b098e059c0a7816502da091c05b8c4503f2058c60740f9889e188422e8033027a2e440a2402384a608f407c80228457047c07581f2804708ac7504005800a008a07bc00501ed004e0028012810300140404255800a3bba125c0051cf1091e0028e4e8483001437a423b800a236a11cc005131508c6002871e845f00145464229800a29aa111c00510d508860028a58843f0014534421d800a1e8a10ac00512a5083e0028832840300144cd41fd800a27ca0fdc00513d507ce00289e083e3001450241ef800a24a20f6c00514e507ae0028a4683c3001443041dd800a29820eac0051459074e0028a8283a3001454241cf800a286a0e5c005142507260028a34838f00143a141c5800a23aa0e0c005137506fe00289c6837700144d441b7800a273a0dac00513a106be00289d2835b001447c41ab800a24c20d2c00512410676002891683330014484418f800a24ba0c1c0050d9d060600288c082ff00144494175800a222a0b6c00510fd05a6002889a82cf00144514165800a23220b0c0050ffd057e002884082bb0014436415b800a21220acc00510a1055e002882482a700144344151800a232a0a7c0050fd5053600288b6828b00144564135800a29e2099c00510b104b600289fa825700145124129800a22f2093c00512e504960028812824700144c04121800a25ea08fc00512c5046e0028988822f00144e14115800a29da089c00514a1043e0028a3881fb001453640f1800a2a42076c005151d039e002898c81c7001449940e1800a294a06fc0051489036e002879281af001452140d3800a293a066c0051361032e002896e8193001448840c7868e31da062c073061d02fe2168efc817b098462240bb800a28da025c04b01ce0632010c52f0a62008205cc229198902de190815f02c22f1205ac54f02a202c2054c00513f9019e0028a7a8063157c267826d1cd6019c1c28e5f088e103472d8030814f0d541ae8cd501960c2a04ec2b51c2d01261768048813713040b8409986c60d6418c830c812b10844b4826313cd00f61c4803c811f00144a2407187560322036cbcb02c22f1a02dc371046500ce5d980330332067408d405580aa047c50140559892048c5d040539d52049460d8c48809f08dc1168eca809b09bc08a4047829e0632020c053056a100c721403f81da060c1e381288047031c7058a808027004c639801307c2008a017c08501d20b42011c0130046258c4d4809d108228e4512802f1b39008e0118261007e010441286b30baa03844e1404184c200fc1308e990baa19ac675816f10b1008e009804104be008c04e89d28083004c04e898c8047008c04e8012807f204c0b78944804705bc43640138046095400985611c0d004e00989090046165401f8933125e23e425782610ffe3744359403f8026242449780230b2a24cc3ff81ff1d6a24a2009c0130ac2008c12a8e06802700fc01180131472286c51a804113c2099425788411da237c2020ceb5007e21040118a1b002628e451a8a2d068e28d42568df10b16163c335856f19f63a7c21a89631bb2228c27d83f71425004e2ae8041002500fe011803f0bc1004e12a8cff00e2112c009403f807e0984023804d048200fc13082790baa19ac02784af1b7d011e01f82611d6a011c026ca691c4e21a2023c261048209e42ea85d70cd616346d58a611be2218201fc55d00460954295803f00aa096c777825f0b1a06a471c898d0bae35340a6827d032e049c465403f8aba29b4713886c804b00941594023807e008c48487ff11f209740b788ea804700fc02389a9133620940118561031e02fc7038f41138e274c4dd822d083237c41c5858b128a19ac0548ec6804726a4412899b139e008c35984af0baa19ac6df4023904a266c12e824113a602d401189450832064c1c580ba808f011c420803f13c201340c780bf145a28e425e808904ca045a026c047108201f4051803f13c2091c1068a35009a3b5c1378a3904ca12bc02d8ebb010a189c05385c480b7278451a8a39095e099429481a109ca28b461a830900b61712026c84100fa028c4f081a1048e258c0a182631dba030c06288a3009a28e429485cb0b1604b450d404d8aba33fc0118455027d011e01f806d0ac2063c05f8e071e8212541158229045a10ac02381a1011e035c0c9804d030e026407482f3095207842e2858d1b3901360518eef131a14a4026408f90c221b425e8d27016e10d40c986c91025011e7778833140e27cc6f880470b161b243358099086a3a5c179406d848e0834047825d0342026c03680a300fa035c04a852900b635d204ac08f013601b406b807d014609bc76b825d048e2a3c04a8ebb010a034c13c4095951e06842728ed5150a2cc4731805b0b0d01b61378ed703420974434809500da114c25785d510c2170c7238eba8137068404d80d703262624071898d01b602f476d409b84ba)))) (q (q (ReplayFast.packedGroup 6 0x2dc1ff8bdd01b90006009800d1d6a008c2b1800f04de3aec0428177018a01540e18cd904e60cf419482fd0002011c005862f02e2027c032825504f2175c2ec8c930b1232b4050802d05862f4c1468c10805b2f540168c12801b005c028803301f60dc47398e1f03ce08cc2338351001a0e0c13f403380a2005c009826f0096141402c800f0152103402d845f08ca33346f1818d01fe019403780d5041204fc02780bd19b200740198507036101be12a813b038a05bc13482ee80b7005c06284c90386082466c80430192095413c85d70b1a324c29b841902e204ec302864f02b101660258051002e004c0808dd90ac60d44002845d0889012e0288017002609bc02d80cd020e012c037805900aa117c666818d00ca08dc11680d719b202d406d820517b9036e03280db038902d605a8161032e2e7206dc0f9032e3952037c16702a205b40a7818900de05fa025c45d081213fc0c6804b046e122a066c051002e004c00780ad00b2033422e8467199a2f0c5c38ba1176e01941708197034903360568051002e004c02a845f08ca33340c68065013e08dc116825504f2175c06b8cd9019a02dc5ee813a819b004c032851b0416095c06640d78956146c0194055802e070c66c805480b7047402d40d58936123402540d380b2005a05ec40d0a0a13ac07485231cf6035418283c2815b02b40b3405b8026016c10880bc8153158c05484e506a2001464340cd9006088c0ac815d02c2053c1308423032e174a065c0c904aa05bc0e381af009a0802064c1bb03aa0a0408740bd8ac602a463240ad82a2060c0b4804d029d016e227805b03ce07d40c540ab8066005a04bc0b319b9005e00b81ca80d3080c056401780d2005c07080fb0196097c009811302b605bc066801101920e5406b4069802e0384009811303f609740ad80ef02de00ec2eb80cd0832035c03480c905a6040c73e80830421005e009811301b6005c0fd815b009b0984122816f0076089c04b81b9015611e200bc0170296123c0694017809a004c0898261048a07ac11e8279037211e406985d5097a10d433581fb01be33ac06580170202056c064814500a202f40cb8c2d03ee2f6a026c18703f6004c089826102b603bc0b785d5019a19ac06f80d719d6066c065804d0191061e0a580d3040a03340c4815a8297056c0ff8eb503d5041e20284d3089a041c1f8404785aa1054023411d8026158c75a8351000a31746238213009a004c0b68065032e2eec02c80c881d3141402540b199560492055c46b082212ec1e940818102073a032c0650175029612883d704ed027e122824f0331010e02181bb0486055a021c23f0492057a013c147049a02e40c3400f8026003a00dcceb0255003e0f880bb008602940e980890446006c0788027036a003c1a28112804f088c12181ff045e009c0f884bd011210d40898345013e08e42208134813f07c40c5813501d20a8465f81e4804f07c412e8ec70ce219dc2e385751d1a09d40748027009a06ac0cb8165081a082409e402781d208e412582351c5206aa00dc24303e2074c044825d1c2e39cc3108135095208e400d81650162009c0f181b5033e04740d580ab1c52033c1298607013e08ba08ec1f104ba064c082cf19045102c6121825d0112006c0b285c50b92171c2c6860f0bb208d40d580ab036a01f464640ab9c5208bc0828112814b010c05d81f10446090c01180f1029602140558091023a085c07481a1014a059476181a3028e06aa052c177010a044405880a50369068605d822f095e3bfa058c505081a0bd4104804b09360a0a052c24304ba01f40d081df0b8a171c2c685bf0bb2029412c80b1005a09d210bc0bb048609f40c541a384ba307c114414b86de0ea408ec13501e202ec121821b0471010e0a580f10046052c078855f045e07c405d825d03a6096c04484b3068e088c7488eff065e17542ec83cd0c0e16242b78e630142068c03d8043023a0e746b781050269052e0f880bb0296074c25e8ee5042e06e20a5c5450ac607c405d814b095204d41b781f10176088c1218479086a1104178834f04720cd40c5802f06260c9c0da414b9b7e19dc2ba814a850714841988524813f19442c2801303ca03a4089834d013e01dc0eb813908f613e2140cf5903e509fe14e8032816f02dc5e4416d82ca05b40a7819b029907160da81c502ae066c0e0427d886a113c23c80f0805f09bc75d802f031509ce13982bf177509ce1398c77059631f2139c2c10885099e139811f04ce043a139c26104be039a010c40508120082000c36f000109a6211815884cb14a429380f081bb038c06e816084c711e40d7425b8026090c11142578b1a324c6d18c8d1ac63c8472c423d895a06e61308e7482c7091c092816f011d052e07782228277071407181ef1eb206b207cc0e301bb07140c48198818b2e8462082c3189102d609982a103c102ce16985d68163068403e81b880cb073c0cc819b02bd008e01180379c86117c70b402384e60dbc057808d01220cc407c8cff00ca131c21480b30046040c06e83bf0189008e0328429098e03e467f827306de02bc19884d70122185c2968013016202d40a5839b0046105c01b84a7061902ce66d83c10169019630b827306de02bc07c80850276056425480131b3e067411481fd039e035c10f80351dfe09741a6847d08fe) (q (ReplayFast.packedGroup 6 0x5e0028c97002e38a41038c97004e325c0bd8163023d005e64b80171ca2033c14a4017800a325c009820d1a1e004400b803d00c9005e64b81d901260192002cc9708ce394409e8465003600142af8207001e032c01a4005800a005a00dc13d0026006c2b1836d0019006e05c813d02720344728851b07363aec0a480730039005e64b80130ac612140088c9708ca2f5c69c80b90ab20cac6af401582aa044401c805b002e0054009846308ce103400d8c97031605ec73e80108037119c0aa81110072016c00b8015008e31042d08c230262316a00cc155022200e402d8017002a004c00c84650ac6006c64b8c7b18f230fc36a8bd100620b640be8126803704f428d8c43184a00a464140199912312463e85a1192e30a200ac45f08ba32146248c7d056234e464b8bfd191630a45f3801502f2351a001c0070005004611c805d011d000e75a800104ce000c0098563006a004408781d101e203b4121803b04f20d1c20c85d5005a17f400c843500160b8c16780fc803311a47a68351001631da008c0350026000400d8011023600640e4401b806a07540918019805a090c10d4011802607fc6d5835f017619bc1f98c931bfa10642348d4906a204ac00580c68007123c00982650032000c0008011006a028c00d802b03de038c120823b033a00b4167844119d619bc339858d192617342b880488057064c015401b8356064c11c40118002099c0018019002600440d582291e3200d2008c00104ce000c00c801304ca123c01a833900be00440fc4003803600040ed84ed0026099400c80bb04ce066408f8143006a028c04f8081039e015c7a384230322162c2c885330b9616bc237816b075601c424380030b6e191200dc10f006a36742c5866b0002006c08f4019806a000413380190026123c030802d02de06bc04781bf0382110400582cf0bfe152a030c1d5021e06ec08f812b039e002c6ce8441059e0d842c5404b974631440258c5280b32e6c5ce8033173d011e63f8039178500be0178047002e31aa020c03b05b2311201fc245062d00c65c2803917c5004612180a304f6328c00885d50746018c018819d03de106c11e827101e500c6121827b014617540318ca30746066c20e814303ba172c11e80f308de07a2016c02d006a04d40d2819b044100b60038035026a019c016825304c209ac1218001024201a40948433032a175c04b80a500fe06f406c81150292022c11e8ebb03d900b60c481168023049c78c823a800f000401a80070022004c05d8239036a097c0b740119dce00d40038011037632ac0e440119dce00d40088d9d1956163408d85d7018100467738371000e010c136808f036e097c13c85d50126181c0df80af068e021401b8117095201ba003c013006a00c40088d9f00b23ad4003823b031e07bc12f834704f217642b78037008206942548351005a002c0b6820318ad001e01a80770062001c015c19b024d001e01a85271d6a06cc0ed80a304be08940a18193046a17542eb860700c6172c2c68ead1c5600ac03c8061043e00fc0ee8ca300760cf423f847d083a16ac2b4837f000e12c41538087064901de00981ab0472064c12f810480b300440cc80310392004c05d8eb503aa0d1c02c8465025601040e7800b06a2108c63a40598062004c05d81991d6a027409581cf19fe07240ea834708461164005835118e9013e22f845d00a60c4c02a403582660004092803502ba11040af80130446091423c4035800201640b080351dce157c041862108120eec029814e806b00d40a9815f0026088c02c816103c201dc1078011009e055a03bc15f0026088c1228e910baa181c04484b3026601b60058051064900c6102803080b30164009822280b3057c0008125072a0562016c0590059010602081e6809f00dc254804f026d01ae3068324803f073c00f821e805f2ec40178bb680bb02c408d403f803e00040938193046a07e465185d708f616346468077061e00fc0ee834719b201b201fc001024e088410c80fd006b024c011401f833a023400f81fd006a097412284ed04f2175c1c68158806b07042408034803f02340488159007e007c0e0403f833a02340ac8095033a02340ac8001024e026412981b3014602440ed82450a4e087432f8ca303f217542eb85db08fe11f420c85b10b1a16a40528c451d5a030c03d807902e605042e5803f034e15a42c083c500d6104402e81848133065404ac0690299024612f8001024d0236009822880df002c19240658ac605ea016c02d09f5017e071819b01f9015e0cc81cf00ae047a00bc2c7002d016e164801680b30d3400b4051868a005a027c343002d012e1618016808f0b0400b4039857a005a019c2bb002d00be15c8016805b0fdc00b4025982e025200ec09900bd0036729820c80170a8400b4001802e00341378ebb01220094000836f00160d3c07a400b801a09bc75d8091004a3ad4009800b1d8a04340a3818b02da117c22e8054801700341378ebb012200940008eb5001e02340118013081a002c04f806504aa09e42eb8c93195a11ec016845f01ae378c0c68cd9003a08dc116803903ae07140b7802f041d00b6206834f04e5002e666845f08b2026a000c00d04de3aec0488017004a004c0068eb50046158c1378ebb0122000422e8463199a062c0c683e3021a33a411b822d025e) (ReplayFast.packedGroup 4 0x2e002800b08c611742338019017205c403a8e430aae38341ae8355039a029a005c0050026059401381750016005c00981650abe059c12f8167048a00d4003816f04f20034059817e8017001400c8005029a04a4167800319fe00dc0f38023086a12a4042818100a2002c03582e28033004c0b28017800602b200ac055192e014a008c1a908c60f8c01080b902160d6c2124005800a11640b880c31cfa10d401a8043000600040088267002a15ec0b781f2802b098c0dd40118002000c05f800508ba020c3108044800b004470e8011081a190c002801701560a4c66c8015040e003c01a804302e2106429b82990cca01f42fc81c11b66045a00bc011081a005c00c82070a36003c12a8469048a10646f74019802210340028015009600645d28033174d005e001834f0191005666c8295027d004600a8035002600442b18155003e000c000800f004a094400d82790076175c20c8efb08d239f40688d7d002d006e09581c919560b3c0dd83a105b5005601a80130022158c0aa801f000a0a4c023801506a23ad4000800f004a0104087812b0882047a00ac02f18de02ac00a8bba802f004c013801a8023005c0038013000233fc310801108ce394200bc00702ee33fc3108467008900160098c97000a005c6dc813d081a062c00dc17b0021))) (q (ReplayFast.packedGroup 3 0x4c0088563002a0062008cc970022000c08440118156146c00881650252059c0ba8245043500460698ba5174e00cc025400d81ca0814008400b800a001c64b845908c6119467f80550031001e00580d3000a001c001800d0366082c74d8b99032a07ca006c0050016001c001800d0402082c14281ba801b009c00580d3000e0014001800f020600340ca8b8f173203ac108812d010600fc07b400d81a608ac5c08b8f02fa013c5ca4007806a009c006808f002e001c08f826702dd005e013808f023e091c0b7400d806a002c002800d004e047c11880130472002c08c8205042a040c041804d01cd003608c80030421) (q (ReplayFast.packedGroup 2 0x140cc800703b6069404f8e910baa181c01181e7006e07bc004c085095201b2003c24101c6013401a400580160014003844f0da9001e003800500061882002c00b02e233640038c97000a0004004801102a2039c08780d3032a0162004cd8b1bee0f8c1da8009001a103a008c00b000205c466c8007000a) (ReplayFast.packedGroup 1 0x4002800b000e06740e78221024e08d410c85d501fa181c001802303ce00dc00481dc8017000c0074007800e066c01a4007800a001c00181ac800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21102 : (runProg 6 (evenMask 217) (s21102,get4 s21102 0) p21102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h47 h64 h72 h76 h79 h80 h88 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s21102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5099 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1412,Z5697,Z1412,Z1412⟩,⟨(R Z2653 u56 56),(R Z7489 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3697⟩,⟨⟨(R u106 Z505 106),Z5324,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1659,(R Z5854 u112 112),Z1659,Z1659⟩,⟨Z2959,(R Z7795 u64 64),Z2959,Z2959⟩,(R Z4128 u78 78)⟩,⟨⟨Z969,(R (R Z5454 u96 96) u100 100),Z969,Z969⟩,⟨(R u106 Z2175 106),Z6416,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3081,Z4364⟩,⟨⟨Z1169,(R Z5572 u112 112),Z1169,Z1169⟩,⟨(R u113 Z2506 113),(R (R Z6735 u68 68) u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3378,(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5119 u78 78) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1476 29),(R (R Z5724 u96 96) u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2752,(R (R Z7587 u28 28) u64 64),Z2752,Z2752⟩,Z3762⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5364 u96 96) u102 102),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1770,(R (R Z5988 u28 28) u68 68),Z1770,Z1770⟩,Z2990,(R (R Z4160 u78 78) u103 103)⟩,⟨⟨Z1002,(R (R Z5483 u103 103) u112 112),Z1002,Z1002⟩,⟨Z2209,(R (R Z6492 u64 64) u88 88),Z2209,Z2209⟩,Z3100,(R Z4402 u112 112)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5598 u96 96) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1502 29),(R (R Z5755 u100 100) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2807,(R (R Z7659 u64 64) u88 88),Z2807,Z2807⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5403 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,(R Z6080 u70 70),Z1827,Z1827⟩,Z3020,(R Z4274 u100 100)⟩,⟨⟨Z1042,(R Z5513 u103 103),Z1042,Z1042⟩,⟨(R u12 Z2249 12),Z6560,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3208,Z4447⟩,⟨⟨Z1344,(R Z5624 u102 102),Z1344,Z1344⟩,⟨(R u113 Z2558 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566,Z4687⟩⟩,⟨⟨⟨Z255,(R (R Z5178 u78 78) u112 112),Z255,Z255⟩,⟨(R u29 Z1557 29),(R (R Z5802 u102 102) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u120 Z2877 120),(R (R Z7726 u28 28) u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3875⟩,⟨⟨Z931,Z5430,Z931,Z931⟩,⟨Z1996,Z6256,Z1996,Z1996⟩,Z3046,Z4318⟩,⟨⟨Z1111,(R Z5536 u96 96),Z1111,Z1111⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u120 Z3301 120),Z4503⟩,⟨⟨(R Z1382 u28 28),(R (R Z5658 u96 96) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u113 Z2604 113),(R (R (R Z7127 u28 28) u64 64) u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5103 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1454,Z5705,Z1454,Z1454⟩,⟨(R u120 Z2665 120),(R Z7506 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3718⟩,⟨⟨(R u12 Z522 12),(R Z5330 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5861,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2973,(R Z7839 u64 64),Z2973,Z2973⟩,(R Z4136 u78 78)⟩,⟨⟨Z984,(R (R Z5459 u96 96) u112 112),Z984,Z984⟩,⟨(R u106 Z2183 106),Z6440,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3085,Z4369⟩,⟨⟨(R Z1196 u88 88),(R Z5578 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434,(R Z4549 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5125 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1484 93),(R (R Z5730 u96 96) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u120 Z2764 120),(R Z7622 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3767⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5374 u100 100) u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1786,(R Z6008 u68 68),Z1786,Z1786⟩,Z2999,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨(R Z1011 u28 28),(R Z5494 u112 112),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z2219,(R Z6512 u28 28),Z2219,Z2219⟩,(R u45 (R u29 Z3121 29) 45),Z4414⟩,⟨⟨(R u93 Z1281 93),(R (R Z5603 u96 96) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z6838 u28 28) u64 64) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3512,(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5152 u78 78) u100 100) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1506 29),(R Z5776 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u120 Z2817 120),(R (R Z7677 u64 64) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3847⟩,⟨⟨Z906,(R Z5410 u112 112),Z906,Z906⟩,⟨Z1834,(R (R Z6100 u64 64) u70 70),Z1834,Z1834⟩,Z3029,(R Z4280 u102 102)⟩,⟨⟨(R u93 Z1076 93),Z5520,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u12 Z2260 12),Z6580,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R (R Z3234 u47 47) u64 64),(R Z4452 u112 112)⟩,⟨⟨Z1348,Z5640,Z1348,Z1348⟩,⟨(R u49 Z2577 49),(R (R (R Z6971 u28 28) u70 70) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3578,(R Z4700 u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z5184 u78 78) u112 112),Z267,Z267⟩,⟨(R u93 Z1590 93),(R (R Z5808 u102 102) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7735,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z3879⟩,⟨⟨Z936,Z5437,Z936,Z936⟩,⟨Z2083,(R Z6292 u64 64),Z2083,Z2083⟩,Z3050,(R Z4326 u96 96)⟩,⟨⟨Z1119,(R Z5541 u96 96),Z1119,Z1119⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6676,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3323,Z4512⟩,⟨⟨Z1386,(R Z5666 u100 100),Z1386,Z1386⟩,⟨(R u113 Z2614 113),(R (R Z7169 u64 64) u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639,(R Z5082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5109 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5711 u96 96) u100 100),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u49 Z2682 49),(R Z7538 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩,⟨⟨(R u79 Z556 79),Z5340,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5868 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2979,(R Z4144 u78 78)⟩,⟨⟨Z989,(R (R Z5468 u100 100) u112 112),Z989,Z989⟩,⟨(R u106 Z2187 106),(R Z6456 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3090,(R Z4378 u96 96)⟩,⟨⟨Z1202,Z5585,Z1202,Z1202⟩,⟨(R u113 Z2516 113),(R (R Z6807 u28 28) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3455,(R Z4567 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5132 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1489 93),(R Z5741 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2778,(R (R Z7637 u28 28) u88 88),Z2778,Z2778⟩,Z3784⟩,⟨⟨Z830,(R Z5380 u100 100),Z830,Z830⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6024 u68 68),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3007,(R Z4182 u78 78)⟩,⟨⟨Z1024,(R Z5501 u112 112),Z1024,Z1024⟩,⟨Z2225,(R Z6527 u28 28),Z2225,Z2225⟩,(R u109 (R u93 Z3151 93) 109),(R Z4425 u96 96)⟩,⟨⟨(R u93 Z1299 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2550 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536,(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5160 u78 78) u102 102) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1510 29),(R (R Z5781 u100 100) u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2831,(R Z7688 u28 28),Z2831,Z2831⟩,Z3858⟩,⟨⟨Z921,Z5419,Z921,Z921⟩,⟨(R u45 Z1885 45),(R Z6132 u71 71),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z3033,(R Z4294 u112 112)⟩,⟨⟨(R u93 Z1088 93),Z5526,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6596,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3258,Z4465⟩,⟨⟨Z1355,(R Z5645 u112 112),Z1355,Z1355⟩,⟨(R u49 Z2587 49),(R Z7003 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3596,(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5191 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1594 93),(R Z5816 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2907 49),(R Z7758 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3883⟩,⟨⟨Z953,(R Z5443 u96 96),Z953,Z953⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6380,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3055,(R Z4340 u103 103)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z5553 u102 102),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6696,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3335,(R (R Z4524 u96 96) u103 103)⟩,⟨⟨Z1401,(R Z5674 u102 102),Z1401,Z1401⟩,⟨Z2626,(R (R Z7237 u64 64) u88 88),Z2626,Z2626⟩,Z3645,(R Z5088 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5114 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1471 29),(R (R Z5719 u96 96) u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2734,(R Z7572 u88 88),Z2734,Z2734⟩,Z3758⟩,⟨⟨(R u12 Z569 12),Z5357,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1736 u42 42),(R Z5968 u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u106 Z2986 106),(R (R Z4150 u78 78) u100 100)⟩,⟨⟨Z995,(R Z5478 u102 102),Z995,Z995⟩,⟨Z2198,(R Z6476 u88 88),Z2198,Z2198⟩,Z3096,(R Z4388 u102 102)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z5592,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2522,(R (R (R Z6818 u28 28) u68 68) u88 88),Z2522,Z2522⟩,Z3489,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5138 u78 78) u96 96) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1495 93),(R (R Z5746 u96 96) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2802,(R Z7643 u88 88),Z2802,Z2802⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5388 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1820,(R Z6048 u70 70),Z1820,Z1820⟩,Z3016,Z4254⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5508,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2238,Z6544,Z2238,Z2238⟩,Z3197,(R Z4436 u102 102)⟩,⟨⟨(R Z1328 u28 28),(R Z5619 u102 102),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u113 Z2554 113),(R Z6863 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3559,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5791 u102 102) u103 103) u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7699 u28 28),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z3866⟩,⟨⟨Z926,Z5425,Z926,Z926⟩,⟨Z1943,(R Z6187 u88 88),Z1943,Z1943⟩,Z3038,Z4306⟩,⟨⟨Z1098,Z5531,Z1098,Z1098⟩,⟨(R u109 Z2315 109),Z6640,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263,(R Z4472 u96 96)⟩,⟨⟨Z1359,(R (R Z5653 u96 96) u100 100),Z1359,Z1359⟩,⟨(R u49 Z2591 49),(R (R Z7106 u64 64) u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616,Z4724⟩⟩,⟨⟨⟨(R u12 Z460 12),(R Z5316 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5830 u103 103) u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2942,Z7782,Z2942,Z2942⟩,(R Z3931 u96 96)⟩,⟨⟨Z960,(R Z5449 u112 112),Z960,Z960⟩,⟨(R u106 Z2165 106),(R Z6400 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R Z3076 u28 28),(R Z4351 u112 112)⟩,⟨⟨Z1154,(R Z5558 u102 102),Z1154,Z1154⟩,⟨(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R (R Z6721 u68 68) u70 70),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64)⟩,Z3352,(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z1408,(R Z5679 u102 102),Z1408,Z1408⟩,⟨(R Z2649 u56 56),(R Z7369 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3675,(R (R Z5093 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5100 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1441,(R Z5699 u112 112),Z1441,Z1441⟩,⟨(R Z2654 u56 56),(R Z7500 u64 64),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3703⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5327,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5855 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2961,Z7819,Z2961,Z2961⟩,(R Z4130 u78 78)⟩,⟨⟨Z971,(R (R Z5455 u96 96) u102 102),Z971,Z971⟩,⟨(R u106 Z2176 106),Z6424,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3082,Z4366⟩,⟨⟨Z1170,Z5574,Z1170,Z1170⟩,⟨(R u113 Z2508 113),(R (R Z6738 u68 68) u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5121 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1477 29),(R (R Z5726 u96 96) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2754,(R Z7604 u64 64),Z2754,Z2754⟩,Z3763⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5368 u96 96) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1782,(R Z5992 u68 68),Z1782,Z1782⟩,(R u106 Z2991 106),(R Z4166 u78 78)⟩,⟨⟨Z1005,(R Z5485 u103 103),Z1005,Z1005⟩,⟨(R Z2211 u47 47),(R Z6496 u28 28),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3102,(R Z4403 u112 112)⟩,⟨⟨(R u29 Z1266 29),(R (R Z5599 u96 96) u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u49 Z2527 49),(R (R Z6829 u28 28) u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500,(R (R Z4601 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5145 u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1503 29),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2809 u56 56),(R Z7667 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3830⟩,⟨⟨Z883,Z5406,Z883,Z883⟩,⟨Z1828,(R Z6084 u70 70),Z1828,Z1828⟩,Z3023,(R Z4275 u100 100)⟩,⟨⟨(R u29 Z1044 29),Z5515,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2250,Z6564,Z2250,Z2250⟩,Z3209,(R Z4449 u112 112)⟩,⟨⟨Z1345,(R (R Z5627 u103 103) u112 112),Z1345,Z1345⟩,⟨Z2574,(R (R Z6880 u64 64) u68 68),Z2574,Z2574⟩,Z3572,Z4688⟩⟩,⟨⟨⟨Z256,(R Z5180 u78 78),Z256,Z256⟩,⟨(R u29 Z1564 29),(R Z5804 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z7731 u28 28) u64 64),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,Z3876⟩,⟨⟨Z932,Z5431,Z932,Z932⟩,⟨(R (R Z1998 u40 40) u47 47),Z6268,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z3047,Z4320⟩,⟨⟨Z1114,(R (R Z5537 u96 96) u112 112),Z1114,Z1114⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3313 u96 96) u112 112),Z4507⟩,⟨⟨(R Z1383 u28 28),(R Z5660 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2605 113),(R Z7139 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5104 u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5706,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u120 Z2667 120),(R (R Z7511 u64 64) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3719⟩,⟨⟨(R u79 Z550 79),(R Z5335 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5862,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u106 Z2975 106),(R Z7842 u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R Z4138 u78 78)⟩,⟨⟨Z985,(R Z5461 u96 96),Z985,Z985⟩,⟨(R u106 Z2184 106),Z6444,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3086,Z4370⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5579 u112 112),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5126 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1485 93),(R (R Z5731 u96 96) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u120 Z2771 120),(R Z7629 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3771⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5376 u100 100),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1788,(R Z6012 u68 68),Z1788,Z1788⟩,Z3000,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z1013 u28 28),Z5496,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z2220,(R Z6516 u28 28),Z2220,Z2220⟩,(R u109 (R u93 Z3141 93) 109),Z4416⟩,⟨⟨(R u93 Z1286 93),(R Z5605 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2531 49),(R Z6839 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3524,(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5156 u78 78) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1507 29),(R Z5777 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u120 Z2818 120),(R (R Z7684 u64 64) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3850⟩,⟨⟨Z907,(R Z5411 u112 112),Z907,Z907⟩,⟨Z1838,(R Z6120 u71 71),Z1838,Z1838⟩,Z3030,(R Z4284 u103 103)⟩,⟨⟨(R u93 Z1077 93),(R Z5521 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u12 Z2261 12),Z6584,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R Z3235 u47 47) u64 64),Z4458⟩,⟨⟨Z1350,Z5641,Z1350,Z1350⟩,⟨(R u49 Z2578 49),(R (R Z6975 u70 70) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3589,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5185 u78 78) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5809 u102 102) u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2895 49),(R Z7740 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3880⟩,⟨⟨Z941,(R Z5438 u112 112),Z941,Z941⟩,⟨(R u45 Z2095 45),(R Z6356 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3051,(R Z4328 u96 96)⟩,⟨⟨Z1120,(R (R Z5543 u100 100) u103 103),Z1120,Z1120⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6680,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3325,(R (R Z4517 u96 96) u102 102)⟩,⟨⟨Z1394,(R (R Z5667 u100 100) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2615 113),(R Z7203 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641,(R (R Z5083 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5110 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R (R Z5712 u96 96) u100 100) u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u113 Z2708 113),(R Z7556 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨(R u79 Z557 79),(R Z5347 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,(R u106 Z2982 106),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z990,(R (R Z5473 u102 102) u103 103),Z990,Z990⟩,⟨(R u106 Z2188 106),(R Z6460 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3091,(R Z4380 u96 96)⟩,⟨⟨Z1203,Z5586,Z1203,Z1203⟩,⟨(R u113 Z2518 113),(R Z6808 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456,(R (R Z4569 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5133 u78 78) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1490 93),(R Z5742 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2785 u102 102),(R (R Z7638 u28 28) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5381 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6028 u64 64) u68 68),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3009,(R Z4184 u78 78)⟩,⟨⟨Z1030,(R Z5502 u112 112),Z1030,Z1030⟩,⟨Z2235,(R Z6528 u28 28),Z2235,Z2235⟩,(R Z3180 u64 64),(R Z4426 u96 96)⟩,⟨⟨Z1307,(R Z5614 u100 100),Z1307,Z1307⟩,⟨(R u113 Z2551 113),(R Z6849 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3545,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5162 u78 78) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1531 93),(R (R Z5782 u100 100) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2839 u103 103),(R Z7691 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3860⟩,⟨⟨Z922,(R Z5420 u96 96),Z922,Z922⟩,⟨(R u109 Z1917 109),(R Z6148 u71 71),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3034,(R Z4295 u112 112)⟩,⟨⟨Z1091,(R Z5527 u112 112),Z1091,Z1091⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z6599 u64 64),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3259,Z4466⟩,⟨⟨Z1356,(R Z5646 u112 112),Z1356,Z1356⟩,⟨(R u49 Z2588 49),(R (R Z7008 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5192 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5823 u103 103) u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2921 113),Z7776,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3884⟩,⟨⟨Z954,(R Z5445 u102 102),Z954,Z954⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6384,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3060,Z4346⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R (R Z5554 u102 102) u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),(R Z6700 u64 64),(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64)⟩,Z3337,(R Z4529 u96 96)⟩,⟨⟨Z1404,(R (R Z5675 u102 102) u112 112),Z1404,Z1404⟩,⟨Z2628,(R Z7256 u64 64),Z2628,Z2628⟩,Z3649,(R Z5089 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5115 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1472 29),(R (R (R Z5720 u96 96) u102 102) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2742,(R (R Z7577 u64 64) u88 88),Z2742,Z2742⟩,Z3759⟩,⟨⟨(R u12 Z574 12),(R Z5358 u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1737 u42 42),(R Z5976 u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2987,(R (R Z4151 u78 78) u100 100)⟩,⟨⟨Z996,(R Z5479 u102 102),Z996,Z996⟩,⟨Z2199,(R Z6480 u88 88),Z2199,Z2199⟩,Z3097,(R Z4392 u103 103)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z5593 u112 112),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u49 Z2523 49),(R (R Z6819 u68 68) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491,(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5139 u78 78) u96 96) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1497 93),(R Z5750 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2804,(R Z7646 u88 88),Z2804,Z2804⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5389 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R (R Z6056 u70 70) u88 88),Z1821,Z1821⟩,Z3017,Z4258⟩,⟨⟨(R Z1039 u68 68),Z5509,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2241,Z6548,Z2241,Z2241⟩,Z3205,(R Z4440 u103 103)⟩,⟨⟨(R Z1330 u28 28),(R (R Z5620 u102 102) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u113 Z2555 113),(R (R Z6868 u64 64) u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3560,(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5169 u78 78) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1553,(R (R Z5793 u102 102) u103 103),Z1553,Z1553⟩,⟨(R u120 Z2871 120),(R (R Z7704 u28 28) u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3868⟩,⟨⟨Z927,(R Z5426 u112 112),Z927,Z927⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6192 u28 28),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3042,Z4310⟩,⟨⟨Z1105,(R (R Z5532 u96 96) u100 100),Z1105,Z1105⟩,⟨(R u109 Z2316 109),Z6648,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3291,(R Z4494 u112 112)⟩,⟨⟨Z1360,(R (R Z5654 u96 96) u102 102),Z1360,Z1360⟩,⟨Z2600,(R (R (R Z7107 u28 28) u71 71) u88 88),Z2600,Z2600⟩,Z3617,Z4727⟩⟩,⟨⟨⟨(R u12 Z470 12),(R Z5317 u100 100),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5831 u103 103) u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2946,Z7783,Z2946,Z2946⟩,(R Z3934 u100 100)⟩,⟨⟨Z962,Z5451,Z962,Z962⟩,⟨(R u106 Z2166 106),(R Z6404 u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3077 u28 28) u64 64),(R Z4352 u112 112)⟩,⟨⟨Z1155,(R (R Z5561 u103 103) u112 112),Z1155,Z1155⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R Z6722 u68 68) u70 70),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,Z3357,(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z1409,(R (R Z5682 u103 103) u112 112),Z1409,Z1409⟩,⟨(R Z2650 u56 56),(R Z7382 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3677,(R (R Z5094 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5101 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1443,(R Z5700 u112 112),Z1443,Z1443⟩,⟨(R u120 Z2659 120),(R (R Z7501 u28 28) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3704⟩,⟨⟨Z512,Z5328,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5856 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2967 u42 42),(R Z7822 u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩,(R Z4132 u78 78)⟩,⟨⟨Z979,(R (R Z5456 u96 96) u103 103),Z979,Z979⟩,⟨(R u106 Z2177 106),Z6428,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3083,Z4367⟩,⟨⟨Z1172,Z5575,Z1172,Z1172⟩,⟨(R u113 Z2509 113),(R (R Z6742 u68 68) u71 71),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3432,(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5122 u78 78) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1479 29),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2757 u56 56),Z7612,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3764⟩,⟨⟨(R Z692 u16 16),(R Z5371 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1783,(R Z5996 u68 68),Z1783,Z1783⟩,(R u106 Z2992 106),(R Z4168 u78 78)⟩,⟨⟨Z1008,(R Z5486 u103 103),Z1008,Z1008⟩,⟨(R Z2214 u47 47),(R Z6500 u28 28),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3104,(R Z4404 u112 112)⟩,⟨⟨(R u29 Z1267 29),(R (R Z5600 u96 96) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u49 Z2528 49),(R (R Z6830 u28 28) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505,(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5146 u78 78) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1504 29),(R (R (R Z5763 u100 100) u103 103) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2810 u56 56),(R Z7669 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3842⟩,⟨⟨Z894,Z5407,Z894,Z894⟩,⟨Z1832,(R Z6088 u70 70),Z1832,Z1832⟩,Z3026,(R Z4276 u100 100)⟩,⟨⟨Z1065,(R Z5516 u112 112),Z1065,Z1065⟩,⟨(R u12 Z2251 12),(R Z6568 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3211,(R Z4450 u112 112)⟩,⟨⟨Z1346,(R Z5631 u103 103),Z1346,Z1346⟩,⟨Z2575,(R (R Z6948 u28 28) u70 70),Z2575,Z2575⟩,Z3574,Z4691⟩⟩,⟨⟨⟨Z264,(R Z5181 u78 78),Z264,Z264⟩,⟨(R u29 Z1566 29),(R Z5805 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7732 u28 28) u64 64),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,Z3877⟩,⟨⟨Z933,(R Z5432 u96 96),Z933,Z933⟩,⟨(R (R Z1999 u40 40) u47 47),Z6272,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,Z3048,Z4321⟩,⟨⟨Z1116,(R Z5539 u96 96),Z1116,Z1116⟩,⟨(R u109 Z2323 109),Z6668,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317,Z4508⟩,⟨⟨(R Z1384 u28 28),(R Z5661 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2612 113),(R Z7154 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633,(R (R Z5077 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5106 u78 78) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5707,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u120 Z2672 120),(R Z7517 u28 28),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3721⟩,⟨⟨(R u79 Z551 79),Z5338,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5866 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2976,(R Z4140 u78 78)⟩,⟨⟨Z986,(R Z5462 u96 96),Z986,Z986⟩,⟨(R u106 Z2185 106),(R Z6448 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3087,Z4374⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5580 u112 112),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u113 Z2513 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5127 u78 78) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1486 93),(R (R Z5738 u96 96) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u120 Z2773 120),(R (R Z7634 u28 28) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3773⟩,⟨⟨(R u80 (R u79 Z760 79) 80),(R (R Z5377 u100 100) u112 112),(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨Z1789,(R Z6016 u68 68),Z1789,Z1789⟩,Z3005,(R Z4178 u78 78)⟩,⟨⟨Z1017,Z5498,Z1017,Z1017⟩,⟨Z2223,(R Z6520 u28 28),Z2223,Z2223⟩,(R u109 (R u93 Z3147 93) 109),Z4417⟩,⟨⟨(R u93 Z1287 93),(R Z5606 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2532 49),(R Z6841 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3528,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5157 u78 78) u102 102) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1508 29),(R Z5778 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u120 Z2820 120),(R (R Z7686 u64 64) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3854⟩,⟨⟨Z908,Z5415,Z908,Z908⟩,⟨(R Z1844 u40 40),(R (R Z6124 u71 71) u88 88),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3031,Z4290⟩,⟨⟨(R u93 Z1082 93),(R Z5523 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u12 Z2262 12),Z6588,(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R Z3237 u47 47),Z4462⟩,⟨⟨Z1353,Z5642,Z1353,Z1353⟩,⟨(R u49 Z2579 49),(R (R Z6987 u28 28) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591,(R Z4703 u112 112)⟩⟩,⟨⟨⟨Z319,(R (R Z5186 u78 78) u112 112),Z319,Z319⟩,⟨(R u93 Z1592 93),(R (R Z5810 u102 102) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2901 49),Z7748,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3881⟩,⟨⟨Z943,Z5441,Z943,Z943⟩,⟨(R u45 Z2096 45),(R Z6360 u28 28),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3052,(R Z4332 u100 100)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R Z5545 u100 100),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z2420 109),(R Z6688 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3331,(R (R Z4520 u96 96) u102 102)⟩,⟨⟨Z1395,(R Z5669 u100 100),Z1395,Z1395⟩,⟨(R u113 Z2616 113),(R (R Z7227 u28 28) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642,(R Z5086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5112 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1468 29),(R (R Z5716 u96 96) u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2719 113),(R (R Z7567 u28 28) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3737⟩,⟨⟨(R Z562 u76 76),Z5351,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1733 u42 42),(R (R Z5956 u68 68) u70 70),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u106 Z2984 106),(R (R Z4147 u78 78) u96 96)⟩,⟨⟨Z992,(R Z5475 u102 102),Z992,Z992⟩,⟨Z2189,(R Z6468 u88 88),Z2189,Z2189⟩,Z3093,(R Z4382 u100 100)⟩,⟨⟨Z1206,(R Z5587 u96 96),Z1206,Z1206⟩,⟨(R u113 Z2519 113),(R Z6814 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458,(R (R Z4572 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5136 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1492 93),(R (R Z5744 u96 96) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2787,(R (R Z7641 u28 28) u88 88),Z2787,Z2787⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5382 u102 102) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z6032 u70 70) u71 71),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3011,(R Z4186 u78 78)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5506,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2236,(R (R Z6532 u28 28) u64 64),Z2236,Z2236⟩,(R (R Z3181 u46 46) u64 64),(R Z4428 u96 96)⟩,⟨⟨Z1316,(R Z5616 u100 100),Z1316,Z1316⟩,⟨(R u113 Z2552 113),(R Z6850 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3547,(R (R Z4632 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5163 u78 78) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1533 93),(R Z5787 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u120 Z2867 120),(R (R Z7696 u28 28) u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3861⟩,⟨⟨Z924,(R Z5422 u102 102),Z924,Z924⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6156 u71 71),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3035,(R Z4296 u112 112)⟩,⟨⟨Z1095,Z5529,Z1095,Z1095⟩,⟨(R u109 Z2313 109),(R Z6600 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3260,Z4467⟩,⟨⟨Z1357,Z5651,Z1357,Z1357⟩,⟨(R u49 Z2589 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614,Z4722⟩⟩,⟨⟨⟨(R Z455 u77 77),Z5313,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5827 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2933 113),Z7777,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3885⟩,⟨⟨Z958,(R Z5446 u103 103),Z958,Z958⟩,⟨(R u109 Z2121 109),Z6388,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3066,(R Z4349 u112 112)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z5556 u102 102),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),(R Z6708 u64 64),(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47)⟩,Z3339,(R Z4532 u96 96)⟩,⟨⟨Z1406,(R Z5677 u102 102),Z1406,Z1406⟩,⟨Z2637,(R Z7264 u64 64),Z2637,Z2637⟩,Z3651,(R Z5090 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5116 u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1473 29),(R (R Z5722 u96 96) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2743,(R Z7578 u28 28),Z2743,Z2743⟩,Z3760⟩,⟨⟨(R u12 Z580 12),Z5361,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5980 u68 68),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u106 Z2988 106),(R (R Z4152 u78 78) u100 100)⟩,⟨⟨Z999,(R Z5480 u102 102),Z999,Z999⟩,⟨Z2203,(R Z6484 u88 88),Z2203,Z2203⟩,Z3098,Z4398⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z5596,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u49 Z2524 49),(R (R Z6820 u68 68) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493,(R Z4588 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5140 u78 78) u96 96) u103 103),Z88,Z88⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5751 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2805,(R (R Z7651 u64 64) u88 88),Z2805,Z2805⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5392 u103 103) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R (R Z6060 u28 28) u70 70),Z1822,Z1822⟩,Z3018,Z4262⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5510 u96 96),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2242,Z6552,Z2242,Z2242⟩,Z3206,Z4445⟩,⟨⟨Z1335,(R Z5622 u102 102),Z1335,Z1335⟩,⟨(R u113 Z2556 113),(R Z6870 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3561,Z4683⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5170 u78 78) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1554 29),(R (R Z5794 u102 102) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z7717 u28 28) u64 64),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,Z3873⟩,⟨⟨Z928,Z5428,Z928,Z928⟩,⟨(R (R Z1948 u40 40) u46 46),Z6220,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z3043,Z4313⟩,⟨⟨Z1107,(R (R Z5533 u96 96) u102 102),Z1107,Z1107⟩,⟨(R u109 Z2318 109),(R Z6652 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u120 Z3292 120),(R Z4495 u112 112)⟩,⟨⟨Z1380,(R (R Z5655 u96 96) u103 103),Z1380,Z1380⟩,⟨(R u113 Z2602 113),(R (R Z7111 u71 71) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618,Z4728⟩⟩,⟨⟨⟨(R u12 Z471 12),(R Z5319 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5835 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2947,(R Z7786 u64 64),Z2947,Z2947⟩,Z3963⟩,⟨⟨Z967,Z5452,Z967,Z967⟩,⟨(R u106 Z2173 106),(R Z6408 u28 28),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3079,Z4358⟩,⟨⟨Z1158,(R Z5564 u103 103),Z1158,Z1158⟩,⟨(R u49 Z2490 49),(R (R Z6725 u68 68) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359,(R Z4542 u96 96)⟩,⟨⟨Z1410,(R Z5693 u112 112),Z1410,Z1410⟩,⟨(R Z2651 u56 56),(R Z7387 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3680,(R Z5096 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5102 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1448,(R Z5701 u112 112),Z1448,Z1448⟩,⟨(R u120 Z2661 120),(R Z7505 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3716⟩,⟨⟨(R u12 Z521 12),(R Z5329 u96 96),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5860,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2970 u42 42),(R Z7832 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩,(R Z4134 u78 78)⟩,⟨⟨Z980,(R Z5458 u96 96),Z980,Z980⟩,⟨(R u106 Z2182 106),Z6436,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3084,Z4368⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z5576,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u113 Z2510 113),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3433,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5124 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1483 29),(R (R Z5729 u96 96) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u120 Z2762 120),Z7614,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3765⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5372 u96 96),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1785,(R Z6004 u68 68),Z1785,Z1785⟩,Z2994,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R Z1010 u28 28),(R Z5487 u103 103),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z2215 u47 47),(R Z6508 u28 28),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u45 (R u29 Z3115 29) 45),Z4410⟩,⟨⟨Z1278,(R Z5602 u96 96),Z1278,Z1278⟩,⟨(R u49 Z2529 49),(R (R Z6833 u28 28) u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506,(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5147 u78 78) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1505 29),(R (R Z5774 u100 100) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u120 Z2815 120),(R (R Z7672 u64 64) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3843⟩,⟨⟨Z904,(R Z5409 u112 112),Z904,Z904⟩,⟨Z1833,(R Z6092 u70 70),Z1833,Z1833⟩,Z3028,(R Z4278 u102 102)⟩,⟨⟨(R u93 Z1070 93),Z5519,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u12 Z2252 12),Z6576,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R (R Z3232 u47 47) u64 64),(R Z4451 u112 112)⟩,⟨⟨Z1347,(R Z5638 u112 112),Z1347,Z1347⟩,⟨(R u49 Z2576 49),(R Z6952 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575,(R Z4699 u112 112)⟩⟩,⟨⟨⟨Z265,(R Z5182 u78 78),Z265,Z265⟩,⟨(R u29 Z1568 29),(R Z5806 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z7734,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,Z3878⟩,⟨⟨Z934,(R Z5435 u103 103),Z934,Z934⟩,⟨(R (R Z2001 u40 40) u47 47),Z6280,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3049,(R Z4325 u96 96)⟩,⟨⟨Z1117,(R Z5540 u96 96),Z1117,Z1117⟩,⟨(R u109 Z2325 109),(R Z6672 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318,Z4510⟩,⟨⟨(R Z1385 u28 28),(R Z5662 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2613 113),(R (R Z7162 u64 64) u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635,(R (R Z5080 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5107 u78 78) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1463 u76 76),(R (R (R Z5708 u96 96) u100 100) u102 102),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2678 u100 100),(R (R Z7521 u28 28) u64 64),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3722⟩,⟨⟨(R u79 Z555 79),Z5339,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5867 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u106 Z2978 106),(R Z4142 u78 78)⟩,⟨⟨Z988,(R Z5463 u96 96),Z988,Z988⟩,⟨(R u106 Z2186 106),(R (R Z6452 u28 28) u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3088,(R Z4377 u96 96)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5584,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z6806 u68 68) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3454,(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5129 u78 78) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1488 93),(R Z5740 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u120 Z2775 120),(R (R Z7636 u28 28) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3774⟩,⟨⟨(R u79 (R (R Z776 u71 71) u77 77) 79),(R Z5379 u100 100),(R u79 (R (R Z776 u71 71) u77 77) 79),(R u79 (R (R Z776 u71 71) u77 77) 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6020 u68 68),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3006,(R Z4180 u78 78)⟩,⟨⟨Z1019,(R Z5500 u112 112),Z1019,Z1019⟩,⟨Z2224,(R Z6524 u28 28),Z2224,Z2224⟩,(R u109 (R u93 Z3150 93) 109),Z4420⟩,⟨⟨(R u93 Z1293 93),(R Z5607 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2549 113),(R Z6842 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531,(R Z4619 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5159 u78 78) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1509 29),(R (R Z5780 u100 100) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u120 Z2822 120),(R (R Z7687 u64 64) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3855⟩,⟨⟨Z920,Z5418,Z920,Z920⟩,⟨(R u45 Z1873 45),(R (R Z6128 u28 28) u71 71),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3032,(R Z4293 u112 112)⟩,⟨⟨(R u93 Z1083 93),(R Z5524 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z2271 106),Z6592,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3242,Z4464⟩,⟨⟨Z1354,(R Z5644 u112 112),Z1354,Z1354⟩,⟨(R u49 Z2586 49),(R (R (R Z6991 u28 28) u64 64) u70 70),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3595,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5190 u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5815 u102 102),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2902 49),(R Z7753 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3882⟩,⟨⟨Z946,Z5442,Z946,Z946⟩,⟨(R Z2107 u42 42),Z6368,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3054,(R Z4336 u102 102)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5546 u100 100) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6692,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3333,(R (R Z4521 u96 96) u103 103)⟩,⟨⟨Z1396,(R Z5671 u100 100),Z1396,Z1396⟩,⟨(R u113 Z2617 113),(R Z7235 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644,(R Z5087 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5113 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1469 29),(R (R (R Z5717 u96 96) u102 102) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2731,(R Z7571 u88 88),Z2731,Z2731⟩,Z3756⟩,⟨⟨(R u12 Z567 12),(R Z5353 u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1735,(R (R Z5960 u68 68) u71 71),Z1735,Z1735⟩,Z2985,(R (R Z4148 u78 78) u96 96)⟩,⟨⟨Z993,(R (R Z5476 u102 102) u112 112),Z993,Z993⟩,⟨Z2197,(R Z6472 u88 88),Z2197,Z2197⟩,Z3094,(R Z4384 u100 100)⟩,⟨⟨Z1212,(R Z5589 u102 102),Z1212,Z1212⟩,⟨(R u113 Z2521 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488,(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5137 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1493 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2801,(R (R (R Z7642 u28 28) u64 64) u88 88),Z2801,Z2801⟩,Z3797⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5385 u102 102) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),(R Z6036 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3012,(R Z4188 u78 78)⟩,⟨⟨(R Z1037 u88 88),Z5507,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2237,Z6536,Z2237,Z2237⟩,(R (R Z3182 u46 46) u64 64),(R Z4432 u100 100)⟩,⟨⟨Z1327,(R (R Z5617 u102 102) u103 103),Z1327,Z1327⟩,⟨(R u113 Z2553 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3553,(R Z4640 u103 103)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z5164 u78 78) u102 102),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1535 93),(R Z5788 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u120 Z2868 120),(R Z7698 u28 28),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3864⟩,⟨⟨Z925,(R Z5423 u103 103),Z925,Z925⟩,⟨Z1934,(R Z6164 u71 71),Z1934,Z1934⟩,Z3037,Z4302⟩,⟨⟨Z1096,Z5530,Z1096,Z1096⟩,⟨(R u109 Z2314 109),Z6632,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3261,(R Z4470 u96 96)⟩,⟨⟨Z1358,Z5652,Z1358,Z1358⟩,⟨(R u49 Z2590 49),(R Z7100 u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615,Z4723⟩⟩,⟨⟨⟨Z459,Z5314,Z459,Z459⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5829 u103 103) u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2934 113),(R Z7781 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3886⟩,⟨⟨Z959,Z5448,Z959,Z959⟩,⟨(R u109 Z2128 109),Z6392,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3075 u28 28) u64 64),(R Z4350 u112 112)⟩,⟨⟨Z1148,(R Z5557 u102 102),Z1148,Z1148⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6712 u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3351,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z1407,(R Z5678 u102 102),Z1407,Z1407⟩,⟨Z2648,(R (R Z7352 u28 28) u64 64),Z2648,Z2648⟩,Z3656,(R (R Z5091 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5118 u78 78) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1475 29),(R (R Z5723 u96 96) u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2751,(R Z7582 u28 28),Z2751,Z2751⟩,Z3761⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5363 u96 96) u100 100),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1765,(R (R Z5984 u68 68) u88 88),Z1765,Z1765⟩,(R u106 Z2989 106),(R (R Z4156 u78 78) u102 102)⟩,⟨⟨Z1001,(R Z5482 u103 103),Z1001,Z1001⟩,⟨Z2204,(R Z6488 u88 88),Z2204,Z2204⟩,Z3099,(R Z4401 u112 112)⟩,⟨⟨Z1254,Z5597,Z1254,Z1254⟩,⟨(R u49 Z2525 49),(R (R Z6823 u68 68) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495,(R Z4597 u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5142 u78 78) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1501 29),(R Z5752 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2806,(R Z7654 u88 88),Z2806,Z2806⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5395 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,(R Z6068 u70 70),Z1826,Z1826⟩,Z3019,(R Z4270 u96 96)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5512 u102 102),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2248,Z6556,Z2248,Z2248⟩,Z3207,Z4446⟩,⟨⟨Z1341,(R Z5623 u102 102),Z1341,Z1341⟩,⟨(R u113 Z2557 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564,Z4684⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u77 77),(R (R Z5171 u78 78) u103 103),(R (R (R Z244 u70 70) u71 71) u77 77),(R (R (R Z244 u70 70) u71 71) u77 77)⟩,⟨(R u29 Z1555 29),(R (R Z5795 u102 102) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z7722 u28 28) u64 64),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,Z3874⟩,⟨⟨Z930,Z5429,Z930,Z930⟩,⟨(R Z1949 u46 46),(R Z6232 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3044,Z4314⟩,⟨⟨Z1108,(R (R Z5534 u96 96) u103 103),Z1108,Z1108⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u120 Z3295 120),Z4502⟩,⟨⟨(R Z1381 u28 28),(R Z5657 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2603 113),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619,Z4730⟩⟩,⟨⟨⟨(R u12 Z473 12),(R Z5322 u112 112),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5837 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2957,(R Z7793 u64 64),Z2957,Z2957⟩,(R Z4126 u78 78)⟩,⟨⟨Z968,Z5453,Z968,Z968⟩,⟨(R u106 Z2174 106),Z6412,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3080,Z4359⟩,⟨⟨Z1167,(R Z5565 u103 103),Z1167,Z1167⟩,⟨(R u49 Z2505 49),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3375,(R Z4543 u96 96)⟩,⟨⟨Z1411,Z5695,Z1411,Z1411⟩,⟨Z2652,(R Z7397 u64 64),Z2652,Z2652⟩,Z3684,(R (R Z5097 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21102 ok21102)
