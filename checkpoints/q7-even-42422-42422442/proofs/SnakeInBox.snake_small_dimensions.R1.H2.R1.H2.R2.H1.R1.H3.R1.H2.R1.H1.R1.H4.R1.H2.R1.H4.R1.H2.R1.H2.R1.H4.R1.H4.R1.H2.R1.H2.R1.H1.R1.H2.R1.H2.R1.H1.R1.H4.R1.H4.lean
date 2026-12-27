import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s40412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753998954686) (lf 7305793441184017317910) (lf 57349)) (node (lf 8191210140077751713934) (lf 1135006070465912884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 7527172397661583638574) (lf 1548459) (lf 1548459)) (node (lf 1761493) (lf 936845489918836784) (lf 1761493) (lf 1761493))) (node (node (lf 11208417415) (lf 3440941) (lf 1071984262045827104) (lf 11208417415)) (node (lf 7046897673) (lf 14362001475) (lf 7046897673) (lf 7046897673)) (node (lf 1153027620096901296) (lf 109963377180726) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1585320401457250336) (lf 1062924286098145288) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 87420906365063) (lf 3473751) (lf 1153018272770555942) (lf 87420906365063)) (node (lf 131404458762415) (lf 1008885487811280912) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595131529) (lf 9298167931624653324364) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 6051207673089068548108) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704425477) (lf 10939924496) (lf 1153035866970128452) (lf 5704425477)) (node (lf 134702591025301) (lf 123155906297886) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396576851988690042896) (lf 1044920335231418382) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727329415253) (lf 7674584203072756809742) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1098968476816801824) (lf 1335431)) (node (lf 1351843) (lf 963875879145463872) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 9298113871936450363438) (lf 8389107765) (lf 8389107765)) (node (lf 1007699) (lf 936856485035114564) (lf 1007699) (lf 1007699))) (node (node (lf 1138699) (lf 3506487) (lf 8560036937906308562980) (lf 1138699)) (node (lf 59926672416805) (lf 7526983229984559317008) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 8560036922513145774088) (lf 1892581) (lf 1892581))) (node (node (lf 18143082831881) (lf 3309923) (lf 9076861025044543668262) (lf 18143082831881)) (node (lf 35737416622125) (lf 94568603549726) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 9298167937122211463254) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 7305649320498383061004) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777044238822162438) (lf 1008913529518686238) (lf 8707908152260916215888) (lf 10256777044238822162438)) (node (lf 93694038668630720082395158) (lf 7527091331768779194412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151123) (lf 828747553654112278) (lf 5839151123) (lf 5839151123)) (node (lf 1103514964915290292) (lf 1153035863346249742) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 1107982273275625504) (lf 2483200005)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 1071984265065775208) (lf 8389402717) (lf 8389402717))) (node (node (lf 3020005381) (lf 3227973) (lf 8707691955289546227748) (lf 3020005381)) (node (lf 130304007577765) (lf 95667175669776) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 12885540928) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 8707691939896383438856) (lf 7315726437) (lf 7315726437))) (node (node (lf 82208726765350394861289480) (lf 3375481) (lf 8560226095687728234544) (lf 82208726765350394861289480)) (node (lf 97318457409680) (lf 7084369466302363254814) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323533) (lf 891797947497889800) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 8560172032700990390284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659209) (lf 918828887084204067) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 918828887218683948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509764628) (lf 129752774836256) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986815033) (lf 7305649324896429572116) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 1098986069003108384) (lf 1543577607)) (node (lf 7046750245) (lf 116561319460942) (lf 7046750245) (lf 7046750245)) (node (lf 11806208975238779568160) (lf 12080234548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510338135) (lf 8559928836122088685576) (lf 6510338135) (lf 6510338135))) (node (node (lf 1171471) (lf 3539277) (lf 8781587017975575740452) (lf 1171471)) (node (lf 26941189316623) (lf 7527136352371890192400) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 1135017065582280776) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638247921714299016) (lf 878288798419763216) (lf 8560226100085774745656) (lf 7674638247921714299016)) (node (lf 29140480991253) (lf 7822320294045380313118) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465414) (lf 882790748511567884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 6051207674188580175886) (lf 16040943791) (lf 16040943791))) (node (node (lf 1279072873855746060) (lf 107214061289518) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 532537) (lf 123156845821996) (lf 532537) (lf 532537)) (node (lf 12618104422856248672326) (lf 1071946881670430756) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224719069) (lf 9003056024455457079316) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 548871) (lf 17249050817) (lf 8707754997987748134934) (lf 548871)) (node (lf 35736342749201) (lf 954863182198366262) (lf 35736342749201) (lf 35736342749201)) (node (lf 1564827) (lf 918829986730311726) (lf 1564827) (lf 1564827)) (node (lf 15101239497) (lf 1098975076504469552) (lf 15101239497) (lf 15101239497))) (node (node (lf 1122313) (lf 3457327) (lf 1099008059235991584) (lf 1122313)) (node (lf 3020251147) (lf 15033720928) (lf 3020251147) (lf 3020251147)) (node (lf 680003) (lf 112162400469046) (lf 680003) (lf 680003)) (node (lf 141302345490641) (lf 6493992579054663139336) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96217938911367) (lf 3473755) (lf 8707691956389057855526) (lf 96217938911367)) (node (lf 131403384971407) (lf 9298113855443775946768) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012041) (lf 1135023662652096590) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 792710503452639244) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 878296495940796446) (lf 9076861041537218084932) (lf 14295408787)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724066449) (lf 792718756500865044) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852564533) (lf 9076536752677232869390) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597579) (lf 3547567) (lf 828753594659684384) (lf 1597579)) (node (lf 1351717) (lf 12885426211) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 140750642700356) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 3440955) (lf 6789194542823244169252) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 86871082516496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 900825483825446976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 6789194527430081380360) (lf 1876131) (lf 1876131))) (node (node (lf 44532435656719) (lf 3309933) (lf 8560118009296671146032) (lf 44532435656719)) (node (lf 35737416622097) (lf 7527055295275178770462) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344237589254090412032012) (lf 108862054031430) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 9076536751577721241612) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429642899) (lf 1134993975838007326) (lf 9076861048134287851600) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 8264961094718503436332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 91269867290656) (lf 16309215443) (lf 16309215443)) (node (lf 7986798679) (lf 1153051256509267982) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 936849882931986464) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 112161125417036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 761941) (lf 1099008061853302892) (lf 761941) (lf 761941))) (node (node (lf 112709673787531) (lf 3162439) (lf 1153022670682914852) (lf 112709673787531)) (node (lf 103915460010125) (lf 810727102998806544) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 116561118134336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724190736521) (lf 3539321) (lf 9076861030542101807152) (lf 79724190736521)) (node (lf 1466419) (lf 7896026205547059920926) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 1071941932593037320) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598604) (lf 8707754992490189996044) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237129) (lf 107213927071788) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651826838) (lf 112161729380396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 135248185573408) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693418338862825528) (lf 9002803822876323872788) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 1044943972181000224) (lf 2617368583)) (node (lf 3825524745) (lf 1335374) (lf 3825524745) (lf 3825524745)) (node (lf 106115691389105) (lf 8265105214304626065460) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054815) (lf 7305577260705321746440) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863553039) (lf 3490127) (lf 8707908128071660404772) (lf 43433863553039)) (node (lf 61026049810471) (lf 105562780467216) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 117661166649416) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 9003056017858387312648) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 819734300642795536) (lf 1153049060304551992) (lf 1204243)) (node (lf 64324987297813) (lf 7822338308443889827870) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929432590) (lf 1062934733606715404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 828740400520101902) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 7527091332868290822190) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248573974) (lf 792724804284579878) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609204256956) (lf 936831191234117654) (lf 1153060609204256956) (lf 1153060609204256956))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 792723697592205344) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 12215148598) (lf 6509830161) (lf 6509830161)) (node (lf 855787295240175770) (lf 112161863598126) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123159665344712) (lf 891813891691561016) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 9731907719) (lf 3391797) (lf 140753461166112) (lf 9731907719)) (node (lf 15772000427) (lf 16912449603) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 12214452278) (lf 1728707) (lf 1728707)) (node (lf 17248821457) (lf 8560027915313891016712) (lf 17248821457) (lf 17248821457))) (node (node (lf 783713206245908618) (lf 3440993) (lf 8707745999584586399782) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 6420241643651337650206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181295691) (lf 15033172046) (lf 7181295691) (lf 7181295691)) (node (lf 15638249700) (lf 936825693675978764) (lf 15638249700) (lf 15638249700))) (node (node (lf 117110136283269) (lf 918823944785068062) (lf 9002947965552190685254) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 7084360466799689891884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229187940496) (lf 936833944576983060) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576181) (lf 1153022669206519822) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1089541) (lf 3260681) (lf 1107976775717404704) (lf 1089541)) (node (lf 125906229502117) (lf 1135012667535654947) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 819754093462863924) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 1071965573368102982) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 8707655926492527198244) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 7379472327789397770256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 9298059838636526469184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 8560081958509419560968) (lf 1892515) (lf 1892515))) (node (node (lf 44531361882121) (lf 3244399) (lf 7674728336952530599984) (lf 44531361882121)) (node (lf 4362477585) (lf 95668115193886) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082829) (lf 698139315229851656) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 8707610877302113878028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 9076861061328427384936) (lf 12282159239)) (node (lf 135802505339063) (lf 864785691690139692) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 101165472088096) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 9002686729286012026900) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 1098979471933243424) (lf 11074117765)) (node (lf 819750800901554310) (lf 963882483530252364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564855) (lf 109963242962996) (lf 1564855) (lf 1564855)) (node (lf 15101305045) (lf 630578716770140168) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552868493) (lf 3293511) (lf 8707745998485074772004) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 9297969740255699828752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1153029265873731592) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 3391869) (lf 7674728341350577111096) (lf 114908697059465)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 8781587004781436207116) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1515669) (lf 13087637548) (lf 1515669) (lf 1515669)) (node (lf 3825655861) (lf 11543363628) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 747687706351681572) (lf 16443416773) (lf 16443416773)) (node (lf 1007731) (lf 7305793440084505690132) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 1107994367903711264) (lf 4765048839)) (node (lf 3288637449) (lf 1008922877850550356) (lf 3288637449) (lf 3288637449)) (node (lf 141300197728441) (lf 138550545711156) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827031) (lf 738665108095631368) (lf 1827031) (lf 1827031))) (node (node (lf 43432789794823) (lf 3342673) (lf 1153049058962374692) (lf 43432789794823)) (node (lf 91277957943850287122169870) (lf 7822320286348798918672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 13690847308) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 1153051256106614792) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 900809545336029200) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1008893184392675358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523155985) (lf 78073580224526) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 1098956382188863502) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960966121102950414) (lf 98961281540148) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1007677) (lf 8264961095818015064110) (lf 1007677) (lf 1007677)) (node (lf 16577650887) (lf 936839992360697894) (lf 16577650887) (lf 16577650887)) (node (lf 17249001711) (lf 6493992586751244533782) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 936838887815544864) (lf 1335429)) (node (lf 303139) (lf 105564055650368) (lf 303139) (lf 303139)) (node (lf 532541) (lf 11677581358) (lf 532541) (lf 532541)) (node (lf 778323) (lf 1071957876786708536) (lf 778323) (lf 778323))) (node (node (lf 110510650499205) (lf 3359031) (lf 6494001601647080685604) (lf 110510650499205)) (node (lf 1417261) (lf 6641539514444890226704) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 116560447045686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 6494001586253917896712) (lf 843843) (lf 843843))) (node (node (lf 9346855575561) (lf 3539297) (lf 8707800042780114944038) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 7527046288075924013086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 123159530176596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638233288) (lf 1107962482066194444) (lf 15638233288) (lf 15638233288))) (node (node (lf 47830836371463) (lf 954849988058832926) (lf 9076843028238220197958) (lf 47830836371463)) (node (lf 31339772698647) (lf 7896017206044386557996) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 85222217744406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664330421) (lf 8560181040999756775438) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 936845484885409824) (lf 4630585349)) (node (lf 1026919682631049378) (lf 109962102161480) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592311) (lf 9297978767246163886132) (lf 4362592311) (lf 4362592311)) (node (lf 999920077649821850) (lf 1071971070926241872) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3020005387) (lf 3522881) (lf 7231952429390097743908) (lf 3020005387)) (node (lf 130303739125925) (lf 94567664025616) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834057990151) (lf 112163071557696) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 7231952413996934955016) (lf 1990851) (lf 1990851))) (node (node (lf 26940249612297) (lf 3359091) (lf 7674737344151785357360) (lf 26940249612297)) (node (lf 106114751783057) (lf 810734799580200990) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510062301381) (lf 747682759421771784) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944442740780) (lf 9002839847275296391180) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 118208171532435) (lf 864785690750451747) (lf 1153052362329145452) (lf 118208171532435)) (node (lf 135801968418983) (lf 9298023798844391161900) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509879364) (lf 108862053597216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577650871) (lf 936830091722489876) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 936856480001851424) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 13690830915) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 9298077846437966217268) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 8559919828922833928200) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 8781541981979301953572) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 7822239221555506102288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 112163608428616) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559501) (lf 3506557) (lf 7674737348549831868472) (lf 114910844559501)) (node (lf 8929043885775664726162) (lf 8265006123018195828766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 747682759690207244) (lf 61028331806791) (lf 61028331806791)) (node (lf 1648378493627318350) (lf 9076861010750892507148) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1269907) (lf 900815593925050414) (lf 1269907) (lf 1269907)) (node (lf 466999) (lf 116559775957036) (lf 466999) (lf 466999)) (node (lf 134704470204565) (lf 891802896575283236) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675216444) (lf 9002902902068126203924) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 1098992666072973344) (lf 13355786375)) (node (lf 7046733833) (lf 1135023662652096579) (lf 7046733833) (lf 7046733833)) (node (lf 9445602264933595545776) (lf 7822284278442500816950) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348688) (lf 882780298318970888) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81605370723237347941498886) (lf 3539285) (lf 7231916401692590342182) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 7822338300747308433424) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 9298113888429124780108) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8707502790911056789516) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 107212048023568) (lf 1153030369411907652) (lf 1220629)) (node (lf 134702322573477) (lf 9298113863140357341214) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 828747553117241358) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019665060905138) (lf 6493992582353198022670) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 855771350710796430) (lf 1008913530995081268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 864786791201767470) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 140748629696550) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248936127) (lf 7674584207470803320854) (lf 17248936127) (lf 17248936127)))))) (node (node (node (node (node (lf 90117) (lf 140753462083774) (lf 8560172038198548529174) (lf 90117)) (node (lf 2214846481) (lf 864791188308672547) (lf 2214846481) (lf 2214846481)) (node (lf 1548443) (lf 900815588220796974) (lf 1548443) (lf 1548443)) (node (lf 15101255881) (lf 1044931880975925296) (lf 15101255881) (lf 15101255881))) (node (node (lf 13355901063) (lf 3457325) (lf 1099005860212703264) (lf 13355901063)) (node (lf 10920940896786848202788) (lf 14362894422) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 565315) (lf 918834384776822838) (lf 565315) (lf 565315)) (node (lf 1585320401323032608) (lf 1107960283042938888) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 96216999387271) (lf 3490135) (lf 7231952430489609371686) (lf 96216999387271)) (node (lf 131403519221903) (lf 9664315408) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638077641) (lf 138552156323916) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 8559964867118130970636) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 9664225296) (lf 8707908145663846449220) (lf 5704687637)) (node (lf 103915996881045) (lf 9298167906335885885470) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632502292496) (lf 1062934733740933134) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8389566565) (lf 8560027918612425900046) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1107975676205760544) (lf 1597575)) (node (lf 1368227) (lf 963877535526600768) (lf 1368227) (lf 1368227)) (node (lf 499757) (lf 8265105211006091182126) (lf 499757) (lf 499757)) (node (lf 12765696389844770111562) (lf 1044942876092203076) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1006739467) (lf 3522871) (lf 8707610890496253411364) (lf 1006739467)) (node (lf 59926672416781) (lf 711647911196475408) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 8707610875103090622472) (lf 1925349) (lf 1925349))) (node (node (lf 26939175854089) (lf 3178861) (lf 9076897053841562697766) (lf 26939175854089)) (node (lf 26941189365777) (lf 9297933719155262193694) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162573) (lf 138552827412566) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 7674584201973245181964) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777044239291965446) (lf 10940039198) (lf 9003056057440805912656) (lf 10256777044239291965446)) (node (lf 93696104730989123407855654) (lf 819749695416352812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 1044920335768289302) (lf 14430150867) (lf 14430150867)) (node (lf 1135041811574325428) (lf 8707908115977032499214) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 140749299908640) (lf 4630683653)) (node (lf 3691372583) (lf 1135017065582231619) (lf 3691372583) (lf 3691372583)) (node (lf 4228243487) (lf 7896071253637961613364) (lf 4228243487) (lf 4228243487)) (node (lf 794717) (lf 1108013062084804712) (lf 794717) (lf 794717))) (node (node (lf 5167751181) (lf 3260741) (lf 8781478931584518651940) (lf 5167751181)) (node (lf 103915728511117) (lf 6715425569931664982032) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789314) (lf 1135012667535769664) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 1153022668803866632) (lf 7047258181) (lf 7047258181))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 1153035865627951152) (lf 82209907429036952849072140)) (node (lf 864788446912544912) (lf 7527091324072197799966) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960629957) (lf 936833943771676680) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 1153029266142167052) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416376981) (lf 918828892922937388) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 7822338316140471222316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 130852286480416) (lf 14295916741) (lf 14295916741)) (node (lf 7852597305) (lf 7674584206371291693076) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 1107993268392067104) (lf 2617319431)) (node (lf 3825606695) (lf 117653516173347) (lf 3825606695) (lf 3825606695)) (node (lf 11806208975238779502624) (lf 1135006070466002996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510338127) (lf 8707502788712033533960) (lf 6510338127) (lf 6510338127))) (node (node (lf 17043571204107) (lf 3359055) (lf 9002947946860493013028) (lf 17043571204107)) (node (lf 61026184060967) (lf 864770298527350800) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101532530700077023300) (lf 8265096218100487585864) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9003074085041038983332) (lf 9002947931467330224136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248256140) (lf 774698303698001936) (lf 8707800052675719594040) (lf 936845489248256140)) (node (lf 31339638464533) (lf 109961766567966) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 891797947766325260) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 738668406630514702) (lf 16040911023) (lf 16040911023))) (node (node (lf 1279072875734892564) (lf 1008901980485435427) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617996332616565440534) (lf 1107975678689460260) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224653533) (lf 9076861015148939018260) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155659) (lf 17248821441) (lf 8707908120375079010326) (lf 155659)) (node (lf 53328528793617) (lf 963870381587324982) (lf 53328528793617) (lf 53328528793617)) (node (lf 1466539) (lf 7822338317239982850094) (lf 1466539) (lf 1466539)) (node (lf 1843413) (lf 1107982275759226928) (lf 1843413) (lf 1843413))) (node (node (lf 1140924423) (lf 3506479) (lf 1108015258624950304) (lf 1140924423)) (node (lf 7181017131) (lf 15033172035) (lf 7181017131) (lf 7181017131)) (node (lf 1614019) (lf 9298077847537477845046) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 6789140484234552836104) (lf 15101305041) (lf 15101305041))) (node (node (lf 6420178585566483398790) (lf 3318163) (lf 9002839861568947552294) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 117657408552976) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560226109437932765320) (lf 1008923970718318670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 828739301008474124) (lf 860263) (lf 860263))) (node (node (lf 12147925125) (lf 810734798842003486) (lf 1153051260133146692) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 783720898397323308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 828747553519894548) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 1153011674090078222) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 3178761) (lf 936839987327189024) (lf 1335443)) (node (lf 3557138469) (lf 12886237248) (lf 3557138469) (lf 3557138469)) (node (lf 12953559213) (lf 7084369478396991160372) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 936857584546742342) (lf 1810587) (lf 1810587))) (node (node (lf 13624254603) (lf 3473723) (lf 7305703376888051138596) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 9297870661063897497616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 7231916385199915925512) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398543) (lf 3342701) (lf 8707691961886615994416) (lf 44533509398543)) (node (lf 4362477613) (lf 783713201815928862) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 129752774959212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 6789149493632830849036) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10671546503) (lf 783720904101576748) (lf 1153051260938453072) (lf 10671546503)) (node (lf 101717107957927) (lf 100067101294636) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 91267719807008) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 1153055654555844622) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 1044936275599491104) (lf 11074084997)) (node (lf 100617059360903) (lf 112163272900684) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 7527172400960118521908) (lf 1581247) (lf 1581247)) (node (lf 8389369933) (lf 1108015261108060268) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835723) (lf 3211591) (lf 7305793448880598712356) (lf 112711552835723)) (node (lf 130304812884133) (lf 7822230214356251344912) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575395639430) (lf 9298113881832055013440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316511015053) (lf 3187075) (lf 1153051258790969392) (lf 97316511015053)) (node (lf 3691421747) (lf 8264961087021922041886) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1098963530357309448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 1153030365653811212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1515671) (lf 954870334929666092) (lf 1515671) (lf 1515671)) (node (lf 9076653868811560468630) (lf 954857684640317484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 17181138976) (lf 14832804037) (lf 14832804037)) (node (lf 206716105719864) (lf 7305739396888977145876) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 1062958370958917664) (lf 4764852231)) (node (lf 7046897703) (lf 639043) (lf 7046897703) (lf 7046897703)) (node (lf 141300197744825) (lf 117659824472116) (lf 141300197744825) (lf 141300197744825)) (node (lf 6375989279) (lf 8559955857719852957704) (lf 6375989279) (lf 6375989279))) (node (node (lf 25840603750411) (lf 3178833) (lf 8781695104366632828964) (lf 25840603750411)) (node (lf 61026049777679) (lf 9298023783451228373008) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399367) (lf 9298122893429356281928) (lf 14027399367) (lf 14027399367)) (node (lf 7047274567) (lf 1153049057083326472) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 864770297587589136) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 112160789856286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 1071941932861472780) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 882783596853854222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 18144022421519) (lf 864790088998453300) (lf 18144022421519) (lf 18144022421519)) (node (lf 105565532897460) (lf 819750794927980590) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038389123694614) (lf 828753601303609382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609204125884) (lf 1044917583901622294) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 828752495148040224) (lf 1106053)) (node (lf 6510092321) (lf 12214362166) (lf 6510092321) (lf 6510092321)) (node (lf 1548349) (lf 9298077843139431333934) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 936849887965347896) (lf 778333) (lf 778333))) (node (node (lf 110510650499207) (lf 3424565) (lf 1108019656671526944) (lf 110510650499207)) (node (lf 11745452171) (lf 16913031292) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 1135007169977630774) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 8707601867903835865096) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783713206245908614) (lf 3473761) (lf 8560181054193896308774) (lf 783713206245908614)) (node (lf 8781505959783715651750) (lf 6641602572536254922782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 16912449614) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1044912086343483404) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087049461892) (lf 918841536971112478) (lf 1153035867104346182) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 7379508371979579588652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912656949392) (lf 1044920335634071572) (lf 114912656949392) (lf 114912656949392)) (node (lf 134706483601589) (lf 7305793436785970806798) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 872488965) (lf 3293449) (lf 140748628738080) (lf 872488965)) (node (lf 125905692565637) (lf 918844280247222307) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091053) (lf 7896026217641687826484) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 140750776918086) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3408193) (lf 9002803831672416895012) (lf 1155085)) (node (lf 97318390292645) (lf 7527046280379342618640) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 918839882334961728) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 8707655911099364409352) (lf 1990891) (lf 1990891))) (node (node (lf 26940249612301) (lf 3285391) (lf 8560172052492199690288) (lf 26940249612301)) (node (lf 11215908654132681342992) (lf 6715425577628246376478) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871749) (lf 698140414741495816) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 7674638245168773726220) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429642887) (lf 878300894926897196) (lf 1153051262549065832) (lf 14429642887)) (node (lf 101717107859607) (lf 7822284272944942678060) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 101163324604448) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 738671705165398036) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 1107986671322202144) (lf 13221601413)) (node (lf 1035927981531652258) (lf 1008918477656555596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12819226783) (lf 9298059832039456702516) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 6493884492663606050824) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3342663) (lf 9076680879959936892964) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 7084369458605781860368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 9298167925027583557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7674737322161552801800) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559503) (lf 3416479) (lf 8560172056890246201400) (lf 114910844559503)) (node (lf 12282388627) (lf 864777995108745246) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 698139315498287116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 1153035863212032012) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1515657) (lf 1135001672419213347) (lf 1515657) (lf 1515657)) (node (lf 3825655861) (lf 1135001672419491884) (lf 3825655861) (lf 3825655861)) (node (lf 14295802005) (lf 792723704772952100) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 8560172037099036901396) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3178785) (lf 140750776483872) (lf 9597689991)) (node (lf 7046832165) (lf 14228414548) (lf 7046832165) (lf 7046832165)) (node (lf 141300197728433) (lf 7379562420672666271798) (lf 141300197728433) (lf 141300197728433)) (node (lf 14967038111) (lf 747672307484590088) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863667727) (lf 3375445) (lf 9076861023945032040484) (lf 43433863667727)) (node (lf 97318524510375) (lf 109960827043856) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512009) (lf 7896161338824648720460) (lf 13490512009) (lf 13490512009)) (node (lf 16040927463) (lf 639588115048153100) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 900827137522073616) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 101716973740197) (lf 10603839518) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 738675560569667598) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 1107963581577822222) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613844549654) (lf 954862082686738484) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 516147) (lf 100067235512366) (lf 516147) (lf 516147)) (node (lf 14430036119) (lf 1044926383417786406) (lf 14430036119) (lf 14430036119)) (node (lf 17249001695) (lf 6789140491931134230550) (lf 17249001695) (lf 17249001695))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1044925280483049504) (lf 1597573)) (node (lf 319523) (lf 107215269249088) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 7896161322331974303790) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 1098979474550980664) (lf 778315) (lf 778315))) (node (node (lf 13490004101) (lf 3408183) (lf 6789149506826970382372) (lf 13490004101)) (node (lf 59926403964965) (lf 6715326490739862650896) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681079912863791333380) (lf 9298113876334496874550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 6789149491433807593480) (lf 843811) (lf 843811))) (node (node (lf 18143082831885) (lf 3162467) (lf 8707908129171172032550) (lf 18143082831885)) (node (lf 8781505959233624260750) (lf 774706002561171486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 9298167936022699835476) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 140746883858444) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 1153049061244076102) (lf 47832447049751)) (node (lf 65424767508503) (lf 98967589650476) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 738675561106538518) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 8707754993589701623822) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 1044931877552914464) (lf 1409392645)) (node (lf 1026915284114751620) (lf 109956397858883) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592303) (lf 7379562419573154644020) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1098992668690514000) (lf 1810525) (lf 1810525))) (node (node (lf 3020038157) (lf 3547567) (lf 7305739405685070168100) (lf 3020038157)) (node (lf 130303739125901) (lf 9297933711458680799248) (lf 130303739125901) (lf 130303739125901)) (node (lf 98530627489893313900199942) (lf 954868679756595264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 7305739390291907379208) (lf 1990819) (lf 1990819))) (node (node (lf 44532435656713) (lf 3252619) (lf 8560181059691454447664) (lf 44532435656713)) (node (lf 106114751766673) (lf 7822230222052832739358) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323589) (lf 792718755695558664) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1153022669072302092) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488007) (lf 864785697394393132) (lf 9076897092324469669996) (lf 100615985488007)) (node (lf 135801968418967) (lf 7527172396562072010796) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544200348022960848916) (lf 108859906113568) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1112522164304265398) (lf 1044916484389994516) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7231862348606289805445) (lf 3293463) (lf 1044942872669356064) (lf 7231862348606289805445)) (node (lf 3288653861) (lf 13691805772) (lf 3288653861) (lf 3288653861)) (node (lf 35737953509409) (lf 954862082686828596) (lf 35737953509409) (lf 35737953509409)) (node (lf 16980353229) (lf 8707493781512778776584) (lf 16980353229) (lf 16980353229))) (node (node (lf 918828891648401546) (lf 3440973) (lf 9002902910864219226148) (lf 918828891648401546)) (node (lf 8707709976289488437388) (lf 100065222246416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 954873077803106376) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 9076689871766028861448) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559497) (lf 3539325) (lf 8560181064089500958776) (lf 114910844559497)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 792718755963994124) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648378493627318318) (lf 1153051256375050252) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1269899) (lf 918829992434565166) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 9298113870836938735660) (lf 4362543157) (lf 4362543157)) (node (lf 9003002017000365523092) (lf 936838892849070116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 8560226080294565445652) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134610055) (lf 3457321) (lf 1107999865461932064) (lf 10134610055)) (node (lf 3825606665) (lf 1135023667417153620) (lf 3825606665) (lf 3825606665)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600452128) (lf 891787497707929608) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 81605370723245044590043142) (lf 3359063) (lf 7674638259462424887334) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 112159850332176) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 117661435084876) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1152999579327774732) (lf 16577847527) (lf 16577847527))) (node (node (lf 3556941843) (lf 1008895936393117712) (lf 8560226106682844512324) (lf 3556941843)) (node (lf 103916265447589) (lf 8265105202209998159902) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 882790748645785614) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 6789140487533087719438) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 12080021539) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11585104751533025017898) (lf 7822284274044454305838) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798001593970114710) (lf 828759098861748272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577847519) (lf 8560027923010472411158) (lf 16577847519) (lf 16577847519)))))) (node (node (node (node (node (lf 286725) (lf 135255903944894) (lf 8707745990788493377558) (lf 286725)) (node (lf 4362346527) (lf 864791188510081078) (lf 4362346527) (lf 4362346527)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 1843415) (lf 1062946279485440048) (lf 1843415) (lf 1843415))) (node (node (lf 13356032135) (lf 3506477) (lf 1108013059601661984) (lf 13356032135)) (node (lf 1400875) (lf 1135024762163740739) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 7822338321638029361206) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 140746615422984) (lf 15101321425) (lf 15101321425))) (node (node (lf 96217938927759) (lf 3359067) (lf 7674674288259443916838) (lf 96217938927759)) (node (lf 96218744414351) (lf 1134986279256702992) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399305) (lf 963886874261880910) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 738667307118886924) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645083369476) (lf 13087408144) (lf 9003056050843736145988) (lf 10182981059645083369476)) (node (lf 134702859460773) (lf 138549069316126) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396644407632368042000) (lf 1071941932995690510) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566549) (lf 8781388847497343172622) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1204363) (lf 3482023) (lf 140748494503968) (lf 1204363)) (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 117659421818926) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 1062957274601717828) (lf 1827037) (lf 1827037))) (node (node (lf 5033271307) (lf 3359035) (lf 9002758795676143108132) (lf 5033271307)) (node (lf 59926403915789) (lf 7822131135164449013776) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 138550679928886) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 9002758780282980319240) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898505) (lf 3195245) (lf 7231952435987167510576) (lf 44531361898505)) (node (lf 4362477615) (lf 6715398556030482104350) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 8560027917512914272268) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546515) (lf 10603749406) (lf 1153049061915164752) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 7822239236948668891180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1062934734277804054) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 1153049057485979662) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3260687) (lf 882806686598234144) (lf 4630814725)) (node (lf 6912663591) (lf 1135017070347386952) (lf 6912663591) (lf 6912663591)) (node (lf 12953575607) (lf 8265006135112823734324) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 140753058881640) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 9002839860469435924516) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 7084360451406527102992) (lf 130304812916909) (lf 130304812916909)) (node (lf 963880284776317062) (lf 7896161332227578953792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 8707908134668730171440) (lf 82209907429036952849072136)) (node (lf 105564995960976) (lf 819741998834958366) (lf 105564995960976) (lf 105564995960976)) (node (lf 121509793800333) (lf 1044920334828765192) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 7674737324360576057356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237141) (lf 918841537910636588) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925142) (lf 7896125292435443646508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416787) (lf 134150821412896) (lf 16443416787) (lf 16443416787)) (node (lf 206716105818216) (lf 8560027921910960783380) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 140750642249760) (lf 4764803079)) (node (lf 3288653833) (lf 117653516173379) (lf 3288653833) (lf 3288653833)) (node (lf 11806208975238511067168) (lf 7896161325630509187124) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6510338079) (lf 1152999579059339272) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603766799) (lf 3408207) (lf 9076734923155465437220) (lf 25840603766799)) (node (lf 61026184060943) (lf 7822284257551779889168) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512069) (lf 116561655005256) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1153035862943596552) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248256136) (lf 783715955024183312) (lf 1153035866164822072) (lf 936845489248256136)) (node (lf 64325255864357) (lf 9298059819944828796958) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364581849158054887438) (lf 936833944040112140) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131407344877742) (lf 747675606019473422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1279072875734892556) (lf 1008901984982138926) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 12416639157) (lf 98967723868206) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 140748495478820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224653501) (lf 738672804677025814) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 286739) (lf 141304224555201) (lf 9076861016248450646038) (lf 286739)) (node (lf 53330676293663) (lf 1008906383028650038) (lf 53330676293663) (lf 53330676293663)) (node (lf 1466523) (lf 7896125293534955274286) (lf 1466523) (lf 1466523)) (node (lf 1745097) (lf 140749300785200) (lf 1745097) (lf 1745097))) (node (node (lf 4899086345) (lf 3326257) (lf 140753326932000) (lf 4899086345)) (node (lf 11745468587) (lf 15033983072) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 954863182198456374) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 7305649318299359805448) (lf 17248821469) (lf 17248821469))) (node (node (lf 711647915559436422) (lf 3375457) (lf 9076626837863919976486) (lf 711647915559436422)) (node (lf 131404458746023) (lf 123154966773776) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 14362001486) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 882782497342226444) (lf 860233) (lf 860233))) (node (node (lf 14295408773) (lf 864780749256523806) (lf 8560226107782356140102) (lf 14295408773)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085524113) (lf 882790749048438804) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 9002758783581515202574) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1044926379994693664) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 12885450816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980123837) (lf 7379517383576880857140) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 1044943975603830854) (lf 1827027) (lf 1827027))) (node (node (lf 11476787339) (lf 3522875) (lf 7674638258362913259556) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 6715389541134645952528) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 7896107289032050409536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 7305703361494888349704) (lf 1990887) (lf 1990887))) (node (node (lf 18143082815497) (lf 3162479) (lf 1153022671488221232) (lf 18143082815497)) (node (lf 3288702993) (lf 7895990176750040891422) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082885) (lf 698134917183275016) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 7674593209172499939340) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 878297596391964716) (lf 1153055658985029712) (lf 12282224791)) (node (lf 135802102669491) (lf 9297978762848117375020) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 96767425511456) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 6051207677487115059220) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 1062950674377408544) (lf 13221568645)) (node (lf 127005875364007) (lf 954875284275494988) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 900818886755680308) (lf 12819292335) (lf 12819292335)) (node (lf 761933) (lf 140753327317100) (lf 761933) (lf 761933))) (node (node (lf 95117487743109) (lf 3227975) (lf 7674728330355460833316) (lf 95117487743109)) (node (lf 130303739076749) (lf 8264952072126085890064) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 8265105220901695832128) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3219847) (lf 1153056756349190192) (lf 114908697059469)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 1107970729612066824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 8560226075896518934540) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12416360585) (lf 11544059948) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 963864884029276204) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 17180876832) (lf 16443482325) (lf 16443482325)) (node (lf 206715971502136) (lf 8560117993903508357140) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 1071965570347876384) (lf 2617434119)) (node (lf 7046750217) (lf 1597518) (lf 7046750217) (lf 7046750217)) (node (lf 141300197744817) (lf 9298122882434240004148) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843423) (lf 7305586267904576503816) (lf 1843423) (lf 1843423))) (node (node (lf 43432789794827) (lf 3211601) (lf 9003056033251550101540) (lf 43432789794827)) (node (lf 91276186993368266130636814) (lf 7527172381168909221904) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035271) (lf 123158724870216) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 9003074032256896827400) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 1153051259327840312) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 954849988058923038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523156041) (lf 1098963530625744908) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 936826793187606542) (lf 16577896691) (lf 16577896691))) (node (node (lf 52229017165847) (lf 918841538447507508) (lf 52229017165847) (lf 52229017165847)) (node (lf 516157) (lf 7822239238048180518958) (lf 516157) (lf 516157)) (node (lf 16577650899) (lf 882796796832153638) (lf 16577650899) (lf 16577650899)) (node (lf 1153060608667254972) (lf 1107967979624333334) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 882795691481792544) (lf 1138821)) (node (lf 53330676293649) (lf 918841539252813888) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362575925) (lf 963865983540903982) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 1044936279022436408) (lf 761939) (lf 761939))) (node (node (lf 13490004103) (lf 3506485) (lf 140753863868448) (lf 13490004103)) (node (lf 15772016811) (lf 6346391609265000529936) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 7896161326730020814902) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 9002749773083725561864) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3490145) (lf 8707755006783841157158) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 6715389548831227346974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 117661971955796) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 1062926485121400844) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 86866653634590) (lf 8707908146763358076998) (lf 1237015)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 123159329734800) (lf 1062934734143586324) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664461525) (lf 8560172033800502018062) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 828759092217905184) (lf 1409359877)) (node (lf 125906229436549) (lf 918844288233209928) (lf 125906229436549) (lf 125906229436549)) (node (lf 1135012671898681516) (lf 8264961099116549947444) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667))) (node (node (lf 1140957195) (lf 3473729) (lf 9076590807967389319204) (lf 1140957195)) (node (lf 97318390292621) (lf 774698305979777040) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834058006599) (lf 7822338327135587500096) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 9002803816279254106120) (lf 1925315) (lf 1925315))) (node (node (lf 44532435656717) (lf 3342703) (lf 8707746005082144538672) (lf 44532435656717)) (node (lf 106114751783085) (lf 7084360459103108497438) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 85221278220296) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 1153018271025725452) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 1153052362060709992) (lf 14429905047)) (node (lf 135802102669479) (lf 8265006130714777223212) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 107762541953056) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 792714901499150356) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 140749836845088) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1008918479804039244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1564847) (lf 7822338320538517733428) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 6789032397843495747592) (lf 16980386013) (lf 16980386013))) (node (node (lf 774698310208405636) (lf 3457353) (lf 7674737337554715590692) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 7527091316375616405520) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 138551351017536) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316510998665) (lf 3441021) (lf 8707746009480191049784) (lf 97316510998665)) (node (lf 16308953267) (lf 7822284265248361283614) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 85221546655756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8707908114877520871436) (lf 1957999) (lf 1957999))) (node (node (lf 101165137297544) (lf 1135001675037114412) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362543159) (lf 7896161321232462676012) (lf 4362543159) (lf 4362543159)) (node (lf 16443416725) (lf 828752501791981604) (lf 16443416725) (lf 16443416725)) (node (lf 14020088513050675347548) (lf 8560181044298291658772) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 1044949469739221024) (lf 10134560903)) (node (lf 3825508361) (lf 14227767363) (lf 3825508361) (lf 3825508361)) (node (lf 141300197695665) (lf 7527136373262611120182) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 792708304429383688) (lf 1826975) (lf 1826975))) (node (node (lf 81604190059559036492267526) (lf 3391829) (lf 1153052357497307172) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 9298059812248247402512) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 8265096220299510841420) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 6051171644292049518604) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161436819) (lf 918823943845543952) (lf 9002902928456405270596) (lf 14161436819)) (node (lf 134702591025331) (lf 1134993975838097438) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523123217) (lf 747682759824424974) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 140747018076174) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613844549646) (lf 963869282075697204) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 516139) (lf 7379562416274619760686) (lf 516139) (lf 516139)) (node (lf 16577650839) (lf 1062940781927301158) (lf 16577650839) (lf 16577650839)) (node (lf 17249001663) (lf 7231862349700968775702) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 1062939679260966944) (lf 1138823)) (node (lf 352291) (lf 954868679756505152) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 8265096203806836424750) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 891820488761327684) (lf 1007711) (lf 1007711))) (node (node (lf 13490069641) (lf 3424567) (lf 7305658340891777351716) (lf 13490069641)) (node (lf 59926403964941) (lf 7084261372214724771856) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115941660810297348) (lf 117659958689846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 7231871349203642138632) (lf 942147) (lf 942147))) (node (node (lf 26939175854093) (lf 3195235) (lf 9003056034351061729318) (lf 26939175854093)) (node (lf 1450033) (lf 7822194193255813709854) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 138552693194836) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 6789140486433576091660) (lf 7315742763) (lf 7315742763))) (node (node (lf 10256632915856606773254) (lf 963877533244899358) (lf 9076861042636729712710) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 9297969755648862617644) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 747682760361295894) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 8560226076996030562318) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 1062946276330831904) (lf 2483134469)) (node (lf 1026919682161262724) (lf 109964249645128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592287) (lf 7527136372163099492404) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1107999867945271376) (lf 6510321749) (lf 6510321749))) (node (node (lf 5167521805) (lf 3178821) (lf 7674674287159932289060) (lf 5167521805)) (node (lf 103915728511141) (lf 6715398548333900709904) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217785703672605851654) (lf 963875879145553984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 7674674271766769500168) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398537) (lf 3277175) (lf 8707755012281399296048) (lf 44533509398537)) (node (lf 864788446912544912) (lf 98966650126366) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724033677) (lf 828747552714588168) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 7305793435686459179020) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 878307491996762156) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 7896107278036934131756) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262509879316) (lf 114359611818016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913385) (lf 1107966880112705556) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1105927) (lf 3375389) (lf 1062957271447273504) (lf 1105927)) (node (lf 3825524773) (lf 1135019264605519939) (lf 3825524773) (lf 3825524773)) (node (lf 96716463925156082222497824) (lf 963869282075787316) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135030266232471756) (lf 1152998479547695112) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 918828891447050372) (lf 3457357) (lf 8560226089090658467876) (lf 918828891447050372)) (node (lf 1433647) (lf 9297978747454954586128) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 963880277192065096) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1153030365385375752) (lf 16443547845) (lf 16443547845))) (node (node (lf 792713258540826760) (lf 3383707) (lf 8707755016679445807160) (lf 792713258540826760)) (node (lf 31339638579237) (lf 9298023791147809767454) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 792710508485935116) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503516619794991923246) (lf 1153052355886694412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214764557) (lf 918841538044854318) (lf 2214764557) (lf 2214764557)) (node (lf 4362543157) (lf 117659287601196) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 8707800032884510294036) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 140751447654432) (lf 11208351879)) (node (lf 7046897713) (lf 1008923977362178134) (lf 7046897713) (lf 7046897713)) (node (lf 1153027620231151792) (lf 105565330604086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457348640) (lf 936823494652723208) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 87420906365067) (lf 3408215) (lf 8560081975002093977638) (lf 87420906365067)) (node (lf 131403519221927) (lf 9298077826646756917264) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012101) (lf 9298122895628379537484) (lf 15638012101) (lf 15638012101)) (node (lf 16040911047) (lf 6789068428839538032652) (lf 16040911047) (lf 16040911047))) (node (node (lf 5704425491) (lf 1008913528579162128) (lf 8707800059272789360708) (lf 5704425491)) (node (lf 101716973625493) (lf 117658348077086) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 891797947900542990) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566579) (lf 7231862345302922264590) (lf 8389566579) (lf 8389566579))) (node (node (lf 999903581552459926) (lf 12080930868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 15101255893) (lf 882802294390292528) (lf 15101255893) (lf 15101255893)) (node (lf 140753999085790) (lf 9002749780780306956310) (lf 140753999085790) (lf 140753999085790)))))) (node (node (node (node (node (lf 90119) (lf 17249050849) (lf 8560181045397803286550) (lf 90119)) (node (lf 6509830175) (lf 100066497511478) (lf 6509830175) (lf 6509830175)) (node (lf 1564843) (lf 9298059828740921819182) (lf 1564843) (lf 1564843)) (node (lf 1761481) (lf 1071953478740197424) (lf 1761481) (lf 1761481))) (node (node (lf 7305658333200028598407) (lf 3359023) (lf 140753058463776) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 15033172003) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 7896125297933001785398) (lf 614467) (lf 614467)) (node (lf 17248821471) (lf 6125057697579801018376) (lf 17248821471) (lf 17248821471))) (node (node (lf 96217938911371) (lf 3391835) (lf 8560118003799113007142) (lf 96217938911371)) (node (lf 131403384971431) (lf 116557896908816) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 14227767374) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 747674506507845644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12147925139) (lf 774708756708950046) (lf 1153049061109858372) (lf 12147925139)) (node (lf 134702322458773) (lf 7379481350381815316524) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 738675560972320788) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 9002749776382260445198) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335435) (lf 3514795) (lf 792724797103849504) (lf 1335435)) (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 1024061) (lf 123156980039726) (lf 1024061) (lf 1024061)) (node (lf 1810643) (lf 1071964473856475204) (lf 1810643) (lf 1810643))) (node (node (lf 5033287691) (lf 3391803) (lf 1153012775078117412) (lf 5033287691)) (node (lf 90671650296583557193433100) (lf 8264852992934283558928) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1153012773199069192) (lf 1876163) (lf 1876163))) (node (node (lf 26940249612303) (lf 3244397) (lf 7674674293757002055728) (lf 26940249612303)) (node (lf 3288719377) (lf 7084333437505344225310) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947140) (lf 85221278965768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8707601870102859120652) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 13087522846) (lf 8781713142954398154832) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 7896026213243641315372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 90170355646496) (lf 14295916691) (lf 14295916691)) (node (lf 7986896983) (lf 9076861011850404134926) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 891813885987192864) (lf 9463472261)) (node (lf 56628540137479) (lf 112155421147171) (lf 56628540137479) (lf 56628540137479)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1071986464089030764) (lf 8389369941) (lf 8389369941))) (node (node (lf 95117487743115) (lf 3342661) (lf 9076626836764408348708) (lf 95117487743115)) (node (lf 130304007577741) (lf 7379508356586416799760) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 8265096213702441074752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 1153049059767681072) (lf 82209907429036952849055752)) (node (lf 105564995944592) (lf 7822239229252087496734) (lf 105564995944592) (lf 105564995944592)) (node (lf 130305886822541) (lf 1062934733338279944) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 8560181039900245147660) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416376969) (lf 94568939372588) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916693) (lf 135250333057056) (lf 14295916693) (lf 14295916693)) (node (lf 206716105818168) (lf 6789149498030877360148) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 936857579513495584) (lf 1543626759)) (node (lf 7046832167) (lf 117660831105102) (lf 7046832167) (lf 7046832167)) (node (lf 11806208974138999439392) (lf 116560312827956) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 6376054863) (lf 6789068426640514777096) (lf 6376054863) (lf 6376054863))) (node (node (lf 43432789811215) (lf 3457359) (lf 1153035864822644772) (lf 43432789811215)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 9298113886230101524552) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248239752) (lf 878297594512916496) (lf 8707908139066776682552) (lf 936845489248239752)) (node (lf 64325255864341) (lf 918821190637289502) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465358) (lf 1044920335097200652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 792711602964267022) (lf 1990771) (lf 1990771))) (node (node (lf 1279072875734794252) (lf 11677319203) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953526455) (lf 7379517380278345973806) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419007622332438) (lf 140748495216676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153060609204256988) (lf 891795194289324054) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 548883) (lf 141304157438144) (lf 747687700647411744) (lf 548883)) (node (lf 4362346513) (lf 1008913531129298998) (lf 4362346513) (lf 4362346513)) (node (lf 1400987) (lf 8265060175009817395246) (lf 1400987) (lf 1400987)) (node (lf 1843401) (lf 882806692436803640) (lf 1843401) (lf 1843401))) (node (node (lf 9740205138888510980100) (lf 3375413) (lf 1108016358136594464) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 16912769148) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 1008906378532208694) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 7674584199774221926408) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 783705509597364358) (lf 3408225) (lf 1153022670817132582) (lf 783705509597364358)) (node (lf 131403384938639) (lf 138548129792016) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 1135024762163740750) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 891789696731185164) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14295670933) (lf 878307491057238046) (lf 8707800060372300988486) (lf 14295670933)) (node (lf 9002839869819446395028) (lf 95669054717996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 891797948303196180) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 8560117990604973473806) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 1098969576328445984) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 1062958374113345606) (lf 1827019) (lf 1827019))) (node (node (lf 13624270987) (lf 3350935) (lf 8560081973902582349860) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 7084324422609508073488) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 7674638242969750470664) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 3211631) (lf 7305793455477668479024) (lf 26939175837705)) (node (lf 35737416605713) (lf 8264925058224903012382) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323595) (lf 698136016694919176) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478765) (lf 8560036924712169029644) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429708439) (lf 810742494416699427) (lf 9003074085033454960744) (lf 14429708439)) (node (lf 105015777091751) (lf 7527136367765052981292) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 96765278027808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 8559964871516177481748) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 1071957873766367264) (lf 10000375941)) (node (lf 127005338427527) (lf 963882476215304259) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 7822320306140008218676) (lf 12819292319) (lf 12819292319)) (node (lf 1024093) (lf 5460866824533992112136) (lf 1024093) (lf 1024093))) (node (node (lf 112709673787525) (lf 3260743) (lf 8560172045895129923620) (lf 112709673787525)) (node (lf 130304812884109) (lf 98965710602256) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453701) (lf 117660629778496) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 9076680864566774104072) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 3375485) (lf 7305793459875714990136) (lf 97316511015049)) (node (lf 12148170899) (lf 9297978755151535980574) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 140747891343368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 8707800028486463782924) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1220745) (lf 11543273516) (lf 1220745) (lf 1220745)) (node (lf 35737953558581) (lf 1008900880974069804) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803989) (lf 747687708499165220) (lf 14832803989) (lf 14832803989)) (node (lf 1024123) (lf 9002839851673342902292) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 1098987168514752544) (lf 4764917767)) (node (lf 3825606693) (lf 963886874261880899) (lf 3825606693) (lf 3825606693)) (node (lf 106115557171377) (lf 123157382692916) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 8559964864919107715080) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603750407) (lf 3244369) (lf 9076843009546522525732) (lf 25840603750407)) (node (lf 91277957943850287122169894) (lf 900799095546380304) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614601) (lf 138551887888456) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 9076861008551869251592) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 963857187447881758) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 85221680873486) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662547) (lf 1044913185855111182) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551816850933027094542) (lf 98966985883700) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 14430134423) (lf 891803996086911014) (lf 14430134423) (lf 14430134423)) (node (lf 1139544861982818492) (lf 6125057705276382412822) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 891802890870751264) (lf 1204357)) (node (lf 10625756967207516225552) (lf 105558351282211) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362575917) (lf 1008901980485697582) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 1062950677531951160) (lf 1007709) (lf 1007709))) (node (node (lf 9731907717) (lf 3522869) (lf 140753998102560) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 6420178585559972954128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 8265096208204882935862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876645) (lf 1153011673687425032) (lf 876645) (lf 876645))) (node (node (lf 1187857) (lf 3514795) (lf 8560226090190170095654) (lf 1187857)) (node (lf 8781505959783715651726) (lf 7084324430306089467934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772246155) (lf 9298122900026426048596) (lf 15772246155) (lf 15772246155)) (node (lf 15638249672) (lf 1098955282677235724) (lf 15638249672) (lf 15638249672))) (node (node (lf 47830836371475) (lf 107212987547678) (lf 9003056051943247773766) (lf 47830836371475)) (node (lf 34638441930791) (lf 7822230229749414133804) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329702032) (lf 1071941933398343700) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664461493) (lf 8707745986390446866446) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 882802288551657504) (lf 2483101701)) (node (lf 810742502000967812) (lf 109956397858851) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1062963871671484496) (lf 1663131) (lf 1663131))) (node (node (lf 42332338626571) (lf 3506497) (lf 1153018272636338212) (lf 42332338626571)) (node (lf 130304007577771) (lf 7822194185559232315408) (lf 130304007577771) (lf 130304007577771)) (node (lf 56630687948871) (lf 7896125303430559924288) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 1153018270757289992) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398541) (lf 3482023) (lf 1153029268558086192) (lf 44533509398541)) (node (lf 97318524526737) (lf 7527082316872943042590) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871693) (lf 738675560167014408) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845393964) (lf 8560117989505461846028) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 100615985488019) (lf 878301994438541356) (lf 9076870070726705397868) (lf 100615985488019)) (node (lf 135802102669463) (lf 105564659515436) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 107760394469408) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 882786895388737556) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221666949) (lf 3211543) (lf 891820483057057824) (lf 13221666949)) (node (lf 1035927981061849222) (lf 13691543628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1564831) (lf 112162266251316) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 7674476113383164837896) (lf 14832804045) (lf 14832804045))) (node (node (lf 918813498284261508) (lf 3375437) (lf 8560181053094384680996) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 819734302253563920) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 918844280381472840) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697043081) (lf 3473789) (lf 1153029269094957112) (lf 114908697043081)) (node (lf 16308920467) (lf 7896071241543333707806) (lf 16308920467) (lf 16308920467)) (node (lf 44535523139599) (lf 738675560435449868) (lf 44535523139599) (lf 44535523139599)) (node (lf 61030076637231) (lf 9003056020057410568204) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1302683) (lf 1135014320024813612) (lf 1302683) (lf 1302683)) (node (lf 4362543159) (lf 8265096202707324796972) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206549) (lf 882795697320525860) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020088513050675347516) (lf 8707754996888236507156) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 1062963868517138464) (lf 11208302727)) (node (lf 7046897701) (lf 14228676692) (lf 7046897701) (lf 7046897701)) (node (lf 869299194305118384) (lf 864791189248278582) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 828737101985218568) (lf 1843297) (lf 1843297))) (node (node (lf 81605370651179753903570950) (lf 3424597) (lf 6789194543922755797030) (lf 81605370651179753903570950)) (node (lf 131403519221931) (lf 918813494055895056) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399365) (lf 116561923440716) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 7674485122781442850828) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 9076689904751377694788) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412305) (lf 792718756098211854) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 6125057700878335901710) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777367054) (lf 1008905283517022260) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1007679) (lf 7527136368864564609070) (lf 1007679) (lf 1007679)) (node (lf 135804653068487) (lf 1071947981182058534) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248936159) (lf 7305649325995941199894) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1071946878649925664) (lf 1204359)) (node (lf 417827) (lf 963875879145439267) (lf 417827) (lf 417827)) (node (lf 499765) (lf 116559910174766) (lf 499765) (lf 499765)) (node (lf 680011) (lf 891820486613844036) (lf 680011) (lf 680011))) (node (node (lf 900799099506311300) (lf 3473719) (lf 7674593222366639472676) (lf 900799099506311300)) (node (lf 26941055082509) (lf 7379409277394614468624) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943859833552900) (lf 9298122883533751631926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 7674593206973476683784) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898509) (lf 3228003) (lf 1153049059096592422) (lf 44531361898509)) (node (lf 3288719405) (lf 7895981169550786134046) (lf 3288719405) (lf 3288719405)) (node (lf 59928820162629) (lf 123159664394326) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 7231862344203410636812) (lf 7449960491) (lf 7449960491))) (node (node (lf 10256777031044682629126) (lf 1008895937332641822) (lf 1153051260267364422) (lf 10256777031044682629126)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 792718756635082774) (lf 7718232147) (lf 7718232147)) (node (lf 1135041812513849524) (lf 8707800029585975410702) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 1098975073886666784) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 963880277192015939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 864790089736650804) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1062977065811017832) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3195205) (lf 8560118002699601379364) (lf 42334217707533)) (node (lf 97318390243469) (lf 783705505234534416) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 1008911876090347584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 8560117987306438590472) (lf 1876069) (lf 1876069))) (node (node (lf 44533509529617) (lf 3309943) (lf 1153030368069730352) (lf 44533509529617)) (node (lf 105564995961004) (lf 9297969747952281223198) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960662733) (lf 882790748243132424) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 7674728317161321299980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551422750854) (lf 900814494413422636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 109962706092076) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308434414017740820) (lf 127553751547936) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913337) (lf 7231862348601457147924) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 1071964470836232224) (lf 1006706695)) (node (lf 2617548809) (lf 1135019269370642508) (lf 2617548809) (lf 2617548809)) (node (lf 11806208975238779568176) (lf 1008905279020580916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826911) (lf 639585916024897544) (lf 1826911) (lf 1826911))) (node (node (lf 918828891648401540) (lf 3490125) (lf 8707800041680603316260) (lf 918828891648401540)) (node (lf 26941189349415) (lf 7379562399781945344016) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 13422411848) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 936828446616682632) (lf 734173610343907344) (lf 9002902921859335503928) (lf 936828446616682632)) (node (lf 31339638579221) (lf 900806792127774750) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028197523471) (lf 828747552983023628) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648378493358686254) (lf 6051198666989325418510) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1279055281669701644) (lf 95668451000366) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 466997) (lf 9298122878036193493036) (lf 466997) (lf 466997)) (node (lf 65426780905495) (lf 1062939682415673380) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719085) (lf 8707908119275567382548) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 1062977062656868384) (lf 13355835527)) (node (lf 7046832137) (lf 14362632278) (lf 7046832137) (lf 7046832137)) (node (lf 1153027620231119024) (lf 9298023804341949300790) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600452128) (lf 1044909887320227848) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 96216999387275) (lf 3424599) (lf 9002803832771928522790) (lf 96216999387275)) (node (lf 105015240155279) (lf 954842291477528592) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490495625) (lf 123158993305676) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 8559955859918876213260) (lf 16040911015) (lf 16040911015))) (node (node (lf 3556941829) (lf 9663963152) (lf 9002947964452679057476) (lf 3556941829)) (node (lf 134702591025317) (lf 9298122870339612098590) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 936833944174329870) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679221) (lf 7305649321597894688782) (lf 7852679221) (lf 7852679221))) (node (node (lf 999903581552459918) (lf 13087703092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 14430150857) (lf 891809493645049904) (lf 14430150857) (lf 14430150857)) (node (lf 140753999085758) (lf 9076536757075279380502) (lf 140753999085758) (lf 140753999085758)))))))
set_option maxRecDepth 524288 in
private def p40412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf418185d5258a181430784c3095e01348ee8e2d1a8a360471a84d72401477638691dd195d4b166d38dbf04c236a24a8c5d1081e100c24582d100b2183c25745498a8e1fc42a485c88faf2c341018b808bab1bcc3884549881e10343ef880f0856112c24586d70ef61cb42e887a30f361ab42a4847705820cec1c4871100ae12bc0e78607038a0f142ea83d91942329464e8adb0cc208444a845d59c2a375413c8d3c8a9310ac1bf847505a10aee36b87df0e921d2c3fb87f9057636642ea82c5056e481c20887710f361e742e68375069a25cc35e87630de61bfc37e854910160cec30687d6a58315dc68647d78fae0f649608c0519be33b45798243042215dc81552c18e1a456c8b084cf22a51f5e6508c8119222b6c2b9870d042241d22eac6d70fbe1d2415d8d990e961f5c200840b051a0ae43b286ad0ba94afe304880ea56f10ec22f49518c9e4adc410c95110424aee487867ca5731c3465752b78c9e1f524a2c9550f8e208e41189448937120c24d52b192962322799cf33256240b412d901aa56309cc133900e9e67404481d8261204d366631586370a991f5e15d87f90dae1f7c3a587d70dae0b2c208877106f21e723ebc2d1085e10ac3d185498c16203a29bc7cf0fad0b3e096813b02723cca15dc7f70dae1f7c3a4874b01a20b1c06982cd0a6e032c2a482bb059e366431c92b10b8a1e6a6ccc7f90fe21fdc0ec92bb0d5a1ae435d802f0e22366403b8073257d366631a92b9010202142fd850b0eca092c6cc92b71c0637741388d44a5734b0495c92c500f64afa962c635081a0f2c2fd92c51b314ae603f831125724b1695b8e032587377412d8df2a583142c03f92bf86221d923eac7cf0fa94aee20685d58f361e742ea92bb07114af6379870e9b33075c6de8db51b7e366426d8ce916c6066c64052bb8c160fa440752b7a56e38041398ddaa57336f46d68da91ade04ac1708ac0a56f4adc6e982791a754ade09f870d15e54ad624186c309b6126a959c765051a10423b7c2b7082117263ef86d70a66150c3fb86390ede17243cd52b18ede18e2957d2af026e04747b652af9de604ac78852ad8f321faa955c50f0c7e14a2954c1af0ce6080206fc67508ae200a06dc0db002a037a8ebc44f23ad4a7694e867ca54f19c43dc8800a54b110c07981f4a4db10ec93652a38f2a1e3c35e52a1884a1cc43ed529f8cfe4a76231929b922a245c45b41fd83ae07f294cc44b0cda202c40086fb085a19543f6872125114a4e3369292a52f0a3419a8316a52b18f433c529390164a462258802a51f1794946c8ff10d94a2e32d87eca5131fac3f6876d250f1b5c35e44818442012c36f837f047911fe24083fd08fd4a1602b84aa902f004440b8814a503020c9405283866a482a940c48d0bf21c04265527f88aa201293ec6d3095149ee36a8712a4f3088c1d98256a4ef11443ff527584461be412a52738da21c42938c355082149be1a683c2a4db106c231526b89d64942934c48b0442016401745a38b4618e2933c53b0b2521464a68850925b252c4964d859b0a18e2932c6e100b212b2462c90b118921d64a68874a4c71db43dd526189da497e37b9250a4bb00bc058c1db0161496e17c82f30821496624684c4a4a3123426352498e0a0c4a438c48d24a120a6438867f10522462434d24910d1495e2b1882510dd495612c86ff24a71c0c40252518e0a131a927c70304ad49361118258a497198c32185630cfe238e471924992ba2432923c189031a00ba922c48d0995490e246870509954906460883b927620ea91fccff101632e291eccff100e340a91dc95d11c548e60c292379186214e4998852924f24ec49352359a4a1d1c5f052338ca6153244bc829112d48c64a688bea45f1c1412b522d924e24ec460522b921a23ee4ae88fa91cf217c4874825904a239a43fc95310fd48a68e9890ea44f23ec4ae894e9207245c48148ff904623fa912c903122e2282911c65b0aa548862159204a43f224c4a38860a43b075c0ed810ca4371e1c21087d8a433224c4a38954a42f14bc31c5215851a0c4a38cc6f50e1d1c5e38b86a10e31484e1ef822b202548464138958a41f02cc3969204a41b474c8fd520b885611da8fdc41f23f547261f491c8a4130f2c205831aa40f08941138410a40b0a3416b520395e60cbc5df520195e6337c0738b62a3ff10cc3a387eea3b31f3c8ec51fd84c2408a8fdc7cf0c9e1e1c3ec51f98872476a8fbd1df08c147d6459885f92a6217a8f9d1df08bd47c60b981fca3df22cc448c953112125ce24784910c7125c64b98971005d47b62ce85bca3d716742f251e981a608bc16c51e786e6478a8f2c34d23c70a342178410a3c3193c0f151dfa3a622ca8eecaf304122d8a5f3c43b08722f9a8edc34b0749476632787d8a3af075c0d681fca3ab1b4438741138dba12ba088c111003a044a48dc8b108bd22e641488b89027204c48d869e911324dc444488792ba221a0ffc1d703fd474e4a98950a3a301cc08651cf916247364ae8868a39702cc16b51c9885211da8e3c42f05a5219621d84190642118c05d88b703ca209e4138864a38b02ec0f291c38286212642f895310914706331867e88cf1acc35581d703fa06bc0d687ba88cb119c1f68464a37f190c20c821303c51a0e332843d03e51a0634186130d0146f6395840f0c71) (ReplayFast.packedGroup 6 0x5ac0cf808ea7431be49ae81d120323f0c090816b011e067c2ee85df21ca0ed49b05359a6b2025438b5359a1aa3a3c85e9359010209a484f539f8eca1acc3dd5359a17a09a484f8ff926ba121402e807d1f024064090808f106a22bc469933127324d64872539d8d9e4de29cdc3670b6e0612071c0e300214e66376855f25d5067e415894b10aa20d445788d3105a253440a8485097e067c25d869b01da00429cbc6b30ec94ce62ef839b26714e5636585b70939131e24686f709ea131a9c9c223245d4e4621582d08117437404593671d1d4e3e36885d4895f122c257538da5d64e2e07c932911994e2638893818d461d929b3c5090e2d4d869b087baa64311141e083ff08ed4c260e48ff8a60f1be4468c501264112f64a588548117437404584bc8a8b122c02985448eaf0bd4208408b81164e021d8c71b0e69022e9c2808a83470eb41d882b481171d5c84f8269217a022c08b901902423e0498490d521ca4d9c378848504360e7c2ef933111a2233c485893310f2216412481a305ba07a498353878eea1042984c6f504ca42b413490bd1bb64e1c9c4846f08ea11a4984830305ea4e2a9c4c265215a09a485e8ddb07d60d1417f9389068d4e2e20887750d7e1eea9c4c6f523c61c5c3ba86070f754e1e0548ddb075a0ec415a834708de104417a810ea70b13c438b53819e4604b480c52bf85f649d2873c6af0d6200ba3abc75724ea0bec7c08547824240622a2c547095914d62a285350c71437e2db90e28eaf42b409c90188d7f19c440144bda1ba12f43ab909f21be4e0c3568265215a09a485e90df0e2e1afc27e90cd0d96438c95f90e6856f0bd415b80ad052d4afe23a92bea1bf437c363937b21991d5e35f9364877b0ee41de8410897b437425e86cf0eae247637b87108eaf12f49c090d527061be4379909f04d242f48728757073e4d9a3d3c94d123a1a7a3abd35d0436438487286ef00ca1e9c0478835106622bc48588d310f24bbc3ab8248a57f1f7c95f879aa7071b3c38853818d9e4dfe37a8710a6fb088c12b48438dee139c9904769a5b2023a25ed36b21aa437c25e90bd1086427c3b486f30dea438438d87a6a6f713f438b47a7a1ca1bc410d8065090a4d74047882d106a2534457891d11a61e9a3b4c76921bd1e9e34f87a7097d1da69ae8843213e1bc40328485011e20b441a883310562534457890b1296247440a88d310f2215497784bf0bba1da49b087bb21ca4cc49b3c1cb1ff14d8635287108ed3086c1ca824905ba4d847fc83b721ca1c4435186d10eca438c87087690e361a7a9b0d36102d64d5e0e88fc29087019424282230df249e412b8ff9076a439499888c9129620ac032935d011d12f686a8065090a09a413d909f215a088c37c825526ae4d9c17d82dd21c23e0437684bd119223344a5893b1056210c07c8003011d4de6390874ca6ef11542085375876a095a9b9c483007212729b8c7210ec94d6e245935aa6874d0c3a4536f90be21aa9b6c29508214b6696c88be8baf175c3f0879aa6d71bdc9b4c48d09e2131a9b3d35705f643842af8f80a6b7015c9ad53658df21c429b1c6f924f14d860ce801103d2028407681151f014d760188039006a4d729afc4570cea20029aecfc3219a174c24586d326b713f42575359a1c21fc4873535785fa49d29aac11126a7115c9a8c67503f94d3e00980230dba1744257534ba6963a3c80c81211f0201f4136909e856b0b0c15a8410a69b48c4465534b80ee427c13581d321794d263dd86fb25254d1e317854aa68b1d2c9a1c6b30f354d063f28410a58b123427492c4a67f0214438533d8eda1b7435e533b890601bc26885df26734cc4999d33303414cde36e85d1258d044e2458112a66b121425f819f26674c9c46753318dde177c25f43c98e0201e426443c7878e10141e4532f80ce07ac0cf532d8f360d443a9532b88964722994c93b1085130e24684c2a64f24cc42c439380fe131a1c7c39307fe0e3a917c085245d4c962f884c2a64713e4990c6d30e1d4c7e2288800a63b4c7498f901b04ea412a98fc2790502404a98ece7f1cee09dc73847a38442014411b479f887a199494e47538f461a943cf474f8ea61a8c3a7531b8a0a1a4a98cc957110724dc44153178f0e1e2c66542f1850e0bc298ac6e1047d4c4e05480d4a6231db43ce530f87620eb42084259889e114c12c530d889a0f02985c6bb005d4c26054810ea60f02a40855305a40e10443ba8358a6071db43d051f183ae47c431c5297888e4a5a980c10f051e02a416c52ff8856112c23e48ad87f622ec456489d928e227297ec0a901ad4bee0ed80d6a5f316943bc52f78152043297ac225051e00ba71dc7bd1c754bce2238476a5e3008435e52ef8de24baa976c6ff0ec94bae24284bca5d3121403884bea5cf0d3420852e5825239822f7c2230dfe1af20b9c1730bde16ba971c5010e1d4b8637f807704a94b7e1708abea5bb4b74568878515954b763c3878b16114b6e2e192c6a5b3253441652d78b8618e296ac7f70c714b4e95888eaa5a32324967c94b10554b361468310a59716e4964c95511ef251c47b52c7891613fc962c04d095d47765748951840a2aa22e4c6bd0ee618e22a4c677101d0aee36b87df0e920aec2a3874b0a92202c2e485d10f361ab44a882c123ba1d92900c4fd0e1d47760eb848b066e)) (q (ReplayFast.packedGroup 6 0x245246fc91711d122be48b88de903f22bc40f488d915e2232423c8af108d20d64578834903b242c40e485b9216216a41ec90b1079237649b88dc91ab24dc46a487b926e21ea425c9371095224e4a388929153254c454481b92a6206a46cc95311b11dae4ae876a91572574455489992ba2262483c933127923be49d88ee9073253441c4811929620423b5c9390ed51a7e490869e920b247c34f46239212188a455c9050c4522a6483862287f722a41fd48a791560fea40dc8a707f5004640d80109033206400848119022004240ec81d0021207e40f8010a50b1f7c36b934480e31bc4038855b25d54a0e37e84c2a4fb01ac9cc4393891a0e4a93dc221262905ce2488172a4f301c4977526583ae4aa2927c66b254948be2459284a3ff111c94151e5891649f28ecc08124f1439637c927a82ef07640bb4297844a0a5a12ac22304a9094e11182528a33123c28c4683841a1a0a11fc221047d08f6110823c8473088411c423b844208ea128c22304a112ae24584aa8963122c25844c9891a13221acc22706b116be24885ae846f088411b41fb83ae07ea100c1d7040107e60eb81f8a1c7109c8ec44ad891612b2254c48b09510efe04083be8bf31c042fc50e181024d8a15bc225056d435603e92bea19b114495350bd8916499284fc65b23fd298e03580711eed131629e84ac8737102c20383c281c700bc357825480db131486a839b00e2427c03680e3038e298c85e50ad834a00ba7fcc14f013d1316071806d00ea123427985f309891d7634b875c85b701dc11182fb04a90b5616a840105b501b685680e300da01dc7fc806f10b24352856c0e300da01dc1cd88598e0a13cc928408b89d24942036c8591ff2427c85e808b00da0e6c07183c9259d406603c8fc38dfa49427c0c4f300f221c21e4c4f3091a17c41e44a6394c6022a747d34d25d5151636c8544861b11348f2425780ee088c97086ff060e0c3412b439b8736073c0714a638f82439438185f521c5095e12b88c98756104242cc1d301c520c60a7810c8737038c0e990bd01164354071839b09a2433499b93a88737038c1cd93088a8f005408743bf84460efc927439ba17a3f0c86a80e302d620c48728859213e01dc2a3839a90b309ac0454547a1aa1c0c2a390189063121499c45478446095c12a839505f64eac7c088cf03d624cc42c819c873742f4045827d21590966111825903f1070e1cd933a81c7022c7478281217a038c03293a521a9038e0458e8f050242f40e8808b1d1e09b484f80e3010a1c147e193851d1e022c14090bd04da427c07193a11ff24e548568223010a1c1412a82fb1f0248bc1ca901902d600d40f58121033a20c404740e381c63f0c0458e8f05024e9a071ce8f006a022c136909f04460a0485e9395215a070c7fc83b30102094417d8f8121aa022c37584851d1e136407185dd0a8e12fa0e1ce8f006a022c86a86eb090a136407185dd097e23244a5882b02d6023c9a5808b21aa1bac2428e8f09b2038c2ee84bf119e24cc42c81a1072a09b484f8223272a42b412882fb1f024cbc80c40e381163a3c86a84d904da427c1118281217a4e5485680e3076602040e182511f860bec9d580350a8e3e0240ac223076a1c0c12940e381c63fe20cfc22304ae09541d5925a81c73a3c0458281217a4d5c0458e8f21aa09b484f803501c601f47c0819f102a43920cfc08b1d1e09b484f807d1f0213642ef934b033d20560458e8f09b209b484f8223050242f49ca90ad076a1c0c12993ab0a8f23244a5882b0a8d038e747816b006a022c86a84d90dd61214136909f04460a0485e9395215a4dd487293310bbe232c46488cf266a25344a58933102a20ac42c808f03420e5412b82510dfe0bec8708f810abe298c071537584464dd2992c701264923d64a988f4a75f47d422e47258b6e1276241849c856f1c9415b53ad88621042871c3bf21c54eae17d82fd1f024e64870534ba696022a871c08b0f861eec3b690e2a743088c9d053a98f86438a9d2c063274a088c84f53a783a242f29d2c06300c2427c7fc93a1876648ba9bac70326e94e56747827f01154b3e3e090e48997123438285f3099520fe967883ea70b133492845c78b8e18e22fcc48d010617e426453618e361d72492c94d12494d764a5883e926324ec498535b85461b1c29283b0a1bf1b4c86f5359899a1c3a86ec66d0d25002e005819c811743740459333899a1c5a86fc5d326b53c8e37c870e914b257445283fa9063216449988309bb71b4c900408ba1ba4e1486e93670115092617b841081174374124808a99c71aac38848bf856a057a43cc42f0721151e2a3808e84934d640e590d52742427c747935900ba0924043483388ea0d12124cff9090a4d740e890191f8605ac124808f04ca04b48568f23106643942ef9331073e4cca419c11703a23f0c0b590190de21bd441988550bba18043028607266a1c5410590df19c5215637a93609067376c1f381a3068d09260e88fc320324d747fc86f1090a20b441a883310562534457890b129622fc469887910aa4cc425f90e50bba1bd4124839524c61eec87186a50e2a13f49ca90cc849305ac378821b0492067416e826503d242b4088814b03ba3c8a86fc6d30da2437c86653a1a6b20174040807d27414e8e2af938b27314e867c08ff91d1e4e8486a419f806a) (q (ReplayFast.packedGroup 6 0x96427981d321ae09ac85d509da56a41b69988580a04313cc84e4fff88a210427fec475068d3fce0f58a3c9fe31bf49224fe584d6404a7e0c197102d3efe3f88f8a9f5b146c06c4f8788ae3de633a81fe9e3f194c2a54f1d89e60962747d2d30b01317e85f8f1d1d1e42e2577c03f254d28e6365849c946f09ac7bd493ba76603e22c1c58301f123c602686d30959214631786928b07160c42388f084b328dc0e9825910a2055451c8f7b04fa3de2428c259146e011c7908f7703a63dec1358a3884b34e644288a3703921c5c0e9804700da09642ad8aef00ee3c840aa8c5f1dea24ec98a8b5e92773bd45af933503d624ea77ac1f9089e114c1284aef80da074c12c8aef02aa2572577c06d0ab62bbc0949013203609ac80742599fee435c80b90bb025207ac135909d00ee09640aa9254953f11240fc4259953e096437f906c98bf3fcc7fd8acd84fa3fc249dc27d2021215e98a933504d63fba428ca37039201b449d81cf03a64e6495292cf276a019c77a81eb1f5a2b3403b86f91e3e4df48ea8395071e317c2ad90cb1f82436c0b5804306ce16dc0ce818510a2215a62fc3df16712b360e981cf27323eb49da92cf1dea07ac9528047159a02440aa8c5f1f0e156c9704f87871e3eb49da92cf1dea07ac9528f870dea1c5435287bb08a24c840fc8b5307b62ce27c3cfad276a4b3c77a81eb078e3e1c0fd93a70c5a18942ed861098bf475435786b10de61bd486c83c71f0e07ec9d3862d18bd3eb685d84cf2171317e7c381f9080a0ff42248177071200bc0648fad0af2317c1e88c8e9f5b0f846594f8787b22d12566d3b5259e3bd40f58129254a074c0e78f87071e28f42b9855b21963f0485d90db06ce16dc565860b159928f655181f9274e112451e8b009f0f1b447c392bd21b13e1e9d58aa29deb40542679016927707240368ef51ec224ec9558f7f039e074c99b93071ebe3dec7c3838f1eee0d9c1cc8fb31f0a3eb27d9c6d3257924ee03c893b27093c8603b809e9deb073c77a4f1f80ee1be412c4ef5a73228dc02381c900da074c99b838f1dea1b4c25792db0c164c1c78f8f21202e3ecc809900f2042156c1cc83671f5b30c41e386f511a13c863698f1f008e12b424581eb1e4202440aa80c90e2a1ac4379802f21b205dc1ff840508ee07e45a9821316e13c860f5812927564d5a78fcff31ffa1efc38a86f51ffd3bd699b81c900da4e640e9838f257e4cf494c81eb27563bd2564cac907ba2b8a77ad36309aa4cba626c35302ed28f61098ae292bb257485f909b04ce42a251bc1cf146e3eb477a4a398e2e3e0a51bc1c9189a073c03691f9276e4e647f28a371e423c142ad81eb14722bbc51e8b5f012e024492e4a3780da072462681cf276e47e49cc8f1f1fca028c01f8521146e156c9d24a378906019c66e8a3714722bbc51e8097012249745af81eb032e405c408881f117a234c9774f1fa3f23f940338f1f1f7e405486580a302d600ec0f584850ab603dc4208a37102d1a5634a849aa76f4e649d284cf1e3e3efc0ee9014a76b3fdc2678ff4a7674ca440c53b18c6615329d5c67503f53a3e01f92a70dd63a3a9d4c07712a53c067808ffb1fee3fd4375855b00d600fc74792a6a66323bc46051c58f823ffa626cc4d1dea073c7d6cf5f03ba3d8a626d331009a122c0e4806d2732073c0e9933723f20e3c9d2855b15de28e462680911f5a49745af931503d6471292ec1fb0c5a49727d6cfad1fe60d9c7fe51c59f660d9c8104fe59e0247147f253a78cde07ea9d2cf21202e07747e051c583ba3eb286cc55d0ab64362836caef0aba156c8e2906c8bb31764089539980f249629cac079127549760fc81fb080a101c317817724b94d5e5518573154d4cc638b81c900da4d5c03c807725564cc494c5357809a027c0b19357270b3e0c0e993371ef61f0c7c35357839201b492c9299039e074c99b92bf071e4cc44a9933d03d64d5c9b184d51f82436c86c83670aba2ce29b1d0d721da3f142ad836716714d5e0fc82f9089e09429a5c51501614d166ec8638a67b3fec26a8ff6a663074c95f81cf2662121426a806b1ff63c948508fc5073205ac0f580a30076086c0ce9327002148262269208a6730f641ef8b32a66b3fec0f5901aa663435c95f9337265f1f0c86d4fef9fde07ac80753159fe607ac80953098a42126a977c49b0d2a4baa970d09d2176098c85552cf9efe133c7be5255a4aa42ea8fcd1f91ec6047c78252a5a54a435c26d90caa57f42fc26a90baa5573e0c26a8f7ea5531b3c38752a78a424ad2952c4d5099e433a950c6d909594a6680d84d5202d4956855827d21ad486e33781fea38b3e148e251f9825204d477a4f858ab615647c251c59efe4364094855d15dd3fe6329869292bb2574857826321412576135827d2131254e17e894d8dfe09524a5c8530021251e38284c8927b04a409f8f7892771bdc26449398c8619f23cfc20d0f3d24de21191c484b3075c12c42bb8e420aea499c22324a921961078864898b122c262492180fa3fe248fc48b2679245e2429330922b1f3c950490ba5324a4a3eec56f255508b63e787dc8433086411644978906125a24cc4830931127e241849e92130f3c8fc44bf890a12fa45dc7cf24351f663e787d88977121425d47db8f9e1f6a451c8bb1145219e45d8866909b22ec42648e9922e) (ReplayFast.packedGroup 6 0x42ae03f819d1dde09b413f912122920bec845c70504a90bfe0ce8eef1c963d7c8d48ff51f4e0bfc8d8826d050209fc13c912122d64524879807d05f6094412a83ab075e1a8480fc23d04760dec234c2b308210bfe0ce8eef1c9640348a4815321aa448412f826921e645ac36a823d04760af4159837308220bfc2348344a01b06747778e4b04ca09c489090f300fa3bd27fac033023228da7afc6ed00ca00cc2ac8131202e4baa41fd1b7033a3bbc72590ab21e609e412f827104ea00dc8d89121229245ac86a86f91f4e20fc161819f010a46747af8a370242422a7afc19d1dde133426b84d31ebd28de02f901e907f067477790ab21e6097c8908271229209e48d890d51f4e017c13a916b21c2403401b91b71fea1b4c8c4908b024207ac85d82dd05f207e486381592352157426e8a37107e023a863c19d1dde09d48b5827122922a541158a9921870fa41a34ff5833a3bbc86a8fa700be438480686f9236e422c09081eb21760b747fa937d072a002c4159359011d42ee0ce8eef21aa3e9c09086f924ea094c042919d1f4e0674777805f217605648d484d7203d42ee1f3833c9feb46dc86a8fa7010a46742af819d1dde438480686f905ba42e48d4812509ae49f446693291fe942e62818712a157067477790bb22d642ac890826d04ca42e285dc19d1dde09ec14090b9a29246c415f8f62a15706747778e4b2156452413f91b1216b1b549b250ab85920afc11d87a30d421a8c1b9819f24b600741298297075e104280fd27d202f4b4404742c986f60b222e7c837018906760ce85ce9ff7012c04f419da6ce46c40ce827d22913fd651b908a9fe71a442cb4fc58dbe08f27dfc6a104753eb621792049f13034412c4f81835205da7bec04b00ee3bd27b1c6d50475002e033935d097a002c07a4f61a4c246a2164c2c9046d3d7e8d491890da61312794c52115f53bd637c86d5127b4df412a823d061a08ea43bc6e1047906760ce84cd127a448403b887702b6027c0238f59039e3f8c0ee908a90ef0674266893d224201dc43b8fa723523ca404f804d008e07248c482591eb2422c8068ef50a42047c0f58aa09e53073c7f18155211607747ac4f1d809a13ec04f4a3d8dc208ea0ceca3d033a0724806419d90ee3e9c49e9121275246dc78e919d24fa233c99381cf1fc605ac0ce4a3d83a60f648b5419d80d628f40ce4f1d927a3e048904b01857e08ea51ec1eb211524f649e85092362074c135916a927b24f42e7494d809608da49ec71704d646c243bc5cf029e01cc725893d21e6012c43b91b104d6448416d82fb0d42094411d823d069a0af41598411089e044243bc50910ed24f613b825d23624354890487780e6053c04f804b21e621dc8d890d5224209742e7487784ee173e0e9916a8b8f214c43b455591360e922a7c80f08d6201212cc54f0c5215520e1c30f0dfe4932038c30f129901be2e785c6800701c403b800300de490c7bf406f947a000c038825900da01dc266850909fe074c0e481cf1f063df47b18f7b1ec23d7c375893d00de05ac4a981c31f0a3e249758703119e4df499383950406067251ec259013a000c78e8f7f1ec6072428481d30c1e3e0c7bd8fbf00da3e14580820714793c061f3847698bf146c3a44845807e14844224acd9106229a498c67d1152243a422c58111da23ac91892b125dd1d7e035927d05ca4e2a377c34d07110aee3818254856b0a5435e400383a6000a07dc1eb0bbe2dba001cff300d601b42ad807104b2000c284901300ee133480d86eb0f824bac8119025119a1c0c3f88931203e1d7c16e825480070964284800281431b449b2400380da04a47f9806b0ab601c403b8003014242fc85782b521de1c0c1df825526fa3fec99a82dd072a03ec4229327033a05ac0e78fc4856b096427f90cf00da04a47f9806b0ab6133437787bf25d643b487888cd11de0ad415d90e90a3e160215ac06d1fe6156c0358259099a1bbc97588cd12620ad487540a18006096403880771fe613fc036812900d6156c26686eb25d623344778acd014209f42c090c72172432428f87bd2182431415d8c5e959b156c03586eb25d6233499481290e060efc12a82dd01f628dc566931498bf156c03586eb25d6233449880a104fa430c15ac2e50ebd028685487c12169000e12c80711fe613fc03681290ab61334001809d03924cd451e4003825201ac2ad84b300ee1bac97588cb119a48c49948c5f0e060efc12a937d05ba11341dc80f901f628dc05080031fea3c046cd92b5008e055415a8fac98bf04a4035855b18be05540e48a3d03d6471498a4c5f8dd64bac465923118be1f048698aef1e5140569a6927c9fef1aac3a44ff384b23fcc7fb8f1d03a61c2418e9254946f019c51b4ff384b201b47f9812909e6405a7fbc4f30a12435a7f9c25900e201dc036809d1e3a42ac80b8953039243647f98ff69feb40540f58ff4a0431bcc9b84fefa6622bba7f2c6c7014600fc15180c52482126a7bbc6cf0ba928de0f580fa80e301c47bb82590a1228dc7c14fbf8f823efa51bc1d3146d3efe7df8f8880e30964284825900da0724038902090af147c95a40718ab60274038900f1fde04a451e4071813a01ac2ad84cd00e2233c99381cf03a6215c7fd93351f8a42fc0b583990339215e42b81291fc9215e1358857147a404a810c2592042)))) (q (q (ReplayFast.packedGroup 6 0x201c3f553d388424f4a9f8c4410cd2066c3d681f7074a4fbe44e886ca7db1bfc1294fb18336060c7d853eb80fa0c5a9e3d3c727d3081465753e78df64a222d3c5a702ed4f9612f90fca7c7092c0818310a7c323e444b8370a7bf219c47c53dd917225229e3c42b278e0cec9c293db840e33b29ecc3a103d60bb29ebc2d127ab1b6c11e53d18c0a4a4c225866d10021bec93153c7a7a210ac9c28203278d4f4e1b7889312aa1f629e8cced04162bca9e7c4270c9e1cb43ed533588560cd499a53cd8f161f1a9e5c77b07194f2612183a2a78f0cec57953c58a1e159a9e1c18f07194f0603e802ea5c31a949704c4f8f0a1e1c62753bf88564e1244fc889113d4ef64ac93bb91d219e29dcc0d105ad4ede32388baa76b19bc8eb53b38696090c453888905dd4e96216933ca5df114c97753978e02130a0a6c14d272b10ac19d9384a717474c45d53858896202c23e414d901605329b1c6470f0a1f629abc78521c54d369a486fb272d05360a6842907d2242e225847a829b162c0a68655101a10b43f587ed0dae1d3435a86b712154cf619c9335888e11f2999c447062d4cc62e286389f2312d42f44f8386962292732c9570f0e08b20a6cf910b1639940a68c9119e231849998d12915f107432280c3112b060c0f3414d88963e44732858b029a322462b8d030696108c32783d30f9e1e1c45788951126209c4aa822d1f06079c14e83fb088210fc5b58c1125df041490d4f8383063c963058cf6915f108c998414d9f2239942b5850f1e4a10740a68ca50c961cc43c380c30a5622bc1164f258a1e31c432692ee829b3e4499980c30b1a33bc225866d101620047c88e650e2e08ac386814d1e4a08e43528605269105360ab814d02b21e8c748921b1f0642bc1328b8521420efc99a53338e62192c20e834b07a61e1c116895511264cc6115836c9f23163438b8f90a647041418b4f918b1a39942258f9110164c8a997c82312a94c8e5cd8be30f0e2f445df89d1252619b440086fb0c0a4c945ee9263096a465a990c70d16c522be4578958a62b1b7c11c530992aa208c3e653078a3218e2977c731122a030c4ab88dd0a554b863598748a5b70f7c6284e659cca4b3e40583e708fd4afe02a8236a56b030c5904e65888a162c2c681530676056490d8e6516c61c5c5908b6b01864ad43868b6b16424a9c216874f257e2e1295acb6b164220343a78b850e1a4afa732c80b1cc93e463868bbe9ccb056419c833b02b6054c2c5858d25b6399495a92ce9ccb3e94732828107ce3e4296dc58d0e2d4b4e0798bd0a5a31b5411c52cfa54e10b43a792d101e630445c792cf18514b463a78bd119e2344c967c0c3257f1cc47aa52b5a56a03cc3868cdea56b1c3460252ab81064962953c44507ce11ea952c6d52533012c11d524d89ea4e520e1c07d038548063368800a36301fc7e151498c0e4912890c6d5240128e62db8a3880e301f403850f38d5a4e5a161c05104750676161819d236143ae37090ea9ddf48942f2419d9f8244840ce826d1ddd0b0e7e09121033a3bbc161825f21e50b0e93082c2a19701548654fc1a49a46c40ce8eef1f824524161926104e243ca930c6d50ba949563b88358a49b06747778fc104fe4522005c1eb0015490637080591279471612a830d26f946ee02a86df070e08f28dbd2450c0e49428d4c8fd0bc1467602984aa89631b8402c84b0a31311148e4516b8566407e39482969f830b0c17e86ff27020b0c17e86ff04aa004c129819d1dde392c7e091b1050209e48b590f3075e0eac80f4fc18baa0b0a25dd2eb097603dc34d8fc0a1df1acc35187a08b8f0bec2e350ed86fe08f2875c059095d436e27290bca1b3174c91745d980ae1762262c0530989188e46e8622a1af06842ee9244a1971b54855c37d04794036366849a89db1bdc2764ff58d9a4c227f1c6d50e213e9e27c87129eb3144c3954725869a0f122e3c1530681139e2e3818485ff1bdc27391d4858746dc0ce8eef1c960bfc00980310e4a46c49998ff51eb2014c028804f231243cc7f1825f04e209d43669121229245ac37c90d5033e3e9c23782c300be40348d48125011e28dc416919d246212742db91bb09e24752806c159068d3fd639291b100260674777936b233a20fc7af91a8907f140c38b44ed89da0e4a392c031002600540ce8eef04da09fc13c9121229243cc02c805500a246247f18f5909be1c948ce819d1dde3d7c7fa91a91f4e0bec0a9810e8e4b1b0c0ce8eef09be09e4879827f22920a048b5826d2242392c85587051f4e067c02f8119057a0dec0478239105a1b7c918872523750bfe8db819d1dde392c41f8f5905fe40348799333236209b4140827f09b244848b5914921964672869c6f70e2540360ce8eef099a09e412f91b122421be4806919d010a497a806c19d1dde135c26991a9264646227b0d0c7033e1a8411e823b06e60acc92d8411075e094217fc19d1dde00cc72582ff233a40347d3805f0232023c416882b10724d747b091b104da0a0413f8279224245ac8a490f321970214382819f218f0af41bd82369ec3067477781190146017c86390f304be4484042927505ba03e42ae8f60a18f1bdc0ce8eef00661b5411d8299018a146c86391890a4246a42768712a18f139c256500d833a3bbc85591b1201a452486a912104be43cc85dc6d51239) (q (ReplayFast.packedGroup 6 0x18dc31581db03ae154c69f86c726b61494494892b163220f4462888d093e0434052c64901c20b7408b80c506662f04052843d0832081433581f510d6217c45485b303c53e9e201840f05ae038c20489ad062e18dc315804d0096154ca468fa702a2524c5e44fa783b6075c2078409135a043418b4d978b6e0da45cb4b899ad6352402492531b2d27264e48059009a34da4e4cd3f0096375a4d6c9ad13922e247d354a38cca0fbaa4dcdd709a637627d3cd37291e09fc12a86f91bb92e264e489ad291e09c413982550df235124e4c9ad1392355c139825b1ace49d46ac49c98c5618dc071804d0aa6100c20782d7135a3e9ca46804d2936375c2928b8905c627246e7549b809a09cc12d949b0a4a388c93a8deca9372e24193809715653e9e6f0827304b63e9aa4bc1151b09494e0ee8dc29f4f37dc93a8e40935b18ac31b81db03b249a42a980e30096100c20782d7135a34b41328d5904aa1be413f8d66935b076c0eb82a3135a14945c489c9022a52824e4c6310812494c12a49ad9a7e09946f682550df209fc71147138be20f12071c403081e0b5ca4c87130806103c16b81d90812076c7d3949b291a038c1898223292d038ea4681d903b626b44e48e4705c637d411180e2939326b40ed81d7022a07640ed94a1044600bc24589c8a91b528ca468d68a9373e9c3898403081e0b5c31b81d9081218ac0ed8553091600bc1118313293a52844d694a3293635a2a51c29f0546377aa50d4a105ca0b846fb54a18c6e18c431586351aea0b8c6c2549d83b6075c08a4fa78e26100c20782d70c6e0764204862b03b6075c7028d5b1c0e374ca5082a50aa6122c0178223062637a44d682eb022a35da389c403081e0b5c31b81d90c56076c3898e051ab652746e994a10aa2154c245802f044637a435886a904c23e9c70154a19ba60a940ec81db1386148c2928e011bfa122c01782230d5237a425684fb293f097c69d549d8806103c16b9498a93735646a88d5705c20a844d6549983b2076ca4d47138e26100c20782d703b2076ca4c82a10546355ca4dc23b04421a9c01754998806103c16b81d903b62734a4bc9d1005d525621e8460938707640ed89c3138a00baa49d4930a46147c6b054939aca149471049c983ae27244e2898901e635ec2928d50a9234b0c280948fa91e096c1388d38a91f373c1328d36a5874b0c13982671b9d1c4e0ec81db1ad21c4c01782211bbe0a7c201840f05ae2732389c403081e0b5c3898df5291e096c6ef548f8d4e08ea389c63703b218ac0ed8223005e122c3538553291e35a4389823b1bbd1c4e2458e250d4e1bfc14f89c50a4238dc1398e3f04e21c4c2838d46a91f523c15089d0a91f1a9ca4782a313a1523e11d8d56935b07640ed89ad135600baa46c2a11aad4ab632c84312559490638280852481522e1bf8238a913030c0f243878e4e18e218cc3870631521e245848f0a9552163c887970d79520e2278673037a07f2a40c6ad0d421e82a3fc643042251aaa3ec44f035a07e2a3dc56328f3209448054778ce606bc0fe54758c860844a35947391ce19f2a38c5770cc651be321821128d6239c33f546d8416039c2bb81f510d21a02426c84d12310fbe0fa82b190d219f2155c2b107de0aaaa35c42301760792a34c21128cf081c54e5465842225b2a31c59704b151868bd8edf09a646329f4d32d07114ef674990e904da428a18cc6df047d0c5618c84070629245631f93bd12293ec67d893e916c5517e18f8287055951762ce88aaa8871ee4a214c2d87ba0f5c61651578a4a455a9e6c3dd27994f6e22887baa78f115440152dba3a64d5a862c6550cda201c3494fb196c64f1c7d892da9f9f1e1c3c58ce69f6310a421693db177e314467783df04561e1c7d8860b19ca1d4c0c190c5257e3f3a7d8c42918a210b41f38c810c1618140e881cb19ca1d4c7d88ce8a5b72d8c9ed92db28ab112c405944ea5b74f1c5b192db28a94fc61a593f0a5b74f6c5df92db18a2108c115880b254e4cf46408c050c161814220824306963394674818303360dac1d08899111d5156a2a8b62a8631954a18545b8e06094aa2cc6411175515e216844b101211f2a2ac20315e54f46405842d0caa1fac9e89453885a20349535451885a1fb2a27c42907d211eaa26c07d04a1512e06182aca89317e44a383c2a88f402c0f58fa2a88b1e142ce9415a82a2552a21c1b507895106449836ca87f112ca1ec80908f550ee40487eaa87319c49485437883a08ac1ef8370a86b111c19c8476a8671b6c11d53cb82f24f2aa0ec4472839506e21188af0f1a219c4ad941aa86320343f647738ee616baa17c94521c550b60a690dd90164372a15c0f327e14f660408250913b1b6c11c488988820fec453889d11124f62a14c36103cd486690c836ca84f0fe41b6542586960f4c1b65423910a508641381e6a83f08e436f86db0fdd507619c91c8a8371cc4325822ca833192c48a54178a1e14aaa0ac8f70b79504e125930c903b207434f5411812e059a780c4451e01503e2c59306a81b256c9ab53c7a78e2d8aa05c44b08ed4f9e32a84330cda201c22887ed1002200c39e93e6a8130334063802ea80f18bc2a854058a9a500e36c84aea80322643d68908a7ff47cc3ec53fd912e23e29e9c78d27a54fee416808ea7f3117c9fbd1df0fb54fd62878526a7e7) (ReplayFast.packedGroup 6 0x157c3af46e9a4d613e407186310c6a1c84139826704fa34dc69c8d3d04421b6c37f937d00e24dd48ec83951a5e353469986e900ce3ca45c48d410bf6177c48b88cf120e1ebc3b38a830d793ca66968d2f023a34fc31b862b1a8615340b08f28a61701ac9c6526b89f207640ed92691c1b09cc69b4e0b8a764de2438c065097d161639085ee89f313e47018d5b0b0a21c46ff8e0b1a76012c6e982771c19382e018828109b209b40328dfb1bd24dd470581cb1b5a367c0968dfda02e245a438c585006213e47018d5b10e237f469d48718b0a13e4701804b09e6374c13088711bd137f60ec81db04f20a041368dd31bf637a493489ad0e0a37f426f926b1c022bbc09887689e471aac3a64e0d83a637ea704c22f05a126b6032806300c237fc6f493a11b3d16160ec81db295200bc35381db03b252a4017848d1bfe161427c8e0301c652b46fe84d11e4634ec3158635135a0a0413c8e091bf6374c87685da9c130a0413c8dfb2156374a4d6c58509f2380c07194ad1bfa076c0ec94a9005e12346ff84d11e4634ec9858e0d1c120a041368dfb1bd24dd44d654a989f252a47014f2383ae14147914e0d8f361f7c706530b83b2076c35c930aa95b1b6427b94ab8a7612b22c2c4f91c0607640ed8585005e52a61108223294f374c1308de8935b1ef470545859c0213e47018d5b0c6e18ac0eb848b1bfa1534290899315de2304477852109b636b409a82070b0913e66ad863703b218ac0ed84f9135a00bc245848d1bfa37fca538e010a9a14842678a350a1234ec098816712ed529e27c8aed294b42e407149ad89f22bb407190b90806103c11082d10d6e038c3678d5b0c6e18ac4d694938a9a1d324d6d0df1359439e4cf820514492bb60ec81db21cd1c561758de889f313e46fe8d5b01c6103c204883f1c023664290871509e237fc9c186f30df24abc7038de9062635dc2ac82eb18111c569b38d3b09f237f4071883f1c0213746ad8521026236643678aed02c21c54957c40f0812076c0eb86f30df20c4c08a50b98d9e42e2930c5090e1d13e607186cf00b201346e984f91a753c8e7d88dac89f3097c7918de881c7038c05284f91bfa01640268dd31a7609e412f8e031bd246f63698f2389fa3c8a27cc0a51ab6381407184f9054a374c02a89ac89f318ac31b84930aa602946ad8e050a4a1b1c07180310806103c16b91bd0096015469d84f924c237ec14082691c0637a437c92af1776126c463883509e2140c6ff8e0100ca04c404752af899a4752930c4f924a71b7ca4544f99b12124c31586351c12176c27c51bd892602946ad80e3237a016c0e88d3b1ba609d46fd51bd809226b66c481dd1b59029607180a51ad226b47f2cd971a8d2ace09b85211565365e0248d8d9b2a07746e04d6d83ae354e7d88dc0935b02944d68d2784fe38fa4d6c2711bbe1b5413293651be922361388d468667028c08e80c4814b100c20782d701c602941998d27054618dc31589ad1aa615446a18523026e22326a9c3330806103c16b80e3014a26b469382a30c6e18ac6a984930a4a154c0eb8b190806102469a8207040a2f1c5d7869108f9354e201840f05ae038c0528333135a349c69f80571a62077469a49ad9a4e013402489ad1b1a07746da49ad8c5618dc0268553054626b2694cdb909a236fa5e1c1dd00962f0c04c850915664b0c08e813700e235fa5e1cbc300964b0c0388097255e2aca5e1c04d009601245e186f323a92f0e201862b081a18d41c885db172a060c5e14d279a5a01340258049291a355c1398d670de6349c28491d49a4f354c6ab8d61080618ac20686351ada0e442ed8d9686670ccc052827f1ace1bcc6b382711fc6355a495d49d061e09946ac4333814a038c199892b1a4e34a413f8d81293a0c3c7d3c2651be534a613f8d291c4601647afc2711bb934a609784d309d9349e5c4827f1c592e2637e926a935b14945e4492b866624ac291827f1c6924ae31b862b0aa204bc15180890806103c16b888d82ce2aca199c27106660224a479261014913e62db8bc286670294379812f05463f8c19944ed8a4a3f92199c071011220fc201840f05ae18dc315855102c201b42918ab285ff103431a93751711029607180190036100c20782d70c6e18c4204862b081a18d48de89ad06260ccc138827f04f613b40528de11c820bfc70c44ed881a18d46ab8d671abe0bfe36a86f926ea349a052c62b0c6e038c3188635237a103c20489ad06260ccc138827f04f60bfc2a983170062006400d840305ae04bc27c8f5f014a1494a4984ed1c39029637c82a3156602946eb90bb1c39029615181d716321b1c9ad8929125620f4462888d093e126c05284cd24a234a27afcddd00aa364c0ee8dbe89f313e471186c726b6149426989c19252231424d44f98dda1214151871b0df213e46ea8e0f0daa1b1c9ad85250d7a248c4e08767102513e637c840d0c6a43849ba84f90daa349e35e8b89a9161de227cc631096618d42fd8dd71b36378c29285df17890bfe00c801b081a18d402c8d571bba375437c86d326ea1af43bc91d505fe133427c8dd91ebe01b2199c40f081226b4189862b0c6218dc31a91bd01c6006400d840d1f4e0ccc24989c904e609bc6a28d3d0df21b4c9ba86bd0ef213f48ea43339f4e34b41518d270806103c16b80e3081226b418b8b890062))) (q (ReplayFast.packedGroup 6 0x355a467c403081e132c16880e30c6e18ac24586a70d6a524a34ac29f1bad132e1c982ff09f2038c31b840f03b2102431581db044249a4025854d15da00bc26586950622233c4959371294124ae4ee89e10a42156c6bd48cf9ab235443aec55b05c2278234ac39303b6076493486370c56153411082ff009600bc26584f901c6075c34a8d61099e48746aa86e9813a3ec234ac1db03b20884025802f15da49a436d86951bda099c9308e228d2b04dc29084cf12ee027451a44cb891a0bfc201840903ae358c70e8521132636e40ee82051b1e28540e68476897b0884025802e872737c46b284f904ce096c1318e3500da384c8658d9103ba36f217fc2ff0996350c07184f90dd20e4c25e86cf04ca4d946f844cb8eba132c27c86e905fe0e4c25e80e3119e24ac80b85211ac61a5447650179c3a15642ad8e271af61c843798765061e09946f6492b89961d7446784f905fe146c3748393097a038c31b840f03b2100c318862b0c6a076c93482d1273a405c2ac82711bc123b64958d6291d707640ed94a924d252ca467c4f905fe1d7446780e309f21ba417f8393097a1b3c5818161255e1c423aec4cb0a3613e437482ff072612f4071840f03b2100c0ed8d2d1a82148469f926905a234dc9ce829f1a9215645e844cb81c613e437482ff072612f40ec81db099634b493c8d3724d234fc7bb875c800f133c01f8581108a23b4003883901891d766a084cf007e04dc0ed81d71a921564376875f146634bc47688eb022a48c449682dd0eba126a93cc4f9099634b41c98d410dd20bfc25e80e3081e100c318863504520a7c168826f291e34f487093751a6617ec6a685df1eee2f342ac8d48899713e41c9863703b218c4315863503b6132c26b84dd1c3a49a480bc2712689132e27c82ff01c61ba41c984bd0d9e132c13293651ab124ae2ac8d6a8d2b156c4958d50899713e4138803309f20bfc46786e9072612f431b86310c5618d434a934500ca09ec80b84ca8d2b13e417f80e30dd20e4c25e86cf0d2a09949b28dee8d2b0bfc01984f9119e019480b8694a1af389c86b8d7a8d2b0bfc27c88cf0dd20e4c25e869501c5435e0388dec8d2b01940ed81d924d200cc86b8de325b249e497586951bd94b662ac855b1eee18dc2078631081218ac31a81db03ae0c4ca4b50d780ca1da26f1c6cf26c928ce2ac8580899718dc318862b0c6a4d146ea8065291e43849ba8d9b122e378a25ec63703b218ac0ed8d671a8a38d47168033119e135c2428065097a132c14f8ddd044249a42a6850b1c4628cc51a80b9005e01546c98c4ba7f61266918881702fa1262265cd671a8a38d471688cf097a019426b80330c6e076431581db04e2377411092690a9a142c7118bbb146a00bc02a822f1b26312c0c1808f25b2126225ec1d903b61484a5d8e2287271ba427c936b1a8a52f427c86e905fe4dac71a8d45119e076c0ec848d0726088c01780310e0a388c26e82711bba01546c984cb1b4612f41ca9392897b01840b5808f105612f486b4393a6d60e4a7d3cdf11bda373c290829f17750e4e3748fa685ff13e4374883f1a8a527420782ff081213ac1c9831704ca422c6f9549d8dd220fc6a284f91ace0bfc20781d90812076c716949d062652ec7208e2d0dda351409780331c46134ca5254c1a6ea2012a52c06503b2075c13d94a51c2a390c047882b256221c448b85dd1b460ecc0df54bf84f63852a4ec6e9107e351417f8e411ace13e4a5f8e2309a61d7ca4e8d80a97f13e4a5ec1d903b652ee9348f5e950713dc5414fa79a8a3e9c27c54b98dea2012a5bce1109a6383aa5ac313293952ce01980391ac152c66da84d31b7152be5608ae924930c8455c42ffa4920bfaa54c0370066355a705c6cf25790bfe0718e0b0dd213e417f8d449e5313342698fc31c590c6602a831885ff1c84132827104f637cc6ee8e1504461bfc36d949905fe006c35e4e0b81c61ba427c840f08060b4436d8e0b1e5249246b394a90dfe3e9aa54cb891c5a019409780332952390c132827b1be638548ec8dfd1b4552a63f88e44a94b099413d8df326ea3852924c6f329493ca637480e31a8a1bcc85c4e0b83b6076493484cd1f86352c95e8d449a9713346a584d3257a38b26a5c4cd257a388a374c0e3081e076420181db0dd249247948e0b24d20b446a54e0b899a3f0c9d084df09b2382a9d0cd4109a234fa794c6e909f207640ed926b24d23ca4706526ba4d6137c2708e20a4d7350c26d8d3ea49313e413f92491c1a13e2924c6e9099a13e420781d90812076c9348f291a7e13446a08393062e099c8458d389e5309fc27c4393881e10240ed81d7022a49241c946e989f209fc3744e0b971238726a5c6d91c152ac67d88dc29507174425449078c021322467c13d025e35923b3c32115611ba637484f924d634fc69686370c561d9c6a1854d0a4204dc0b38afa8ecf075c2758fb11a691ba66a784f90dd235246a082671a72088c3b384f91a5a1d7c69781d70ab248746a186911a6a3ec42c488cf1a6a34b420781d90806076c06181dd1a62241c5f08a8d05a201540174907880610240eb8213040e2d6c0e88476919f075c5b5820719fd1d9e27c8d2d0dd249ac69f80e30c6e18ac3b38d430a9a1484678476784ce34e43b3827d1a791d9e348863126ea35342a787df0f7a352a3afc0a3023a) (q (ReplayFast.packedGroup 6 0x2bb49284e278ab62ad26fbc2611bbd37c66fa826d1c7d364600981149b1f075c69a8d4524d63ec2519c1db03ae01f408a48ed83ae28cc0eb88ec9b0f38d41368df09b0b193c21387da9aff381c1328df69afb473c2304d7b82ce04426b2ce0309b237fa531ca630aba156c71846e983ae1ba26b1c08521153586459845c9aaf193c3ed4d31910622d25e1cde104f2390255acab501862bda5ddcbbb1786046408f8d42978734b40928d64977734bc6a881311afd2ace20486311005298e31b86310c5618d46bf8d850ab235f251acdad04fe36fa519c213040a2a9a4bccdad1b7e099c6d4494b929637a413f8df2929709941368e0285ff37d41348e1685c7022c0098d3b05fe34bc03e894b0806103c17182d71ec6523a171c94b01160bfc697807f00fa01ec3678d391a76103c2048f771a920c4c171937f12f1252e04582ff1a5e34ec4a58d4493bb350426a93a1295a350a4bccd331a7235043188409081a18d46a683cb0bf6177c1cf8bee929701f41338d3889f3252c0c242ff81160bfc6a080831a6634ec0428d3905c21024070840f062213e217fc08b05fe020469980e11a5a34ec09c84030812075c0ae8d3503d6077469881d108ee34f422d8a9c89f74e846a244f981c204e40eb815d1a6a07ac54b44b389661bac9d0938c85ff12cc070808b010e34b469a81dd038a34c209cc2ff011604e46ad812d023634ec0398d76827304e409981271a5a01cc6a842ff811636b46aa811d025e35bc0398d348117038c17f808b09f613e2477c1d712c208144b748eda8d22b9a2c0c6a70d5200ba27dc6d9009a13eca5544f98b0213e447782ff13ba012402588ed09f209cc4bc8d5693bb23b427c81db03b200bc353848d0b02022c17f850504ce09cc13e8aed03ae28cc7d88a35047a298c2688ded13ba383a531cdef13ba384251ac273146a13446ec4a3395da369c6d48db1047a27761f2937c93b734a46da492b8d6a1a9c2c4874c91df088411192c291db16046b382ff1b7e07740e78d92919f07746c9458181160bfc1c9c5070e2d022e07183930b02022c7bb8e3481170bfc045858109f2233c13e8e1326ea120471d8e3c919f160446784f88b030bfc045822313b223b44ed858110b3135426d8e1c8b03276c476808b07261bfc12a82dd09f2216409b875505fe088c4ec82410b02387486b86eb00d6028c2ad938c8b03076c0ec808b0446160401784f9072601c442c81370c6e18ac17f89d90a9a14840b189768b03276c27c88ed01c6022c17f822313b20e4c7bb807110b204dc025892b0a422bbc46088ef0b0209cc6b9855b1bb1276e27c88ed01160bfc111885903b2076c246802f0096012413989799b0e07746d3492b809628d2476c0e3011618dc31582ff044627642a683931eee01c427c8859026e103c0ec840303b6388c29088ed091a00bc025804905a237746c9829f178523b66c089d91c4607640ed8e2d099e156c5258cd715ee026401748598726038c42c8f771acd216627c808b072601c46a8812b05fe088c0ec81db10b2012c017848d1ac6156c0b1897890b309cc6ab439392560bfc045822309f207640ed83931c6a2164246802f0096233e139806c90b324ac1c98e351c720bfc045822313b238846b284f903b6075c71584d10ebe35fc08686e91b790e4e27c82ff011624ac1c9822313b2038c20781d90812076c0eb88590db6012c11e8aed005e09549be848d062e043408b9189119e276c29088ed132635524edc48d03ae276c6da8993932e081450d48cf891a18dc315854d03ae264c50a8205119d216627c82ff011624ac1c986370c56088c4ec854d01c6103c20182d110b227743828a33146a2acc04c925093bb18dc315854d13ba2f0451a8521146528d671182731bad277647689db0a422acc04c8bbb099e136c71649db9c3a1564713485983b2076c01786a70d6a1d321c9c2990d2a0e4c4ed4695809652621c9c22313b21a541c984db1ace0a7c6ee43938446277442c839293bb276434a89dd1467355c1398d6693bb04dc14f85211bba37847f78a3293b7359414f806c8d2b1a546b049c38df24aa2495c08b0df24e0c07148cf9b7a35546dc8dc31b6a132e2ac80078a42001a045c9dd01150e4e31b86310c5618d46b1829f2689022e20784cb09f2038c20483110116528481092c2811713e44678409081e0c441c9840309960b4417f892b0d6226ac14f80c31bb2276c0458d98925713e41c984cb05fe27644e184cd258618dc318862b0c6a497c49549d983b2076c245804d005d270e27c88cf081e0e4c20184cb05a20bfc31b86310c5618d42a692c3138613d4495c92b1bdd270e96186370c6218ac31a925f1f4e24ae12d9344919f132c49584f88727132c27c892b0812103c4ee83110c6e233c20184cb05a20e4c17f84f90c5635ec4ec854d146a14844e18a63053e2eec04c8ab294c704dc6e78a631ae61bc42ad80a305c24e324e1c1d903b600bc4e18d8f14912766204840f062235ec0ec81db009a2bb401786b713b21d94a504d8f853e156c6b949d9a92227626bdc1d903b6133c51a804d15da00bc35b8765294226ac4ef829f1f0928d66eb8d7b1bda0a7c2ad82e11715277626584f913ba28d49614d59899e388a51ac0e30806103c26582d105fe1b3c957939d25c636624eec40f081252d2495cd5904b6) (ReplayFast.packedGroup 6 0x354a524c4bb1c7e2924717848d03b2076c25e802f1bea08846fb4a49897638fc0eb8a491aa5286e0298a1a9493024c71b84d909a2351c7128047143714f497d49ef881e100c0ed80d701b60144169497589a64baa446c25f1bbd12ee049883f1c6d0c660ab82ff808e027a049c3191ad20bfc029888d13de055450d809f14360c646b4888d13de055425d8d8312ea38bc2ad82ff081e102403b8df5012638fc36992bd1c8e0c6c1758abf02523702049c88d00ee37d40498df69437223427f82fe93df223417f80931bbe075c7028dc113de3ec428082731c7d27be25d8d8312ea38bc2ad888d05fe024c6ef8403081a075c26a8e3f266e437c72483911b2a0da459c89ef03d6276403a8da492eb0bfc18c8d6900a6223427480791c6122366a380931bbe0bfc12f82791bea13c68de8e3e897b07640ed8223010a00ba17fc0931bbe0c646b4856b0c6e103c201862b0a9612f41698e0505fe25d444644bd8ad618ac31b854b063235a40ed84bd008e055406b44bd8126377c6a382791c7e13c425e8e1689e3024c6fe44bd9b8212ec6c181251c4a12f471784cf0126377c0228e4d03ae3ec4201862b08ea183c51b880f1c8e4e3c3f744bd812615ac31586370a960c646b484f112ea12f46a34975881e100c0ed804702aa1d7616980dc897b024c25e8dde89e315ac31586370a96024c6ef83191ad24bec0238d47097b097c13c8df515de38fa25dc3191ad212ec702814b0126377c90e80731a8e01f425e44bb8126377c18c8d690ad6103c201831d05a60bfc0a4888c85ff18dc31581db01b60354029854a81270c646b4856b0c6e076431581db00a212ec6fa809324d2152c97d80dd057e381417f814914350bfe18c8d6903b601442b5862b0c6e076404992690a96037415f8e05044200bc2468e2f097637d420784091b060c443ae4093863235a402882ff0dc2024c6d28a4916023812049c4f11c5e25d425d8df5063235a42078409032a292c6c180870ab62bdc70283110256024c96f4af780a2076c15f815501a9292e18c8d6900a2076c5258e0502960afc06a4a4b80e6351c25d82651be90bfe18c8d6900a215ac31b862b03b6152c06e82bf1c0a292417f8da4949312ec6fa8075143709946a342ff863235a40ed80510ad618ac31b854b01ba0afc70292fb022e38942788e2f00ba25d425d8df503ae06540498d830292351c6e082ff1f62142c36a8a1b0479024e207840901c2156c17080870622024c60144f180f2351c25d8df5063235a42b584f1057e0994702497592ea351c26b84e11c5e42ec71f497592ea133418c8d6900a2100c20680791c5e13542678e3f1c4a1b5486f934f047a074c1c64975863235a4028822103b2076c934802f091a38942678e2e89770c646b4856b097601f403b84f1057e38144ba86f922420c646b4856b09e20afc31b80510c56152c0b292fa943700e4865837f1b2a39243b48a3892eb349c6a344f180a218dc31581db01ba28f42a544bb8976076c0ec8221063235a4028802f0c6e12342b581d71c5e360c2ad89970c5649a42a580dd057e1a9c576823d26fa37041029189143512ee18c8d6903b601442b5862b0c6e0764934854b01ba0afc110802f091a38bc3538aed03ae3704038823d1c8e4df42ac918913250c6605983191b0612ec4ba8df4897712ec6a3824104d237c470b84f121963632278c4bb1a8e377c2788a3384f238fa4bac07d01c620c617d8a3289e3377c25d8d470632360c1388e0521aa12f612f8df489770c646c180b303b6075c039883101c512660ec81db09790c662b586370c5602cc2a881d903b6047c18c8d47097637d424c855d0ab6391c717848d0dfa01e427892511c4a13d42908e3f149200bc71c89749493012c6fb44f180f201344ec84e90d5212b224cc3191a8e047c2b586370c5602cc2a8840f0806126403c8e2f09e238945248ab505b213fc85e4a4980f238bc0eb80931b823ec447884d51c7d13c629084cf15ee024c66b44998632351c2b586370c5602cc2a881d903b613c4712852114921262278c0b3081e076420181db13b249a452482d90186271a25dc3191a8e15ac31b862b016615440ec81db044601dc4ec80e31c4a4ea42908e470aba12665258d97005d0c6608f80e10ad618dc31580b30aa2103c20180891c7a0c6404582d702c202147138e2e863338f4019805f023e028c2b586370c5602cc2a884f11c2e12ec723855d1f4e48c441c8dfd050238fc7c28e250906148426e8a470936031436584990532392418c8d949f0b13f485e4dfd84ea377a25dce3d0066047c0518f8505fa017c4a98d63010238bc6d284850ab6023c416882b25624d7425d44f19c7a00cc08f84f11bbe37f471e8033023e391c13c8e3f1f822bbe37c808526d113c605980a3023e38f47f79231006615ac31b862b0aa237f47238fc121b602143828e2524a22bbc2788e3e9f8338bc26b8a369bfb017c7c286ff05fa47646b188151b4a38bc6fe8fc09fdf017c4658fa71c8e3e1437f82fd23b2358c40a8da51c5e245c7e04fa79196210402f855d01f20b746b18e2f09ae49f27c2c4d709c213747178e3f1086389271ecdf50112047c07080b30ad6103c2048df104be377c36a8f851c7a175418d815f157d38f61758e3c9f0b157471ec5d51c8d38ee3078605098538e604b809d1c63))))) (q (q (q (ReplayFast.packedGroup 6 0xbec085449d9b02046c6b3409980ee088c284850510621ba404c860f093a181c00182771b0204a471a449d83b2076c24e81d712c2081c4be46e9899a183c3b486e911d91da603b822303b2076c48b849d813600ba024c12712e2074c0eb849d10e223bc7d880490ed2384c4188d790252027430788ec8ed3075c43888ef1f6201242798e112752386470a86e702b60d141a382dd05f60b1c6bc87691abd23be03b822313b2102420688ef27261c4e92185f30e2501262798099099a1d746ea807704462764707804527523864708804905f647fc6bc855f24fa232c918900d0a36036c6af811b1569012603b825506822bb416380491abe07746c5409980ee100ca1a809915da0952438c6cf0df2498224ec1d303b6075c24e8d7900e621c4086449d83a6049c3ae8a1b1c2a37ac4b8840f03b210240ed80e1132601d44ce849d058e357c08d89ab06363864175896712ca077401780491b1526ae3678a4a893b103c204849d068126760708deb0c6e103c204862b02b605547098d5f1356267418d8e1905d615744ef8b8b13b2030c2a68c089357056c70981d903b60cdc8108e1905d615744f089df012e00ba4c9c1d3024e1d7450d8e150d9e25c46d081eb1326056c4d58a4b8a124af24d5ce1301c237ac207840903ae0c6c70c82eb0aba2caa4cec15502b61b3c95e939d0a0236624c9c97103a636840f5840d08120f04070812703b6264c08d8d5f008e0b1c06a4993824e074c3ae8a1b1c2a37ac207840903ae2a6c1218a97093b3ddc18d412792e2074c207840903ae072424e807300ee0c4404889931b4237ec6bc8deb024e07ac1708a969327127404881d3081a10240e48077078201cc0098971080611dc525899303ae07ac4ce81390252049c4468e00933b2a741ea8a9a932735d41318d7691df385470884d11c1d1a5636d82cd04751276045804709e22bb434a81d903b623bc017822324c21272477c9710812074c201847703ae123448b88ef013a3ec4541899d096a264a4cec99d13561814511c205040e289a4d5c205144526760eb89ab0c0a2672541c1d31506384248bc1d7122d26ae0eb89a1931e084c4d04971935625c46f18da892e3074c6d8826304ba25c2541c6370c6218ac31a8dff011609bc34a934494973674131825d1b3e1d746cd4a339bba09746f94a1b943609dc1358dce943737541308dea9357074c6d88dbf04ee09f44b8cda70eba36b248bc203041e263a446c54125f521c60a4814f01151a5616686949087356471647698146046c2af930a8ebb012c07145818d9e1d3228ec6cf21a513c60ec81db0b0112f62ad81eb02522a8a25dc5df1829127696194a71c050e6637d876481c70b04a19409381c6024c71b84f10732377c07180931c6e140c519439981c6024c71b84bd097601546ca804b1a8e00c41cc8e2501c613340498e3700ca140c71f86c30ed228e424e8e490b621b7c3ae882b2562147448b8e4b0eda1e841bf82811c2d147669584bb00aa36541cc8e2501c6024c71b85031c7e1b0c01884cd0ed212742d9849b0c8a01446b4851d0096351c375875d10564ac4438806512ea199c45488fd1b4a17940e587c11c2d1d76071875d0976012c6a3806500621334047476981c61d7425d804b1a8e019401884cd0ed11d7625d804b1a8e004c0288d69022e046454144bb81c6024c71b84bb0a0638fa25dc0931c6e038c25d84f18a0a351a25dc0e3012638dc25d84bd89d638ba25dc3991c4a00e438480e3099a37c413f82811c0a385c0e88d950976391c25e8e49147222f4958927d1062360a25ec6df21d912ee1cc8e2512a61bfc17e808104a620546d28395033a05ac99d439981c6024c27b8e3681c7024c71b80e31ada0e646c1807f00e612ea1cccd6d01c6024c71b83991b4a01d404184bb9a8e38bc26c883f1c7d0e6607084bd1bea12ec71280e30026024c71b840f080610240eb84f11a8e1d741cc815702b6381418882d71b820b8451e81eb291a2c421ccc195097a37d425d8e25012638dc204840d03ae286c6b48dc103d607746ca81cd1c2e0f041cc8a9a8ebb12ec71280931c6e045c50d8d6902363702278c4bd032a038c0708089010e12ec71288431be112f66b684bb1c4a038c04280771c5e351c26c84f08977075c6a984bb1a8e137c2698e3f1c5e42ec0718023002612f44468df48977124c0718013012638dc31b840f080618ac03b80791bea38bc2688e3f09763d8c3ae855305ae056c2c9475d95ee074c70282631c2d12ee6fa8ddf03a6097470b40e3897638fc3ae8d6912e238940718d6d09be3f92071c0e3243a25c471280e30eba35a425d8e3f081e076420181db1ada134426f8e2f1a8e12347e1802f09320b644d549bf817626fa4d5cd83044637d420784091c8e0c6c1758965017626aa4b8c9711a8e038c525809e92e3038c4b88a83a43a360a4b8c1db03b2122c525802f044637d4071875d1ad212ec71f840f0812038408c897109b238bc7e18e4706360bac4b24a4b83b607649348ddf097638fc02682791a8d038e3ae80e3097638fc0498e3703b2076c0eb815b1a8e37047d884df1c4a49a413c8dde94931b74541475d897638fc0498e37081e076420181db03ae29240ab81591a8e37047d884df1c4a49a4029853d0eb9292625d8e3f012638dc0eb8a1b1c4a29240238d4709be) (q (ReplayFast.packedGroup 6 0x49e5dd80311a8627246978d2d1a9214842ae8d4524d6427207dc6db26c9026607b804901f6026469e81271bc6351204cc04901ee03ec04c8de312cd026602480f701f6378c04c40fb89f634dc69c825d1a7903de01b80490c62102407b81290a3a03ea094c637080618ac36d80e305820144a4580590a9a3ff43f5874e81f713ac41883b312a604a423a81cb07ce4e4c07d8d4e825313ac0eb81cb0966350c6a48d351a5e34cc094855d03d62a8a259c88d122e12cc07d81250e0a38ec47643b389d6021404081d701f6350c6a08d351a5e12f469940fb83ae223407d8917096612f41d940f78c62102407b851d8d9e3ddc24ed37f100903de28e82c701ee004c071803700921274275451d81ee004c0718117006e012428e851b10e213ac042807d0ed223ac5e1888d01f6233c48bc06d04f238d2467c55f09ae233a475cd431a5e35146a48d4113ba298c467ce8f24f921c628e80f70026038c01b80490c6e103c204862b0d9e3ddc38b871109fa1be42a6814b06360cfc23a8d4f1bca097c6fc451d81ee004c07180370092076c06e849d09d61b3c2c0449d80fa057a07bc037009207640ed80f70a3a038c160805124d212742c0874d0d561c840af8831236e075c2858d8f1b0e233c26b88711561233e716826d1bdd21c626b855919bd160667185808a3b03dc01b804903b6075c28e87170e2213f43558aed093a1d3419b82c70e2704540af451d809213ac4a986310812530207bc03700921a8436c86cf0db603da275c71310e2351224ec6370c56033c2a640f781ee452428540f79b1e245c2594037809218c420480f712ca1274281803701321c4c4b38953298100de01b849d0b1213ac28184cd12ca03dc0a98159081e100c31884090c561b6c16093790e9e1474a4587eb08ea0cfca60831a8a3b23ac08b851d050236047168a371c8114767088e19146e35e224ec96501ee00dc0ac849d0db6038c1608055107e14746df826d050236a46d893752916371c3de8dc48a3b08e40ed81d924d2075c7d888cf04da0a0426f84d91bda383c70e83e5272512764b280f7006e05640eb883f09663ec424e891700ae1474467c8cf1acd245e0eb8fb1122e09e426f8dd6922f075c7d887131c464cfc26980fa893b1c4c111804903b2076c01794ad091a127407d8279122d259607b801301c652b44b2883f03ae1c4c25980851f6203ec26984d91c45259607b803702b2004c07194a902a6045c266850309d61c4c07d8769178628dc446cd8104f235ca3b4c6ff05fa4dc21d9cda304f2366a07dce2d04f2376207bc03702a6056408b80491a6a34b469780a3107e35143b484cd09d616246a0806b111a34dc09382611a7a34e407b808101f60b7417e93a31a9103ee0248d331a8218c431a81d7102a35342fd80fb0abe352437f937081ef01ac4a98d490abe49f49d188cd05ba4ca412880f7076607ac699488d80d6012436d80e30582004c9bc874d1a921aac9d182dd05d6095469c4769809220fc6a28d350a3b075c3868fb0806f012401b8d35006e147416083470ed211d46e54769907e1ba66d882811b7d171e3b485c68a3b00dc41f84b289f713ec13a82691b9d13ee6f5825f1ba912ce6d382791b7d00de024840309f6133428184f709d612cc4b28037002601f444680e30132259c28e827913260bf49f68833254e0d1228ecd6703a2233a01bc965096613ec27584f70a06133437489530a3a264c13c80371c5a36044b88e40932718dc318862b0c6a4d146eb8d731bc200e44b8c121146d259e70a82791ba90266140809891df04840968d508a3b100c204840d0db6038c16080550a3a08e4477834692cb12cc27d85030e26038c1608055068e147428187130db608e42018409081a23be1c6847b0c1a4a12389c7131be6097c6ee471384da09e46e745c79c2a09b46f544b389f6140c0248d45096634e413582611a7a34dc28ec6db0582430c11c44b389f6140c0248d4509d6350427b81d7096634dc28e801300fa02044468d2f1a6634b40f5811b1551147627b8d3f008a13ac6a084cd0dd2254c6978d4924fa232c918900d0a36183c2ca44b38092038c160805100260d042e38d2d12a60b7469780a302363524035855f096513ee27d87130a3921c669c82611a6d14760eb8fb10a3a0124438471389f6499c0eb8fb10e1a075c7d8851d081e1024711933f1be6097c6ee80e30582004c1a08f29243a0c6a27dc1d71f62012438984fb11de499c24e8279107e38b448bc4d31c4523be0eb8fb1009220fc438c70d1a8913ee02486db01c60b0402c8239068e21c441f84fa90e30fa4a5b4713880610241e6871305820d1c7f9847a8ed30a041348df28e270124093871701311276a4d8d36824f09dc1408d368133351413a8ddc8093100c204840d03ae074c4b881270eba012404c8fb10ed2088c03b89d91386073c1c4849d0e0a1c0c438815b0dd207241e293390e1a36040f58da2893b100c093875d081a074c3b48077013225c40eb8fb11386073c1c4822313b24ea4024840905b64df4389887102b60c642cb869108f61c347208d81093a38b42af8ac890e3210c13b885900d9210e4218e348e2701dc204840d0e251da604c8049024e1d740e98a1b0e2e28ca04cc049024e1d740e98099143614245194099824e01243ae897103a60262374c1db03ae) (ReplayFast.packedGroup 6 0x149c11685a10b3e00fc05b86cb1039359636b8d65101e35a635086a508aa4f1c3ff86310ce20c343dd4d658dae203c9e3863108aa0c34198828d08364f1c06f87ff0c5e197c6a5872b151a359c3818d5f8636118c07088b1239a07d45c04d53869e00ba36bc80f0dae0a342178d530e8a08c416982fd20aa40cc12e90249aa71d843b184551b960c346b38d6d141d1b5e40785950ec21b5c17e8d5f0e920b043678d1119fe15c46a94d5f8dae0c74146842f083635946b482310da20b641c7838b01660d346af8d4b08c622cc42f84ba9adb0f5482a4d698ec61c426b2ca8d0ec21d8c22a8dcb1ace08c46b24d67885e478c90383510d79359682a908704ee40924f7c4551ef11b5e3b08763051a10bc22a89ef0e5a1d2401886d704620e3c168804f25fa035c188801d2389357e02784550cea4bf40ff49ef851a10bc7d682d313de088411891e306a22a3435e439d85da0e740f74d5ba3a608b255ac7b7156935661898d41062d144e2898515052d354e83a806d04c240aa15ad207056a10426a6cc8f01ce2d2a6a5c43d08722d2a6a4c0511ec5351e02893129a7710ec69d4d439166474c25e4d4180fa4df269fd1f508c934f65fe83271ece2ff463d944d04860c9c8134d3b88722fc269cc1311e1134de1a8841099eb0ecc67a4d338d4a1a843dd4d2d93b20e42695c11116e23dd2580c42f16012dc65b88c1701ce2cba5b8c0e501d22dc2693c1fd03fe01ec0874469885e0dcc2344b1196223342671c59520f9335e03993aa98bf01dc1284c4b851a10bc01891e705a130261fc82ee97870d1c8214bbb815a0a5a5c5c0e70cd607d2595c32f17c12c4620d83cd0662119445991d326c6183468c4b0185a60dcc2084af78cea115c4024aef8ec61af255fc32924d92ad63d986bc817f02fc558c571282d2a0e1488f5894c710e48fb4a4b8cd207d2523c43d03e928f63b08f589473113c2084a3380a22c0250dc19b0cd207ca4f0c6330a952776327946a93b3102c16c47818f021e9a4e4c2d505b20a341a249ad84520aaa4d5c883055921162678844919b21c4466499d8cc651b24c9c06b274525d633091ea90870ca492440f781ee210a4b8c06512e91f46228944289db0474276403d807a3fd23b5c7d10ed5259e21188408977109c25d403782b200da4b2c0452019029618e80a4929710b4a1f4947808628e2164c0510591245e246932491e3112490d46ed8abe1bb41729360847f1b6c11f48ef80b228f2476c42d286123ae28088f091a702144a348cf80b249ea466c67501be4d7c8eb888d8df61eea438c44928ed2166a1382a690831934a4448398c9a11848fa9488906b42f42a282d09063109c327885f23a6078c9e590e2905f10c40c787990719205e336931e8e2b105c197845c8d371924a3543b38c9a0eca34ac80f01bd17be33089388b8f4a3c0f9458187aa119227cc0a3007613e22a1c33b08f914ce0d6844f078113ee189831701524f0225ec41b26c512ee32781e489671d1c94543b3817a0792166cc05195e0ca4579423f80a20b3411f43a98a66150c31c43a787520fcc1d342e38e361d6a165c66b24ae07c2163c6670b3a51ec2f141398db60b2c11d404983b2076c02441298dae4d0a08ac8ef1aaa04646b740fb80f6045207bc8591c561344710405d8df20172043c02325e10176367935880930884028802e80671b0c24d4031812600c4043804912960b1c093808b010a021c02482c70db6049c045801304760a6407d823d06fe0df44a5807d010201740118139081e18c42048635025209fc7168d931ace368c6c0803505c600cc07b83171c8217ec72182e509750b8e0518e2d0db6100c315840d0c6a157c2ad8e411c6a1c842f787790fe21fac3a4851b0a7603146a5883927f504a6043804912960b1c093808b00fa1b6c009823b053203ec11e837f06fa01740118139080618ac20686351aca37fc6bb81291b12356c051855f006a381c04787210bde20b43bc87f110721fac62f80c4858f0b1c70182791ba50b1e13f8f5e8093021c02482e31a7635140938e0c80671c84043840d0c6a252c37f80fb23b204a413f82711c5a36046d18ddd090a019409186db024e022c6b38023002600cc05185ef047a08ec1be837f0532364c3bc816b102a0b7407c8841265220e440b88cd105e0ccc34d8975011e146c71184cd217904a604380fb1aca37fc70189ad04f21bac6e992eb024e234c09c8d5b106a00cc04740fb81f60a0413f8dfa81f752fc7014087810e012407d812705c6022c040808300f63ddc6bf82c7025237fc1328dee858f35dc1328d748253022c03d84090102103c18881390abe04a4a5087148253057455f408781f6049c0458049081e10240eb93830dee1be43798087062620fc6bd412780a21a5207dc0491bc6026207bc40f081220549f593748133523c6f4949f1ba500c6018809280bf34b408d8d34806f0b1c2a080da8063012431b862b006e03dc04c86db01c60b0402880590a9a160402f88310061017e2e38d451a7209ac69e4031806e0264071805900a200c40098055058208a407b804912a603ec093812900be384c1408e34825338641408e4080bf04a42ae805e825336041408d7880bf2eec31b862b0a9a017c0948d671c46364c0518521090613745238c4a82532eec31b862b0a9a0a046af815f1569))) (q (ReplayFast.packedGroup 6 0xacc5768410838310bc0e0838905661264208416d8bae51340b682530df2317c6c38b711cbe0a047b7416d82da175e70c842f022e38ac713847b069a0f0c3f987f10f66309c1a683c1085e06c40d38da91b4a1044353897305661b5c2eb83889b53076c6d48dc302160bac6b74e378e22175437a87fe9c6b109c8f08867281921262d78638828312ec42481409c6338c413a8269201d38c6739825d1ce138be717826b04d239fa717d02d050239ca715ce27069a14ca713cca1184e38361218e0c9c4b0ddc2084e21869e104270ed3712601386608b83449c2f09dc8074e159c0e33426d2c42f082236940c592f49c274fb4a2d87fe9c230c5c18886ff1c1f01dc9be4e0d87b240a2703c4590081359622a8d649c0b192c29187da9c033a5c1308eea9bff0bb41fc83a09bfb203c82149338cea115c4994ddd88361f626e9c7b9100934ae08b8d2a8e73104433a8d4c8e6f06540f946978e721a5c39b472b8c6e1caa6d8cd8f054d276621789d9071136be3b1927e9af7165c7b64d658ec61d846b3481d8ae23442273d1cd01ca0e7430e81f4808301041f284e71aca0f945958117068e2072182c44d03ae06b42998411060a4eaa6b2c30d07c236c2273c4e700812ea66bd83b289cf0f946ff446988a20f941a681ad0a660f143818d64870325cc944404188d201041c08d25022e139c1a383cd06621194459885f06622f1c3068ced0e2e1c3481d44e7851a0f3419884651166217c2348419053210c41e68ba9246a427c3cc837f1c010e06702838120aa38144078b2b08ca139c4594d6d88aa1d8c1898c0f8e062bda4d6c179031e26b25c6c4550cea25cc35e85a10ec60c6a4d6c1e303be192405d8bd689cf21fc42f843116562f845e380bb135a1e640c784e687030cc4702842f00820e045c684b3175310646508cff08724ebc1d94b8d88d201046b6838186620e02417c595209120761f090348703106422a880f051a11a41f084651166217c1d98db123c610bc14c8cff246a427c3cc83791c0101060208469022e0d0c1c0881d105e349240ec81d1a762e3420c8d7b255a44b41eb8ba90d36325a5e3cbe10d3634625c6cdd319450e064078381105f309c40e8d3b079a37f4459885f083221fc41749ad8cb619645e3482f876610c45f08cff01761a6ca2f865b1a321cb46ee4381901e207469d841908c622cc42f887f0702303c32d882e870334ec40e841908c622cc42f88b1101e26b41eb8ba90d3651ac1438c970c2e0e024d6c117068640d2417c431171a02ec34d81df183a05e43cc84e78fde0e3c39689ac870322941a4882e82db19d44994041885e11a46ff83cd00823494259881d1a76106422e88b310be0ecc67f4041822e37fc1a2881d101e0f3423288b310be22c469d846908320ecc91e8daf085e0a641ad909f0e8e0dfc1c082d305aa40f48088fb5050a02cc3648041114a079410c816d0c92139a6b6cd6d194538161eb8ca09c070b643ef838e9c030b6405981e50c9234626ffc81d022e0f841a290349bfb106422e4bc7883233d41d9869b178d361e08b8d869bbb1e643f74dd58eaa1e9457b4b4b97022e2c6884469822e37543e9835b016e203c1989043068e10bc1a2828d079a11944588899239a372c38b83e508aa1044234834906ea0d446ee8d4b1696421c81290950f7a09841d14dfb839607f26fcc43d171537de31386330aa537d642f832f1b8137ce1538df184520e3a6f7c3e108c937b61138d529bd3115433a8695060607fa6f2c7db242212ea6f0d1d310be193c25d87db01661cb47d64dc5901e37126eac7d31ba9377e31294069bab203c6ea4ddd8cea115440793c726be1d8c18192650f7537661488410873b4734443839d1149375e0d590ac9a87106c6a184629bab0f8482a4dd387ae44b26e2c3e12259370645984629b5b115c0708f789b4b10bc2088389045e4bd26b9c6691ae517ae6d184b50c3e17aa6d1c575096a158a6d0c3f905d20e8a6cfc44303e936760738d6e9b3707641a791e28b4304242d04d97845e062c1c74d95901e4d7a6c9c0e7197d363e1148388949703942218a4a9acb14cc0d68d6504a936367b4944d2051362e90890e29b13220c4314d8782222dc47b44c0f8766303a6c1c1ff0152349a6c0c08104a935fe33a91d69a9b07fc0568d26991f1e6c1c64b4b9696323c3358b4b1a9a07d26bdd1f508c535e68e784629ae7118c588d1cf03e902fe3258731017d02de5888c6f016e203c6b98d6d194135ce1a68d729aef104414883989ae72074613926d1166217c6b98d7593ba2f826b9c42f106135a628a8d269acb01f49d54933926601f47bc4d5f91622f0e8e6924f1a2120761948c268ef31a849c0471f816612ea05bcb1118de203c05b8b2b17851b5e205840107151686083802e8b3f0d443bc44b987160e3425bc05504750b2e5468a890d7902de36b80b7101e0a3422a841b278e037c3ff86310cbe0c345468d4b05961cfc3a28d670e060cc46af42cba78e2a3422a86310ffe0a3451e8d691ace1bd43819055210e09ac81940b78dae3594407872d08aa106c3e793c701be18c432f8671061a478c6a583491a2233fc5c080b70a1e039c2b881f510d621bc40d88250e3e159a05bc7cf15162a1c6888cff19422e0468f850f01ce192c2b8819b03ea0b2c43584b7097223648e988a91562) (q (ReplayFast.packedGroup 6 0x434e0d28358a19709e48b4487780b221da861c19b0cd20e949f781f298f711748f7836c986b430c61a83db18f5430e1e883d5188942ee90f836ea15f0b5c16990ad80a23f1284ec0270032035a71cce392095013e028804f071138560928e74808338540208fe387d2252a769c41705512bbe3b08aee9d3b1eb48f54e2f8862229c3f74dfd862e0c4c03e92f6903b207467f4249888e1894315824925211d5e014801b01a906ee218879902db19643f740b7808e3c82020c041037605b47c380b716561a541818dfc816f0fa405b41418cae154c31985da816f349402081bb02da0d6c08b814116563e1c3ab80b70b2e38bc81c894992923442717c3030d291d5e6688141808206ec22981d7085211dc0a0834d0eae3e1a0a0c0410376114c0eb842908ee3e1c17a830315ee34dc17d80e10cea0c74a3b8ca10f76391c74e83d92052412c136814097af38c47f18e2e979f3ff402583888377349470a842903760f8c1a68b810fa2347c3348ed302da2f5c4188ffd071221ac02581d5032a07c40738bce837732845c0816d03753a9e1358ea69da73b4c3bd8785071a063c68c50998e6233fa845c6150bc906ee0dd8d74a07b1b54368838e96572cac668502186260c5414991d0a03f1acc35587ba929315d467648a391462522381c7030f75405e1128223062514de98c8536a01b19c44024ffd8712328c11d4ff5a6320aba7f9c6db0e9506ee42e8d11239a3f920dbc1bb036e00ba7f7cc4b01020c427f2c44117153f0e0278051071d3ca61968be098970c5c188839d8dfe4df2020c39d07ca312c02045a38cae168a738ce7f1ce609847384e8f8026043a625c3e907390cf6056901e808305b408b8041067a312a744c72d0fd1381e32d928b0e760e026f9c85f28d537c620b84629b1309041e04a5394a6295401742c399460b0c1c44d5da3a64d8a67ac94f26c5328e1c486df07192ff621282ad263208b251cc34d147126b61c5841104520a1415448a787161b6c25c4513884a4d8a273c51308210e761ce84311e5205b408b8cf517fa36241a18df1084602ec14389ad19460d246ae87ef0e5a0ab44428883104e51ac30b84e70876229a6aec2870176108c6c481170c76196c43280db1aba139a6f8ccf51f853626194832317692ff667a804117f933d61ce880902da309c1ce84311e524ab43f487eb0e5a196c5f0842301760c8c1438cf51b120ab2669c18f1be10e76703839c935b108c42e887d03be26b41534ca388460e2c1c6822902f2328a663c287054d328e74481de935b05e46f8439d9e5205b41ce8cd317fa2ed421289dd01760c8c143886310ce220c4ad82a704520e3c0c79357198d139e1a4834d114a10fc63d439d9e5205b4214844b184e3a3c74e8423050e3f944d68349069a23ec1ce88710cea07f40ca84e71946348421f87ad114a187431085e489cf0a1c3e78ca1087e22921cec28708463a3c5c0839d0886139c651439d873a2e025ebc179031e38d45eb49ad8176108c0b6885d10fa26b46f94fe58176108c0b6838b071a08a474489ac9f8705b40208bb49f83477c2314f299e5238527dad1df21c53e9e28f89649f0b1eec57b4f798cae152a7bbc673037a0802794c94b1e5133d6211869b19e93d7e3d6859d03361792794c77b1d3a3b4e6c58d249d3b05b45f0439d884a1f3c22180e5050e277442e839d19413a3e1918be09b17362c4ee4e899b120a9a743c27721f9050605d81409c9b3a6c74382771d41392e7178e77205209b48254e498cea25ca723c6f32971390e07481429c8347d42304e3f8b3241f271ec7ad0b3a171e33485c69a7b0cc46684c4b97fa312c69e4e019c0242bc9f28eb09c0338041368279213138e613090289c5701cc03b83109c4f06c4a094381a6be037c33a86fb0701387640493349c333adc880825f216d2dc6217837316e1380674482611d313796202847a83c302f40f04da5884e0eca6b3c27b04fe09948834cbf84c63a720b6ce0702da112c6684c4b81d232fa51ac42723c125e61df8af682db381c0b68cd0849f3bac1398e9682db359c6d2897902da0cd42178117146a1bfc127929725ee48143968c4a946b05b419a81171b4a0f8c4bc828d26fa356401180771bca17546b28a351a69359e0b68979066a359a6f0d1d91a8207e26b3c1d7051a35b418691c51a8202049d54b0189a23b4a4bccb0102da0cd40b6828d0622485421781170ec21d8c6f0802312f208c4799938305a525e690a85d512f2359a6f2c013003a10bc11882d305a21d1406b4de1851a10bc086921d25ee00a416882311ac9370e7538eb704ce3baa6d4c4271bc12c066d2816d051a0cd40eb8d6d23c62c041b993831e6536968ff816c99af0d341e0416d82da385203ac07519ad361e213864f1bc92dc615c841095db07f403d81fe82db0fa40b6472b8f360e2a24ec5d509391ba61a4881a8baf102c168416d9c0e05b4217847719a105b60b685d71c3220541f1847527da1ffa36bce011d4d175e0b685d707c638622ebc16d022e0d1423a9033184e090c65041c19ef24d7c0e0867500f607f20e0c0df0df638720b6ce190bae05b41a68223085e11ec0e083c50e061fc412a802300ee1b5c1c580a126391b5e1a6842f04620acc1608ab50e5610420e0c08124ea070412a44998dd234d20e0c6af069a10bc0e0931d045e) (ReplayFast.packedGroup 6 0x355e79b81dd1f99150e215854285df0c7c1774d3da11622ea177c28705dd34ae477889d188b1e8c12c43f983ee06541fc4c358c563ddc0184bd78cb24a8c3f54bb5884e217c8e984bb1aae02cc98048d18f164c4a173c77b0fd507be8e68899114a07bc17383a0903b20549f687fc877706c412583c6875b1d8c3dd40879b12021c35e41a3882205c61dd8170806f00dc0d183ad16b24d7c06f867508ae3e1c0fe86fb23ae51dc0e181a5103a22044688d3d08ce1eec7e486a51c6e2ed41da83eb045e38025dac1a3075a2d6422b8037103a22044688d3d0cea475c9af80df0df651dc3dd876d1f0e07f40d284671f92365c61a912c944f0b3c72b81331d5d23460d183ad16b2115c33a935f01be478492f4881841e289240ec20f144d0eb60d181170fae112ca27803726be10ac225847b0cea07f41db80df03ae4cd40b88d768347068c1d68d3d20851afe7848e7502323d9a1dcc0151d1d0ed60e381fc875b068c97f803683830054009810c8347045c0e083b9068a478402083eb08aa00dc14683cd1b96068c3ff83031eea364c20c934283470ed43db83ad034640cc20882c5057a409412f82611d0a421c38b88d10a0e096440e41c1806e0704159833508562ed4440844b0082372c208877506b2005c11e86a10d461eec1cc86be976b00dc0e082b307720cd4215844b1b9610441d68881a6be34aa2e4c9730b91070601b81c1066a34aa0e0c3350856112c08b81c0877300dc44082bd057e0acc4858117068a115411080411b96104482a8c3506a60ee440087ff0c5e1d8c17e830317ae0f1c058804b036200bc353823c87731edc1dc8bd72066012c135823d0daa421a440c041022e22041a29055204a30d413a827704ba433474290872066493417e82fb20e642447ba855f1a21021e043802902152cae1ac8410910300dc215890a806f045c44080371656381c5ac8bb51f0e075c9af80df0cea115c18486fb23ae51dc79487bb0d4a1dd4208843107d608e46228c35045642a27e4c5a1073131161078c4486c70d941b18fc89e5347841a14e07806e045c1a3928e92934c5444e87e68e6f075c7034037822e4dd43eb803685ef19c49e3403788962204216847d17c2045c1a0873700822204216887d089646f41158da7240e00dc3ff880105ee1d8c3b08625082251443f592df0ee24a1a01bc881085a010443e91bd045600dc05d8f04806f2204216844b008221f46d39207022e1d5c06d865b25161cec3f58037251201b44a494808e6f112c440842d08fa045c1a0804118de2204794873696972d2c23e417182e24de2440c881022e0d1c595938116b2410a9c0c8812706037c9af88810082115c33a81d71f0e475c0fe8309034a4e025dac20f17694e0e1078cd0a70310d498253798eea0d62440c881022e1f5c9bacf290896513c08b80df0cea3e1c5a581fd00e211fc0e388cd0d4a38dc11c8e00a18711048614b4ba3c20d02440cf290082045c6928c6f17c235d4440847f068247845a54881879a3ca40208d2518de2f844408d75084e02ec43188610f0e220c4498858912b107c32488949813090c1ec8c0927914dae1288c5f010207525acc20f04062d6298cd1df256d0d7e98c82aa86bb0d741af81e69d1309b48804d7584562f825e3d315113a1e8c4678885a57e0502440cd751a4921f698a889d0fd1210611590108e6f10b45f0841f01760f7c115873719fe210443188611106224c42c82ab0ef63a2239bcbe104560f7c05d841f151a2a2421684470cb64a2c39d87eb0e5a1dec155887d110222148e68893104e0db40f28bc706920fcc30992a3049a0f9c29983c10e6e2e029b4c53305f651f29b0c19512114d764588df0a6b3106c3ed42df85be0e826b4c62f1ad14d3e143841d10354d16210822ca133349484c8be0896710cc25953439702344421e8d7d1715207640e907ca67710cc2085279883e49e299cd20d11664c961ee84648943195c2a984a10aa14c7e16887210db61d22989c41f217645226c4c0270042042a1c0c45703ae481c1c087ec87f30fe41a48d8905d912862508596a6171e2c8f643818e7a0e02980c72d05a93e0e21f8f82a5f71dc43ce52f1a1b622ca79ac7770b560d62772c3550785397672e8eb71e6a04c48a14e5d9cba3b92971c59720f9397609b813d1cb93b967a9812f1dc94b7e35c802d06b12ea620c8ba898f70d2c1e78c7aa5b3452490893b6a177060c85d52c3808e035a95ec35307894abe8f09042929318344a443fba8820fea947cb2b2085364e6c98b58a3c3037c1818f869eef1cb4a284e07a40e381a6e9c4511ba50dbe0c1878b06dd2b363bd91e0889f113c7bb435f86c60d7c56682a686bb10741ae527b91260fea1b0c361054d49e690688b324d70f7423051b7884e46da934c30306850cf6208830986120cf21aec85d10c6229444183f906ba0a9a933c0df26be497e2338398903f05ec0bf881ea3d71b6c8f5524984960c42921c3530821483e146920505a6014436a823ca3df0bcc1cd4b4b93ba218c441885d239a02ec21382a707ea2d2a8f5c04b0479479e4a791faa3c308a41b651d190ce256c45d51bd808231ba8dbc85f23a647841b390e2a293107c324818303c54486327818327a543b621c8460a1b7109c327885f23a6436a50dc4411435436e25d920f0fb5435ea2d93ed1009)))) (q (q (ReplayFast.packedGroup 6 0x52f4487894313f316c43e986a70d721e6c307856b084e122c9b18959104e12ec0598a511b32181c71a81790f0a4b642b5864f091a008c00d848b14ce531c4fc8a7d0a161c243e687c5079a1e943d6838f141e3bd4228926e94cf299c33e4a51805a008c00d802914a617bc3038a50a98f4b6404e897ca98b194ca5b497d92fa01044fc54c38a464172533c6630cc2299a702c42710be474c70284baa98329b42b78a5a9b0f148428f8d86a97f48446c254bd90be474c51a85b721c552ee3368972a9731a446e586850d1625caa5bc48f0916521c2a6872d0166361a755c48b20c932fe65f8eaa9ef318cc7bc54278b6e127a464c3af11913c8e3508f229d5b509c75654b58f324f0a573c6c715cd52ae13994aaa96715e42b98cf0a957288c13b91269447458413791409343288c4d04fb38a023ecaa54c8e90cf94dd63368596a3ef1c3467650ab884e47dc6c24c7389de056c9ba455b80d6156c08f884495cf00fc5734c3b80aa42aa492c25507851e0649287810e6530b636184df26e51ef63de819c96b330b463983d318752b9e292849a954f4a3c5ac8aa7040a2b9a955c5f325553fee03b8ffa8327513c0c952eb961e1cc457d4001899e147c36392eb0002126aa53c71b054a1cd29d8c6572762176aa52c475067d5286738827904da403a0f7c43d082a0d2c22e81ef1161527e10783b2a93b10f4332929ea137113484d549b81ce15dc91350ed87ae43b2856c66f089207f21bfc37f21594ba62068409078117de2fb93969cef0afc4774d49857e3522378c6f125d12706292803f13824d6a10cd0132052097c73b4045808a0862a4cd2ef0ec9525e32b85529aeb35d46375491a9222bcc2bc8afaa92315fc2be8cd885ff1afc17f51ada35a3a4c760825d1d4546b68d6827504d2428a8d6d0c104be44228b2c27b04ea42c21b2c06d235a0d948b247e9885a1fa2a47c64f0cf248a487153c3869a0f949e1548d928a3772a45c4530cea3e1c0fe81a50b4152261e7845ea8f711543ff46f78dee130aa36c73b1eb151a63a087950fdd519e20a926aa89320248665415a76e1e34a0a5443883e078aa13d42709be13648974f5f8cd23d7a0f0c64d03c14e7620c939c9b2711046c940b782aa02da51ec29514794ece20780310e5a100c16b5017887e4eca27dd01709f5216620e8858a87f020ca244e4188323902a19c4250fb14fae21181e49d7319dc75c539d88464faa892c2132739440e0d38176a1f3007400980dc9c8339040f242b1830e0ac275cca230426263a65fccbf2206099475c4cbf84f632fa755ceab21f209a489251cb89ca1842848c0e521213bce90894189cbf217c25d80b3085e0b5c20588309ca320c425d840b2395367e0728d9e9c2b020c26446bf803a004c06a412b8cca217442f91cd121e07d4095867e825f1afc7288e5f025e3bca091ce150246397c09e8f6ca8633ae42688ebaa84f44cc269913aa82f454c269915a944f289c2554eb188324a7a756ceb11d56134475654138d421322a06c42303c5501e21887ee871710141fe838aa7f71a0494d8464a7df1494788533184424cc2979c42925e54fae2138bb89fb73f6c0ee8f4c9d3339d481d826d204d28e60eb8a389acf359c74c53d388320792998c22505a544b6896833126614cb639680308b571b7499642b18b560ac274dd03d1d3516b62d68c8ea1fb42f4254922f0dba0e3a87dceaf04d243ea25cc4b90d5a1e6a750c6d10daa0e2a729c6410c7a332a69cc21115a534b68e78df0944f01646964839884620e2167c431290a1fba09fcd39144e0b3c09a813f1ca53a6e11d93d29a7343f469c4d679ace3a84133827d1d353a866b38ea104c63afa9f2c65b0a950d3e1a7835110914f4e7fe932d071d4f2e20c9494a793065485053c1952a259c55040cf819e00ba7c0c6db25310ac61a78f8083e3199415881f082473854091812b1cf94cc654a832b225938e671c90128b9b173499853af8426084456f53a395ee115c2fc81fca74323d42dc539d840e263236cc6d909510e4620283fd0721422e1f0908aa71f062c02d4e5182460474728538d811618e29c0cf692092047c7855343a6864e0478881191cf94e0608f81251ca14dd603c8ffaa6873db477981311cbd38567b38e152071428633282b103e5426e55a88049fff0d347ff4e91973e51d45694e8b8cc219f2726ce9121363a2c13082791c99426e748828104d63932745ce8b04da426a748ce912142097413a8e4ca143441c12f8ebe9d2342fc85082691d2134b6217805300ae34b287ed0fd1e2204bc73e50fd826e04f47284ea9881610041c84d39a07234e473a4e999d5243dc87e82811d313aa69a18eb104d63aa29a1c26d04d244a2980c34f26014c4e3c2942ea603061c0bb52df80f601f466b528f8422084ca334d53a40e354c20852878d5a1a843cd472b8442089c3954fc188363f046ee472b8d761aa43954bfd8f0a1cc45fe524d897a106c8fb52278cca10f48dec67f10d207d2896cb17065a2a72854cd7d03e9424622194a2a1170f645a04fcd87ae2c527e4c43f27910fbe332843d07dd3dde1c6876d191f328c6474f2991d21a02784c41708362aea747c6610bc1395e35c86af0f75381e91389749b2f007c009819283df110c0f74d938cd2066c0fb4d778d721a9c3d0473788ae1cda2a1c44b0a85) (q (ReplayFast.packedGroup 6 0x53fe52d86b50d4e122c32a868d0e924fbc1028543145d4fbe82c93ef20ed53f651782051c0953ee86e94bb145e08146de5181891a122c8c0919309a24692511c48d0916288aa5ec48f0916124403785cd2979276e35786a7091a122c38789daa9f3108c15181e4a9bf10b44048478931f537c4c74847866a211aa7bc6b50d4e123c24587570a9a0964a7ac65b0e9553ce19a82d692c3081c4b054f1805a1ae42258809085a4cf4a2792a706b253a2a77c76529db04147c354eb8b2a142aa74c6b5005211f4208833b052d2cae14b8b2aa93b190c20c949ca9cf190420d949c931f25bc105898ea9cb122c7799064a9c7081c4d3496184222582763c4d91d8d538625a8560a9bf08541068960a9bb4a6c23054db8ade19faa64d35f2957475ca644e4983ae3922511d4b11a6927b6a558a22936727b44b389b2a71719e49c5890e926f190c1088936a9b319c472b49978cc619944cb54d78cae176aa18c3e308f5505e225841094e31ad4357867508ae3e1c8eb81fd020a1d94538530b8c924c2a93dd14927be16f275fd431282e3afa19ec35906790dae93d836aa9ab202423f54d390124ab2a68c23b1c99533e8ef9494a99b4f743e64a5f8852297aa65c76515ed532635786b90f76531e22b9476a98b19d431c54bf88620e32a18d43109b2137c8a754bd8cb2176aa5bc4d31cfd4ffe3c28f5aa1870d2c1e987ad218542ce1ec824322193a5685990a504ca3a52911c70f1d5947d6247848b0e8e034491151f388ae349a7adc41b27fd3d4e21091f3276d3d0e8fa81e294fb46042928f5294bf0d341f1838c8ea3127c52f86b50d4e006c245802901ba1d444eb80c312ce3d0c7ad885f0a3e29f248ac56f12293bce24690731de613448434a7b893e29eaa43ce8504be40ca979d23b10b94b367188218a4cb26142bb8a6ca473084433d521d8a4a16dc0f34ef9821e3e1a731c655297534be08d81211cb50456731812d1df1017e90e811500be34ba910c117003600a406b820f145e418619a9220a077080c4d34fbb94b61cc44e84fb7869644827c2c44924c93ca61f492f2908f111c96640f9814624d442380f89d57116c8974db98b26165c32994ba9b33114ca3b4a718d5e1ae40d78f8494a71e14844497d88a607fa3e0c653290d197624687c0893f123432e849f0f831f044be8db9099e38124becd871e5238123e0c48b1b31127e32e848d091652dc779849f20ae416c26c8e790f821a0448791d321c6074c3e190448f83127c245848d20ae1974a5b8ef320b6136473c90590f8225f40ad90370916074c13e90448f83127c245848d20ae1974779905b09b239e43e981cf1f6e1f040e990448f830d6c35386b909160d9c3ce9060893f1974a5b8ef30f82134c26890751cfe074c825849f0166055c25d81cf10be219c7dd890f12b61a04871836712f9127e32e87c109a252dc77984d31cfe074c82587d3005a008c00d80291e2600fca5f903b039e07247dd8feb02d6127c487868112fa294c1ad92d91d5629c224fd4bd236e48e424f503b8cba52dc77987c109a23c4c2698e7f20ea1f4c35a86a702b640eca62829905461d2c83f54c58cba1f0426894b71de6134c73f907502a23dbc0ad903b0fa63c4ca5f803f0d6a1abc35386b9066620ec460849f121e1a04165449fa3a652f487186cb093d52fe35a86a70a3614943a4907e8f831974779848d20d2137c73d87c103a6411a3e0c65d091a3bcc83490730916276c3e986a7091e1ae4a5f879b0b9a1f043f99070a97f19742468ef320d21f0c83754b78cba52dca5cc48d091652e482b84d520b552e626784db20d152de779865c9e5312342459065099e41ca779c4cd0d5e1a9c3874b0189be2c02755c7d30d4e1ae43ce848f0916124432b85db0aa605e439694bf1469299e779896693f3087410f881a8cbb19744fc8a668b6716cc45549f993f23816a5c8dbd1b0e41f2526c45303f91a3e19c91888cbb27e43408a4d0d1e1974245890f10be474ca5e8a350976438c6c2817901661dec396814114ed293632e8a4d121e217c8e984bb0a4a3612526c9f90d011a3e4fc86810cba290448794bd0c1a293232ec9f9091641644fc868f14ce290432787d31d56381432e8589101e112c52d80c313a229b419d86630cfe243c8e988bb239227fa702c9f90d1e299c70284ba8cbb19744c24a0f8f0a523a32ec0b313f21a3c5338a0f017a1972507c9f90c9e1f4c35a86a70e5a36143a489590a7e23a433f865f0cca198c4b981d7132d19764fc868f14ce283c32e86570d02109c48791d326c629da32ec9f90d1e299c5078a410fa6183432e4a0f891e122c2a98a0f02f228d4702c85f14fb243c3404a0f941e29467948958941f109c245849121c64d8c3bd85db14991a3e5078eab09161a243478db512e5283e245905893f3290450789f90916294453e8a711b3341946da8d878d1a1a1c4b94a7d93f21824533c6b50d5e1a9c35c82ca94a31f4c35386b90b621e6c5284a6190c223dc2dd4a5189161e1483049f98c9e27e4702890f0c0e299a4fcc64f14a2243c4a189f914c12956214847c94a3217c8e9856b091629f2507ca410ad6193c2458d87141e29545288a61121e217c8e98a7d89763614059872d04b25302530c67d14ce198c2ff8a6094ab15ac30494c5149929465388a550cae52da507cd871482) (ReplayFast.packedGroup 6 0x1ad454687c11f76252c40483e70ea11f0600d8af70cea52aa3b4c66528e91d5e3c3948e8ea3006c225880329b21d3622587fe8d8f51cc9f546b98d8e270235ac01b2525150626a84e11d891246068854c891f43dc130912886eb0f9c8ff4249a2c245442689158832742dc07bd0f104ce429a016ced103263b72011c10512f9006e0168a8d0036008ca6040a58a42147c78a40238036008c01680a5151a15ac247848b01ee09242a680b301a2265c321867d121e217c0f2842313a1092632d8fba81ef006c016903b014b4994546402d8036008c35786a70c1e290438794b8805303dca5d40238036008c336802903ae361ca6440298ad600b4a5d86511b0e431401487c10cda1ae4052844b28aa200470e842b1526274452d8a77283627fa052ca2f040a269a016c6af0d4e1234245860f0e1e03dc7d840298d6a1a9c39687490ca600c4a5d40238036008c014802d1c921f8c8fa402d951a499475c94f1101230d2014ca8d0ad6123c24593e52981008e5468023101e1fe400d856b005a029401494f6814b5304546402d951a53042b5842b151a499419d80d108ee074c0b34023951a008c014d03b29c5008e54691f512c1006e3f0802d0492008c052837513421abc353848d091619b4248860f0e1e3ec400d86530d161d448c7917d09a2468200dc01b0052526c34980d50b1603721bac02304921f8400d848f091600a41ba8491297a035406e858b1e3d124632a8e6308061fb21bac0a5004609243f08a8d13a23eec24583750cb648848328ef3148102968fa8023849200b43f087f90fe21fdc011868d151a203c32c865b09220294538896e814b1a04487891910be22e4052854128fe259c53889768a83106487691d7136d124654689a10d0224344878919239a217c45c80a506ea272c4c48419237e43b40c18683292a26dc4d98195079a1c921bac681121e217c4b38a5a814b26f44b38a148047008c00d80291c9225cc049837501ba1d440528807151a2684517949d134d0dd6724848f091648842a586911342276c52042498fc21cb43ab82490fee00c44b942498fc21ad4353874b0eae39240168249151a0dd42488eb920f9124649589a129ca29021bac02d0fc21ad4353874b0eae1d347248249151a008c014898f1b9641f44b9854126ea3c6c282810d1d0a3dd408c898484931cb40188e6283271344775402d8fc21ad4353849114da00b412481930e9610b43f58d77085a112c4a593a506ea30d4a7441938492064c546802d207629b4a288fba84931f8412487578d6a1a9ca7a874c849318ac0168a6d0922112c124842d12964e943f494e906ea35da124c193151a46040164193805a29b43f08193292e1ad43368db883271ad435793a50ec900b653684910fc2064c9e887e1092229b40c9844b0d5e1a9c00d8a8d2926271412488010c4a19c490e93850c2253dc01690b90a0a537c3b494d0849329b43f0849103261d5c3fd89d6805b10b4225802d0d720f9c1f4847d068235dc1ac82490fd5275e54694930d6a1a9c846874d0cb6372c4b949c594da1ae44664757951a1f842488a6d032610b42258757169625823abca6d0fc212440c9872d085a4a2c546875709161a04487885f13ae27142ca8a7c93af51fc4b3897683271d5c0c994bd151a29ec340890f10be261424f89d6a97b1ad4353874b0cda526c329868b0ea241daa4dc6b50d4e1d2c247848b2979064e35a86a70e961d5c225802d0036123c245819329262a34336949b297b25cc2a987510125526e35a86a70e961d5c329868b0ea23d3c7eec1dd1fb9525e35a86a70e96194c34587512355275e34d89d689231244536c80b10122a345369181a0763eee54994e3093d29b63f08a8d14da2614a3889d08ea33eec549449189221d4461a94bc8ea31f8435a86a70e9646043ab94970ea2182c5464751a9261d42a4bc48f0916525aa49c6b9119a25828c0c7e10d4e1abc81d94930ca2195c54687510c1a1c3c7d8858f2301524e24886b51b731abc4b9876508064cf2248c7e10d6a1abc35386b90916124431286310cea1fdc3368765151a18346dc874b270a0ce4a0e847f0f3a07442ed5385891e122c3ab89610aa648726dcc6b50d4e123c24594f128a21d5c6dc9492a443006c247848b0052152c2a9858901a9487635a86a70e9a51443a851f58cea532281dc6b50d5e53ba70ec605254e4d226cec43b08c525be108821312dd288e215833527091f8635a86af14462a3432187e1130a084424f8a9308661d9453686632472243c42f88d91b3a196c2598e491012269ca4d8a2e9b3b0a344c2801b0052035c52d80bd07662ac420c872d29e628ba3f0ca23151a190c3aa86b50d5e122c3b28d9d29da538c24f868120fa41646de8a93121e1fdc40491f510be25cca5e8a2f14b61f843f18a77083241e490e90769b3b2a345368663066e190ca7694e3093e1a04549890d121e47d491d885f14b6163c28785050ace03840ae80b303ca106470e8a2e94471ad435787651b3a4bbc19b89a7207648842c6868b029a055c52094bb145e08145115221a5de269c910862b29f5488697789a71b0e4cd4a7e503b8cda008c04589730ca61a2ca7f4d9d94da008c0148985207639240868d9ca077261435a86a70036122c01486530caa1a2c06b8a5b0e9248849f74d9d9c9252ec4d3903b1b39))) (q (ReplayFast.packedGroup 6 0x10649268fb514e61dec93b818f10f126c622b86b10d764bbc66b935113621eec1db833f206921e6113822110f14e062ce8e049ce71dec4598e73071d4cb632387852919335e35b86b125de532a395c223044e08841f28cd707fa0e240c7872aa647190410692f588360f74a6788baa5ab48a474552a38cc64a72944c6411bb947e6190845c9f6b3ed42304e3d833638f275ac6650c86118472088b1116e02cc8e688e903ea19fc070856b02c13a5e320867c9d2b088c1128453254538669ee87ca94af28ac8fc8980936327a44e6832114551b1e332820b1b3d022e225808a8543081c8a440dd9362273204cc2070d8d022e1508019004e00841128227085a104404580dd2512088c1108099006210b4315872d0fde0084045863702ae4cdc9f242a1a4ca074c15049b1951e1cc452b42a19d6a4b5497a84291d2a088c11089b11c320a8474b8265214d4bd623e92d5844a089c96a84110442088c04c52d588e249961108223091e498635886a90e213ad6018920724c210a493b8e958d521aec3ce822304423a5493290ff04be3ad2951c105062149860e992608327088c1108192a4c3088c110848f0d621aa4930528b8e223cca944c0190042009c06a808aa4f70894113842b26624cb4208527793fa1e1c54751258e8e10cc99850e7a24a439a932c27104b63a92087c66f0042009c9d381fd08a6043a808c6b70d62200480887fc9c63045c718820f131939c6a508e71205a097c80d51f9865e2732697c203134504566978114a13b53b43b280de93ab27544c05027817a2ac2808c4550ec93be635b80270d0a503a73ac019004e0354259909c9c630814101896c93bf00840138ef893ab039407389de936326c43c389d4821b2734718810d022e006401380d5044608847828f0704ba3c2a718c10d022e40446aa832d1c6239d41a35011822e006401380d49b4f0a9415190108a67369c1528092843300840459206821b04344e6832d043238c429942199afe086408b83e7068d39d6222846f240d38c611190270442404412f81d31ce914ce1118221202640a412d9034821b088c11383cd0a66045c00c80210442088c718809f0166009c8fc81170032008411082231c62027c013825d04ee40b4283902b023e04347b251f9a01e09ac80d850700da04348fc42198166045c1118019004208840138e390432027c283810d2701497653e9276a4932bcc923c57f0ae62c0a910c57717a148769758ab88b0b23a44504317862e1614188521b8aee2dca8fac145109a19fa8f9c56f1605476e0cd83d30f5a11048ed4d7d9afa07ca7ddc01d00263eea8e0c34d07ca0e328c0c20f0c9a02f472051658f9e191c4544d79887a0ca46bc8d9ea257114c90d45758cce15d487bc4b50ad10a5614a946ca1630ca472141f988a604140fc509b8cea47ca81dd1cf249d403624a90649f9f0c8495b4fbb8cde2ad408081fa9e3f4edc91492949deb21340a24ef39bda2002772c6611b713b163da87b10d793ae620d93f708c537d620c80bb1bea4faa4d0c28d13413ace1468997066e2686188920513420b4274cc66d1016112c4004e878e5a06ea739c17910be28d2731c8071caf10c43f54e498cda19544008ded10053816324818324f5025604d8095005d37ce1c788ef028134fe1978d3f28d537b637d87ed0e4228ba6ebc07f24b1370683d8f73024a3a0a6dcc63d0cf913e651a84f90975361e329858b0d2535de0d381b1019d359637f82fd1192094a6a9cfff0f75336629792d48037006c84d4c4f8036522a167c01b059d2f5e00d8dec9697006c6a94aef80362f5a0dbc01b036d2ad600d8dd69527006c57745a180361682546c01b1ac90ad600d82b494fb006c55a44fb803613ea2c2c01b0b0929ee00d924694ef006ca424a7180365022536c01b27cd296e00d925c948b006c97a4a4180364a8a517c01b25111af600d86bc805f006c0174a15a0d241bc3e1904680ab015477a49ff8b3a276e323941493af013425542bb85760f1412849d1866e027a4e5cc7117361cc462b49c59f9e313c62949c18aee4702095c43d0832083c32181e510be04ac6e0404f80361134146834d061a366c0ed93b3009e00bc96f9248937b112c80649a7881610041c449938146264a067c01b0192033a4d0c01b0db61612024c01b0092022a4c2c76d1dc91f06a598cd88af315e42b78cde89173a642458e7f04ca40b2245c27f04ce39ca1edc3db0656119200dc7c1134e261421e801b091610644c7c3e108c1122e2458a8d0cca006c45b88e912711ad61f086af8662119232ec32f1be1122e307801b0cba122a353c8b900531064876401b937a1ad435786a70e1e1f0400d80291f611ad635a89a08037181400d898e937b1ad430789a18f8226824dbc10528f9236e47b88da931f19b44c749b3887a26724cbc28d066e0c5a24fc4532645123633687fc8917127c7028a450ad64312014c48d09161a443468028931f200c3fe84511cad26262288802930b1ad4517497d8cea25824aec44512b925de1f1926e92e7111c19a921492df40c484782eb1ee52586404929092bb0f8c392492b925642c4860827b1d2524ae4958ec104e244aa495d16504de3aca3ffc6d704be09e488f47fba90e40923f0cdf3121d1d4614082771d2d123e4ae848f04de09cc12d9106891f123c12e8e868d6b) (q (ReplayFast.packedGroup 6 0x3fb40308119204601548dd807d21263704365808f105a48c424d851f0a4206740938f18823320fc83d80890df2371c13a905304e2410486a8f730232094c1d783ab212e529445f88328bb3073c74140a18142424a251c55910890466092803520c6137417e908f0aba04646f1819c8233147c8368fa6806b00d42ec8119094613fc74144a3806a128c2ecd0df2109128e251803504f2174c25890228947046401a84a304f2408c61d828120a50e1612f9022857b09fc4a99040823300d42ec90930f86414c0e88035a6f6421434f9041006a414c08c828104ee09ac74190232062013499b86e121d608ec11e8077057a27449e18c5e823300d4829937b210a13fc1be40358d3e41049bd90851f7a371c3c0903103a63a0c42b80352046016437090c724823d84519823b20e201f478c82b309b23dcc6b281190709215e0e98e8326f609e48424781a6f6421413681d31d051d6699f90308d3f4dec842869f0dcf09f404f469f9d064dec24bc27f21090e1651b908e813f074c829400d809a027a002c0051f7a00348499253262a0e141bc9053179e0df61408e82801b010c37386c309061e143be87870d3e00340c24005a3764afc849837d0f86414a000c51f0e361b9c26d86c3090615643ac800110ae259424b88cb000a010c81187811f7a46ec84947598ab21c6c45e892d0eb11b069d4908f20a609dc811804b0eba067427f850520c641ec28f87c3212646ec7e2838506f23ef45e780430532215c91686c0986b004c92c49458c821e1c4a288ba8a7312b425785390a5a4b5a604c42b267907660ec8a71276527b64f6806c971b11341468311049610cc5c68a7103b2490a5c6c433089a0a349d992711d652e2620c929c962319f46ae890e96030f744c649df882a277a43cc57710f11f062208e3c8af315e43e04a8383064c2a52bc043284d1b0636083b0944f136c5804977888a25da512c4312969286632d9468808b1b340224a0d8832527a503c73f150513be277901893ef075c5c6435d88460d724f2c43f181117ae33385ea93bf10e463d49d58db2289a1a7c40d069d271e106922687df08341f749bf8cce368a4ddc43f1b4126d633a93a2870310cc1c046e38e2e1b8a4d8c67124fe0a54762499f8ce22646216844b12c3202477989608cbb10f432e498da9ba19f2301c8071c91089e2198747277107be30189cd131a28ac18e85ed0e5608140f781d7134507be112822703de4cea301c9cd0c062636215831d266225ee396803112df089411394168c07180c515832513d1220632791d10975180e30189cd12de28aa301c9cd0662260420c831d1d2a268c18e8221044a088c113843d08aa29a4188866b01c207d48e689b111622a3c230843304c609bc6e784108bdb084c54441ef8d621aa40f781938e22088c0c9825b220209848a3425b84b609cc88f41ef92da1ac435482230442115c40390e72515022e93d808a82171adc358909c804300844c0405fa3fa40c2010c02112da2204112810b03de114c11381d7082210cc08681170032009c06a8413131a017c11186430c0617b478381e510be22cc487846508c627041cb8a068bdb190c05d85ed138e488421c8663253d07be4bd898d03de04ac4d141ef92f6263408b896d0042220402f8225044202cc05e80bb130e07bc4c84987883210f4332949d08c6047c588497b92da28aa085c96d145627a421d898d12f600844b68881022e017c4f4810b0c8608941108ba91ce637d44c880b303df261c21981ee8217045c6c48225044e19940728d791ade3d9c7ba84130822042c1a1498d80421ac435d86a90d6e0b2a440c881022e0854a32497b822e277a4b7c447066a49ea4b6c44b101210b461a920692bf15dc7214879864603a449b47f5a8fe2732301c9bb28e228622f6c0bb136910de4ea89a28433107c1d9410f8cda200a06bc3e11071017e00c8027063a1fd452b912501ad00869e8866d100e404408786b10d7638c40108433021a18143dd402180be19b44039011218a10dc32a86b10d52006435d87ed0fd652b485c87a1004217f49ed405f8cda201c80890c5022e10dc08786550d62006411286bb08621fb4a5690b928aa38c401084091aa6180c2f692170b2500863368021022e1adc3588019044a089c20882191006017c6da8d550eca2e2498d8d2913a226fa3fac22504420c743fa8a5708660b423fac225044210b4168808a821f431408b810f0d224d7c2fa8878886f045c4038e7483df1d1c16c410b886e1fe4236831d12be088c010802708aa1fd4228810b134625b451289e5141a25ec4b780e507ae01046b88f6513ee0e7c0f7496d930225b4a4e8a2a92db15dc534495f92da26344af8215133d25b67da820d041625b27daca25041225ea739c41908c622c445991cd10be07943098643133e27946cf897a886f115c19b846d086e0c7473990e71456106423188b1239a27a44d1924f14d139ce4038cd78e5628aa5dac47520651cae302872a94ff193c20c84631ce63f02395c72b041e08144d186b10d764ed43dd8cd7130129ce8cb9185099e468a395c72b151d26c620c886b239a2ed4458831d08c521e635886bb276a1eec9af472b90f20f84327841908b229fc4e68d3f130226c44d1843d0cd235f47da8195033649dc3958a1090f30f8443c843d0872268c9da8a1090f3) (ReplayFast.packedGroup 6 0x154406e41299f520a947c5411f823e00aa08cc01902aa053c01581191df6354408fc47308da481a08cc6b70d62006401583390eca27a419d89cd0d52038c3a5815b029e05540858a6901e615744d18f5d1ad6112423992068217088c110806d02160a9477b8f5105d63cb2085d1a722320bac7cf40e392da00ae01586a90d761ac435b81190596042c071411994d2042c515831d0252046421e8f871345046632184192545042e51585ed023200ae51586b70d621aa435d802b0e560b2a015c02b145619dc106810b134500ae08f802b145504c681d926c825300641118221029e04a2071c8070e22038a094d2611ce1047e35886a90e22203c071402b803200ac35d872b100e1954862860b1b9618142d78ef88233006440390c502b60312085c019101e042a052c0a51e19043e9f780a529850436111822124c213aa071c223044202da062c6b10d5208841118711013d02de81280a1a10e0984819409f8ffe1b5c853826d21e1021e315920680bf19044e0402787c24ffa010c42f1ffd00664c080190042083c51540218032260435d8211151234bc33790ad23ae06bc9a48e988033008454784270042027c5448cd71302008435480190d76009c02f8429085649dc3ce80d5139a02ec78b405f80421adc35886a90d7625bc0eb840901420cd4043843700bd028635b86a900320884013874b01aa27342998d54813f027c5158021151e260418e82250442028405b833513d20314059897b05b1031625d88631096257c53440b79302006401380d5139a02ec6aa920708da3c6a050c09f1456008454787cf13021adc354822300320884013846f085210ac4fe874b01aa04344e687f5142202ec42e834b1e2a3c147858f0705360e5c452409f80422a3c3208981063a027c23188b711d22704534409f88b219dc21d843d13d237a44d1406188aa043a02fcd6f240d01761ee8f5a80ab196c3f74047a7da516c3fe403d845e2f5a01ac16b00ce2042019c067014624ea000c03520c600f48428001099a134426d84df20e241ec741803320824cfc639805e806700f4842803520c6000426f86e71d0500763758970800b14fc66c40018002067400e80051d05007600e9031007a42146e3827f050209e4820905300aa408a002c03d210a0174000819d003a40c403b8033000a423c01e90851b8e1d7409386db00963e048208f19047a24f409c82b904fa1c14829907116e223243af8c5f06163dca00ec03d210a09b413082671d06408c3ae9040800b00f4842800520820074818826d04c23a0c3ae9022803b0014820803d210a371c02380552752408c13c8e82800b00f48428dc704fe099c139827d1d0640c48119053009604e412b4001807a421401a9063000a410413f826704e609f474190312046414c0008f1909da1ae47b98071211d00060198dc70592095c847800109e641c2000c0330002141483d4001807a421401a800120c5001601e9085000a40c4136826b013e3a0a002c033006a418c01e9085000a408c13c8e83275213cc282908f20e2000483d40058066011c01a9063007a42143618dc7003a254c847871b1ec2014478c8ae70a4a230446188c5124e214c1d8873305320012023c03d210a414c360837c803b00f4842803520c6371c00e801300fa01dc0428f731d0641c41409053218e018415f82b31e3235940238ae680c3431c11b823b06e61a84351925b04a60a5c46440558db60b040718239002a004c1bd8373033e496c355829711920942019c0551d0600d48318061246202848498033033a2b9c78c803d210a0a0413c905306fe408a019c0a1212600f4842803520c60154741803900c248c4019851b185a16c40319096814300f4842803520c6018491887c3128e414c0e88fbc80c71f7c094406180aa3a0c01e9085006a418c6e388cb00c24104140826d04f21c2c829903120464cfc83889710142423c15e8063003a004c9f690c722d62322050cdc724fa15647b9907b05f6054c03e85471ec1018e01e908505fa09b4818406180aa3a0c01e849680ab00f4842805500bb408c13b809e80ab01748388055206200f484280610dce4102030cffb009600d483180b71242056c78c8f730ab641ea02ec75900ab00f4842826b013d011e80a908e807b00f49b38e82807b00f48188385007a40c436a891d20e2011c1329040808f1b5401e903100c600d48318d49107e3c6483d81310baa128c847403d907e41ec01e8055008e414c7418275216a408a02ad07b1d0604f46e090d52081011e01e8e8321c23fb4030803520c6137402a8fbd0086023c4169231128e028201ec03520c601547de80431b8e3df403b902324ea0b740238f1902323dcc051839320f6148408f829f20824ea4847803d018a0a940ce89c3099a13d44c99070807b1484366883d107624a446094a7007a01740ce429f84de027a08cc0471e3200d48318dc71efa408c36680770df201547de90d500e24104847811920f6141c954819d0a4a4d6c49488c523aa295c8494119853e00d4831813709960eaa023c077008e0ebc08c81490a123c821d7c507063104667b9807720f604641d5c4c720e104660e98dc71efa408c02a8fbd0df2414c08c850923aa424a08cc03520c6133c4a388bd04de4ac4820927d2752423a02ac5d9107e41ec01a90631b8e022401c84dd038a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc4487891910be23d445c81e302f217642d0883b144229bc2e490ed0b720f34505877b0995168643384c70c861b9c1f886650cfa243c42f81e302f20fdc8508195123222e447a890d11f6122424286a91d1e1e942d08a1d141217249358451079a1c944f945a190ce131c32184830912168441985b9140a27ac3bd8431238117662638665117a219c32186e7101207b626388670c8607b424285d9239638ca45eca81117a131c33288670c861aa474586e712320fdc1f888b9117e263c50248bf917a131c43386430dce0fdc1f88e8b123222e451288bf24d628b245fc3f107ee219c4c789ea917b131c43386430dce22ae32c848310121fd42e88e2890cf131c10389a5098e084c516853ba98e2a049a98195098e198429d8a910396252a42bc659023e1f9a422d245250220f603f93aa907729bc4fa88338912180a406c3cb06aa08923ffc6590fd61f9c1ff87410e76088416592f904491fd6216943a8f031064102819b0cd235f23afc4510f6620123acc205087a39022cfc5a90b3d1cae102924e8a77193c3e7853a8e43203c01b471b882a43b215cc7f10571125e3c384968e17199433189948e0b0f3c24b46e78912121c33289308dc3244c34046d78cc62452366d41906424c62360c10101fa00ba354c489090a1aa235ec3e712951aee11d93528b43198424184890c7a36e42d085c9121e1efc9d045c98912121c33e85c9121a0fc445546b78c824b5445d45d9890612242438e29126117262448487131a0fdc49843738cb20dca2ddc07928264b122d0c489090a3a3c9158ee4898f07b454542c784860e9a0f6c2c70b7607b432484830912168426345bb8b9207b4302818328aa27d2263c4c7058e18142e492930eaa17644728a65090a121c2b2866b01c23e1c4cd44c7858e18142e493d1150a4a4c3aa85d903da1224242848722ca23942b08a64858f0b1c33481ed0c9217242418489090a4f4474c87a50bc2131c47e87cf11ea16eca2a818314010b1e2ec85c90d6e172447880e103da12142ec8487215a065416386490906122474c87a50bce23f447a85bb030651544f846b7a5263a643aa87a50d7626522ecc5c90ad6176431d90dc8bb3181430785d9147e17249e88e9914861e943e786b7098d17662b585c921ba194c32a85c90bb229ac333856d14ba3a643e787a5098d17663028a4f0ada29920f6c1ed145a182c2ec46bb8912121424386670ac251e42f044c78912121426345d9a7a23a643d285d9089651544f98a790f9e18145378489090a1d4c3c386bb133219a426346bb8c1e19b424286b9276a28246fd83d322bd10de21b8a490fcd17260f68a2c8a77122424285c88a0f1e2c28341ed8a7607b452c46b99f0e46c44da453b8a76120c86288070966162c4e789830176083c78d853d20c91ade3338a3a8d631e6484f46a98336286c94685e28b8b014c08945298f4a1782263c4c7235107b629d90c50ad619343028a810b8a120c2448485090e1aa4509813d102e273c3d280c30a52235c47088fb10ce179c2f093d3032a07b49a989a48d53183c3028a810a36182c53a8387134a1a7e10287c08b8b201c29dc60b0a75149e29388db0b710e1e40390c501be4d7c37d859329321c8406f87270d66115c9a9935f0cde075c32a83870fce47c42fa85c50b5d188e22a82a48a7714ec54846038f16381229dc53b14e917b61a683e50fa11766327864914f1172626388fd0bc51706965822c8b7f23cc2dc45a191ea16ea2aec7852595156e406842d089242b40e5847a80330cdc00c45598c4614a22a3c41b292914fe4558cf48a77120c24487850c8e4b2c25e453388a20a92284c42925cd141e2df86150b81141628280e901ca2dca282cc1901ce2cc218dc45507fe10041e587f1063513d6331898c8403088c10044eda2d23bac134911e89d713ac8c384d3233513ae26f84d922f1132e1a694be85db10fc121832705d9131e24384891151128e822904b09a2411a24bc41b14c63772052c10f014911ae32a84370fda1f9c1fe84310dba4c0c90044378a761b621d8c7d306b61e1c3a99050875f10ec194929e8757203c83e437b889610b432d837a872f055414980b0870b0a3418d437f88aa0cdc90a437d820a0c5200cc0191719076600c81d886f700644b0437380322642185c019133d0bae00c89b0859f00647dd42cb8032497204ac01901290b2600c8d76857b006476242b9803237b2152c0190c05013e00c804e819f0064067401b8032006a14fc019189d097e00c82ce84af00642e4425380322bba0dbc019036d08ee00c8ab4844b0064549422380321682110c01914f907be00c89f6833f006453d419d803229da0c9c01914e104f600c8a6c8273006452d41298032247a08fc0191481046600c8a2e8117006435e402f805e0066045801924c9022e930822104460064045811f03a63802045ca2b02320064235808a823f0cac0f7411980321ac43548192821b190433185732715042e2c4816681c7162c86240dd829e3e1a062d3bd010f021c88d825f1dcd021e13c82611d4500ae21887a080330064015810d023d00ae0628019803200ac19d86a90d6e038c3a589cd067227a453486b10eca08840ad814f02aa042c08c8087025215748dc82a521e9021e00c815502b600ac19d86a90d6e038c3a5847308da047c04386370062) (q (ReplayFast.packedGroup 6 0x190c1d7412783424c9c008405f8e861cf404540059a462c2c002805f026d035606a8bdc80bf017c002831d277e049a196c34b07a6234202fcb0b000a017c09bc32d17b9017e68f8127000a2c2c1de83b50422247c215831d00be04dc4408c6a876b247c223842b063a3c0423b81d7051a0c7433a93531ada10441da81a523b20d6435287110422122a1decb0b000a0c9c61243b190d64734458812b883646dca4a411d96fa0474095434f877a1dd43814127800a2c2c1988cce81ab0cbc667405d883e079201ac987025500964738a0c800b348c46b803500ba111c0028b0b1262247401291c90c16035449040258c162c2c0128b7d18d63454093820307be23441f3834b1939049e5be8c6b04060ec2012c447161610a41f4944f069e02cc012877b21c6256441384bb01ab080c5be40258ca62c2c7e180d5004a076c14985151a6e16bc09386890a9639dc1c781790a5e484439146898ca61a2431c41278e5a049c6c2838f12b205e4413852e869f0d3c3bd928521c62564413852f02f21a4412c88ef114f1b749f4434f869e1c8c4ac88270a5e05e41c788ef0d220962391d3571a290d3e329872d114e36144ac8827069e14bc0bc838f11de3fcc391854c8a5f109c327852e869f194c344834e8a5f28d40f382030a5d24c646b8b0b123a33ec5be8bdd0406299a48ec03500ba288c00248d7806a001402e866f088e202c0a2d1e11bf611fa02ec035000a01740a2452f81762c7a0a2cb0b1016515408888bd0c160514297405d806a0174002452f8ea63eaa02ec4490cde4a4c92f8e98806b001401a8b0b00ba333c20d820f16fa10f446b405da76a333c02e8439193901769da829f0a5e083c95784550cda106c23188b310be12ec059864f1d721cb49da860b0d2237ec02e825900b229fa297cc9d0872182c107864f17523f043c28cf280bb05147ad805d07ae30ca1a7c52f069d00d65858ccf0836309421d864f041e37d42318eb9123a2f7445888b30e5a473442f88c527a602cc01a49218ea6051481f4005800a347a0a2c7870f0a3192002c14508b200141088b0a828b24840a28b0b041e2c2c020933918d12486490814516160854498492192422c2c0a28215101e4aba498cb7d2582539a496c6631a19248649081451616083c5858c230876193c020805d18d124a6252825890cf10ec4334921828a2c2c10a880f068a410a48ed33918d520ee4708358828b00145858211199900160a28ccf1a3e2c2c00292c10c822c2c48e8d0d0cc62704a38890f084e217c8e987d90fb6168445d84bb146a1dec396883b173202cc0bc83e91be51c2e332870a800b2c2c2158335000a017c2bf8b7d19d2199421385a10c1a345202fc64121b6243c02f867f0cca2dba48fc3351e51001619a828d0856111c58581d71e024cd48e492c1082240e414f8d6d0b2a005c0698d5906b241843bb8004923b1d3c2ca907719f61cc45ee4869938221a47f2482990be3942354c955069651020a2c829199e051468f86a91615207623a881d176922f645e8b2d01d22dba48acd9f120b4dbca3f48f185023a9a0a2cd1f089219d47c38d271b06005405780ad11e210ac0a282d105ae47249ea414583ae11247c386751a4e02b46c180af11e210ac2089353034a03846bf8933028a0fa423a937926bd23c63208b0b1a1a198c4e0890f23a6109c6c285a10e5a128441d414596164b040a280890dc34b344788e4a828b051442586e0917f10942d048299616347c6128cfb0c8215f445f8b7d0d8f199441486c6917f2c2c68f857d017a36b445f43b187be0ec2478c6d50939238635686b32995236e21e8b7c91af118c45891cd11891c0621e8700918b34345c58b7c806b10bc1a282d7051e426a004c009006900ce004803289f3002427c481f8012207a40cc0091031004600480109023002440848c1801224123d3c0090f4d204e0048812814b02949f748bfa38612ea455c495115522f607280e7182922ae348906490cf10e45f743af9a1a309433183ae90b73434a388bdc908b0d2c7e4483b97aa51c468248339a6e354a3d7c57d19f51c2e3318b6e8e0310e45a446e78256261c08ec11d026e271a354cb7d184a190484846a788ae075c216897d10122334184938726bd1a761a6936880bb1e1c02e4251a89a09440408a9e8d33114c89581fd034a088a2ecc433054917268e6872a8b434d8c9148db88a77243474b44e587ae2632263c43d064234b439544898c9e21744a794f91b09121e25381408907226444384390905121637d939e89070c941218dfe87ef4314307858b070d003e38088448013003c004867510ce131c3218a6b0cc617241eb91d71425003e0078a2c873f03849254009801226920f6c6a71231003e00488670896003c29d89a9101207b43388373133220cca27898a83db003c004853b1352202443384c70c861224243899b0cc224c445581ec801f219c26386430912121c3e789310cc2198c007887114c9003e26386430912121c3e788670e1624c2004c00910ce131c32186e70f9e2a42004c00910ce131c32183f70dcd00262d084c710ce190c24184850dce42846db8dbb0be2139443385dd1b9212146dd800f001217640d0839f267e36aa2ecc48510ce36ec34e869910b624fc3d78395073e4e4c6d545a1898e199443386430906122445e86e70cfa) (ReplayFast.packedGroup 6 0x2d4a0dcc57f195d050e07380e9164d043e0dc884b05ee152c0a1884b03720eac6e5810f0fba0286546851b051a10bc118874505a625ec16c80cb204a13346e585dd06020bf45a59033098241cc37888cb2462259483280a11f661fea4bdc42f23d106e642583ab0cee203c4e78677075610bc42581b9101e050c4b08455051a190c2a585950a5e36f433f933b1ffe243c48c885f117225c40dd897b0c0e1b9c82c93d3237e02cc2db82d906f241e24b8c6710e7a1d0c54682bd24fd06e61d5884b037208bc2178455051a075c69b93530cee3e1c40785f515ee0894181874305a524f631389e09097152c0a186430756531c4b0867d123222e42f6802912791f7633b924925c5043e0a186430756152c33b86010c0e25c42cc94910dce1a0482c85ed121e246442f88b912f646fc9e985b7016641e4031810f15f51b9e25486dd13a91ac63f887dc8287050c1d589eb0d62152c2ff898a828727440a1854b0c861b9c1d589eb24361a0448791d3139e212a4f5c1430a96190c3738419075627ac487891910be22e450690ed0bda2d0a4f5c6430dce2dac2be868093d32db425e8b7493a3152c32186e70286235c20c83ab13a2272423184390bda2c924e8c1430a96190c37388b711d2486c340484b96ee12f45c24143909615dc321854b1382243c42f91bf27a602cc4e883ab02f219dc14681d7085e3e1c4af80e10212041c01e82d1063a0c0c06f8143101d27462a584190c86212c4e0891911722724a4190ed17e5212e33b89d108320eac2a5884b29061dc4340890f1232217c45c8a0d21da320a4e8c4190a96520c4e88919117227a423083d7192127a621c843b17d527462a586810c0e261a425c453051a075c2178f8712be366c0848107044600f406982d105b20c0c3a386948287246445c8913109610bc2328143079a02cc70149cfa13e1e5c3c889c2939b196c12f47dd940e0af22d9c85f121e36e21f8c63d2292217c487867d0f16186470241e18c86198c1d980bd0a1e07841f885b30fb927261948d9c938f15dc63049c3844a0baa1d5c607075526a652893568757152c1d5864313522b7c5628ae30ae6198c33f890f10be45243008ae493530eac92489a8906f204441b49a98a9626a44dac6430cca10f420c89b187c226324d4c3ab0c86152c4d489b112c219fc487885f2292180455249b193520eac300854b0d02243c48c885f11724524a41897a9353152c1d58a990d02246445c802929062b0a4d2c5d128c50eae30094c70a960eac2bb857f1952336c5af863d0dcd268e32186e68757152ca6383ab13461a04487885f188e452466449a38c861b9c33b859708661a04487885f141a4f4c05989a30e8e096487589c893472da48a48b36875719dc2a583aa933f1344839499b81ca2fe24ccd2f7132b034c3b74993894e034c12c49918c664f924c7c5f11239262e4c386770757165c1d549878aee491c66f4983a0ce41d426884d920b2013473e4981809a4a824b8c67712e125ee572802915b125c6a488e3e92df25bc4b884d1296d25c683484df1cf525be82b905b09b239e23b7c76f019600ba4b6d0eb28060b624b0c6650cc62a8a4afc28d26ed251e21e9466927f3af48828265224d24f656b8ad3157a2a6c07983ee92772c142b78afc92631a8435286a306b24aca490c6652379247657b91b1275523c654684fa91cf14147b647278e4e02bc28c48d786522cc2468c399100523363328b66918b198c2d047af80e21eba45ed31718921e14620488187c20c94232485b95f215bc57f484d954a2a7425e8aaa8f5f0d341e5473f8e8a1cfc045476f8ede00ba3d0c6410c7a2c223bac8f109d916f63c285bc8ee315dc2be8cf089d751845138ec722dd08062298200828f1a044268146805b13ac016476f948a4d2a2c0d33f23624852198c3310b0106a60d981a88e6f0d4c99d44f5887213d20dcc67308a607fc0fe81b904451c8e2bb857d1965152e103854a8e070f647e4454b8422152a36fd3ed28b626f2344c51d241d152ea638aa8835306a4017452fa3e62bea1deca4508210ed6331856f25290d86331856f1e3d03561c38035266a0ed433b83871616001425980d50b2a0d821dac38726be037c37d80350892075c002842d1afe2334a2b92630eea1dbc3f44387806a20240024361961622f40888fa081ab1ebc68f4035870e00d45858ccf04122df201acb0b070e083c5858035000a0d8430780d5276a32b440390c526be037c7c393530d72182c69986fb24d20724235922286c300d400283bd06c10e1e01a800516160e1c66783b516fa10f446291cd116210641de80d508c50ef640384b2876b333c1c38005006a1954585880707021cdc06a8bdd082610c463583b50c1634521dac3dd0d36234442f83f31ac10ebe3c587cc870f00d40028b0b199e33ec686850f0ae202f4506864d10c6217c42588dd116642c42958c250e5a195433688070c464f1c3f3843108661d8c3b08c6b17ba047c1ee87151a2a0fcc46843618c1e0e1a0d0c24d056904de2bb8680823b21fc20a843b050e0d849a740359a3e2c2c1088b0b026e333c01a81a110b500d63218b7d023a00d20d0c28d000a10cc32184551616075c2088d0d1382243c42f8a0d19f61d1c84f87710c860a349e980b305b21b7c1bc88770f421834a31413796164b045858ccf0832))) (q (ReplayFast.packedGroup 6 0x4d4c6bf80e1032a32841eb8419090622c419292b686ff07a41028ae6846710cc535401988aa0cdc14684330032040c0ec873724e208cc126876306fd131e26394ed17022f841028ade898f309c6888be1098e2e0433a8f8726a6475c070819519420f5c2418a8e830f061c0c5802e95df349419b83e125ea151c2178c6e82573444692864d249e4734458886b23a64d6409893cb02561cb418e83cd1cbe31ba478c43d083211843c088b31a3e217c4788c6f2292180468c4ae7970210f46888419184e493c8e688b1064a0f8422e4adf887a035a566cbf10f022cba561c38f0fbe27623c0c3d70f011b46a4a846108762cba301ce470da21c4210fc59d0c0500460088184843b087410f88a4957b1c5c01645bd8b3a16f229fc59d0a7d2ad6117802e95270cac1f0845e9523199ca2e4a8f9162232a152c43105492a2e333850f0ada53822a3d2f10a8d2a0654084c283834a5c6fe81c112c92a2619b9204950b19349e942d989620b62368c4330e861b443f74a819bae2a0239bc28d089a1cda540c6fd267e0c52529c75314a513e60b584f8913f227c1774a7f887227ca4a2c7ad128929f632093588b8f11043d685c694f72b5405d8ba094f30a4c0174a77a39e29d620b843b23f129c62828ac094df0c7c6634a6d91ce2c82191c323295d29ae1698acd0fdd297632c872d0fbe29749fa4a39885e28e2534c3990eca1bfc4bb4a658cea115c6a64a638ade343252ec4930bb50ace15989a694b7498c57b454b9ace391c2a545f18ade17c20dbc42f14720a3c228834d03ae3764118822f044206dc57b87af275529661498a3a94af102c200838c94a3259c5574973849a25ca527c1051fde07e2244c8b1091237c2466c6631199291657d946b1791290e48789a2948305e4a104a3f96421cc45c24a3b889a4b9a51bc56f16e528ce07f8103005d25c65ad8029169923c62198455066e0a346cd88f10c5600c49d9872d019a471c3f784fb04621e4411248f188aa0cdc14689711f5a471c066823111e10bbe21f824305dd24ee2be893a945f339c8a48c528fc31f843404a2d961e506455c4a2ba1fa4192511cb8528322c82510d11704c6458250ec58f20f908ce0c9805f05ae0b541488a450466022a509c9671571268e33189a28a8720242a14a11863a058a363c20b0d8d120e1ea8482898f0814263478188821e024d1c63f29b5210e021939a86470c8c08b8842835315bc0d44987930e49224c7c5f3131d1dc610889a28a5f1dc4297438387063892284c4450a1116ee1048df881ab01f406a44e989d216ea365c6cb14ad282e1098eb4941310f46be4a07841e34fa502c2091af128061078df4809f10bc02749fd8c8648e24fbc43b087a2ca24fac43b087a2cc24f9c643083226324f8c0f3294527ae65c856f1981004642980109343198c3328b528be3110c2f84479885e11e24cac31d08f124c60148bf291cf10ec1908df09197105c7e746cd87ae106c36643b5897a48a41da432397fe0c8c5db484390860cbc5c7454ba07a1c4223cd1d308f101f603e854b0c0e239a2d4c8cb08ea16a2473c6770e2e49242cb8af30e1a41d241ac4270cca1682414c44528611ac633890cd008d18d613c90b68b5341d48158267207111e69e78828877b4de41de427fa17a20d416940a19fb23f543e18fca80fb028403e933511cd099613f8265223d0eae13f827121e10dd6252850a86ab3a14136903284971d4477541a98cc64f12091c44507ce11e2069c44524e101f605088e70246034c4388335051a10ac0d4897300fa4bdc33986b1137906a647380a10246034c187891f10e2111c19a828d085619c43f881c112ca032c0d4824b0c6a0eac1f383c6849717ec303858081a7211c94b8447066a10ac06983e704961f441aa8353132a2682069c335088e4a5c42386ff051a034c39f85a918964e4c0d989ea81a70cd494b8847123e111c146842b20c20b4c06980cb0352312c9c9823d003e27ac31a89308247239c09183750141048e05088e7123e21c42a586770246070497e896493d719c43f885fa82470cd494b88470dfe383c2ca81228fc71f8c39e930693c31e2c5bc48e78c0e239a4aecf7712b92756312934693a3102c0bb8a44939f19c46e9499f84fa0a0475748e78142239c438811091cf19dc05085970a96261c7c288e6927f0a3c058474985ae19cc3a446db927e43ec13d86da933744048a38261216d1dd671c877504d6385a3bad01b04ba40b2276c4ed0eea3b0c136910e931701b44c5827704ba445a4c5d16104c244124b2c335051a10ac9eb9060919741d4824826b2055212e312862f0aa51f763508ff68de318d41d546e7a39a243449c46e384ea01b236dc2631d3d19ce16b86db05a11666938873e87573cd420841b9a4324d120a1c8971231043e4cf90868143043c574814303720eac2a585990966262c6e5867101424f1a2f8c0f3124116662a581b90cee043c3918ce28373043c57481b90286043c1d5854b0cee203c4e781bb0e4625c42ff85991b7906e608781b915d1130633981af040106e60a183ab0cee203c4e786070cee152c08781b90b2e203c338814307561b9c6de905912e21304546927f0e3217c483a906709a232ba260c2310f2e1b8a0a1c10f15d2043c30381b9298e043c2a586770222050c6bd43018aee33020a1c1431336) (q (ReplayFast.packedGroup 6 0x3e2c23a8f7a8bef120c19d8d7502be25347c5847507be3dea178c56b17c234945c08c271a2233b420e82870f9e110c079866b0bee1d5480b82f11942222c86688df21ee347a2fbcced1a2235d43a69439252217dc68f86250c5e12d418d8f7e8a7f0a1c20e82a911063992241c48319a114de0d392bc890731bc24182211a49120e1f0887b066e14dc043853f082a0c747a9831d08be22cc8e988b1066e4d4c0e68f8701c203f46c2872d1f1206546bf823b094e30742418c9690f714dca76833e8a7f35fc69d453795ce105418e853708c648344594537887a2e02290c6470a7d11be29b82a884c3005c00981be84bb0bf44bc41cd82a63e1a0d1d35308ae075c23a846f1f0e4d7c06f812b8612068a043c22102560cec19c874f2132021c0e6894d02aa053c0ad826104ba23ac6ba90990e9e3c9c03690d10a4233fa130c94d2752317c4e78d7500050976130887b04ee097488d487ba1d209ac8514261a2ce43041309108839b04ac19d81cd25a2021c110874f21320ce48d692750df236040ea8d970c1a1c5a0e6c087044204ac19d90990e9e0ce40e68239046e1a84009825510af215c43d826b05023a8a43dd11b04d23b9a0e6c1cd10f609d413b8ee690f73b0413c9166839b430487482811d25021e095833908ea021c2258e370d4a1a8435187650e9a50e41f387ba810f0884095833b067211d423790990e9e021c0aa809d039a47dc83f8fdf052f07747aa40878126112c043887b018a08e411b86a10d4600543b28297261e1d3243dc81511921d3439492ec810f024c7098087277a08e411b86a50d46005400b8b2a90af459c760826d2211206e8268e8104ea40721e0c0151b210aee15d83c0901b052c7c347f399a20c94613462b8c5618c45928ab285b31b6416c474183aa173e04e861084431d042e782210966202466847418442150c09546d186763c022e7c5cf0fe61d0420c83e104423e1c9a981a50d82025c219874701a22a2469d909f0ef61b44117818b05aa016c18e84a508be47dca6646d19f0e4d4c0d286c1012e19d4110845715da531c219874701a22a24499865b213e075c92a8dd90da2520472385a502a61ffe0e58d668da31d9452d45cf8fe61d045c082050832088421980d10e8e2a2428d8d4b0532045c3688c1713c62fc4566866b07ae00a45948a09116222cc8e6885f03ea03b43008c1d0c924f4c0f181810012173a368c2050832088421980d10e8e2a2436847f39afe1fca3cac9cf0bda18043ca47f395ce2e041108019184e088400c84190da334441f086d08f2b520487787648e831164095473b979e07522d3c8cf188906261a981890b4d1c4640d889b0e051a9e880945b22991726102821e8b4b033c15c459f92ce4bcc54543e381e63442110c22119a2112c404944f04423344a2b8c6f07be35d41108cd1085a202443e8be10846112c18e8339184e0a1c15e92a717023284709834b04863744444900e87971e8c4a6815c87530f8c1a68ea10e224d9437a89768597060c3c593e115050af63538f8685071e2c0c19149243e50da110c3a9165e33fc1108ca105060f5c10293cb1162473450d8d1f052a1804637832d1a3108861d48221050753b45c0422197c20cac5978cff07523444335843d17c2105c1298c6f040a0f7422e88b1116622d48e6885f10f607d40f9914901c2065468c8d7516de0a0c120822107960af43ff873b0e821e3c11282ca87971fdc3f9920887532f846138aff079632841d48b8107ae10ec20b94c712364d4c0ca8f8701c2115c0eb8ca1184e2bfc21d8be1110e2264178875515ee1e9480f83a512122eec1a493ad18dd0ea61eb8205075229d2206c5c911610f2e1e58d7f17010f2e5f08c2715fe10ec102935d040a2f0c61343a9840a357a18dc8cf113a154a129c65b07ca0d34717843108aa1e5c129422188aa08841ff831b07962da415e422188aa2864110880d24fd0bae54193fd06dd0af651e87ff10ae1e543b182ca857309642a884a70a2a00ba08ec85f27d6077c30b811c852b0a5439d874113860af43c8859e852b196ca038a3d139a1e5c3b182ea824f05f409342538f220884112926f052a09340ce40559432196c3b0876305720894129811f0b4a4be43fb80550bb610341d442218cb60ae414a822096df18348fb4b698e761d041104b678e8227325afc28711ce34c47694b2f88b2146c0954b2983d2308c3688d0a964b0ae44004aff86422f82577cf5f251a364a368d03b0da108ce448881b050a08ca56fc405062f102c1a883168beb17d40ea4a77830e0752527ca77249d04ae0958cfe89f70cdc1468a4e825704ac668425f88660a34169920508aa366c11884fb0ec61d84546862b04bd22563d683d903363d7c91282c686df107c1b746cd883e22543c590ba86ff22549ef8a8282570dfc366812b29da2e04692864b15bd04ae0958a8f170104ae0958c26949f26dc2298a4e95cf08145c04adf840a2bba547c80f098d04ae102812a94d74dc440246cd86fe42645f086cd29da29ac5c048f191e2452a535c43d1a4a192c20b935912b622e454946cd86fe2f846138a6b170235fc65086cd1a4929ae5f08c2706fe349484c83210876192c1028eb891e3116c8b64737812200ba263c67508ae499a1bfc4c706fe53b45c08205003232841f088f086ff309c1bf8b811f0e) (ReplayFast.packedGroup 6 0x1a0c0fa91bf27a606040be8032832703740c982071661064e193821501ba2cc4332830103261b045c783e90c824aec533864123a650cc60886d78ef6180a0c9c665084e064a180c0dd042a0c9c598830101aa1904745890d239a286c48783e9085220c41a68bf286030374598866506022e3a360c33b26550c9e06e832701ba085459886650c82279c5ff843d083614ec2d091cd0d0607d428ec4f910be243c74b44f980ce13e40f142158a3a0852312c20704222a5a28ecfe3185112961f4842903e607d40ca80e103aa1cec048809708164d2c5eb421581ba0854193c20704262c9a008c03b0021049e0f1803b024d085606e8b310cca2ffc21e83e113e5064e2d08c1e81bb129410a819317ca2ffc22491c906760c9c0d581a507d221c4214846903ae19dc7c38309057a203406e81cd07321f2c07e86c10822061c2d588ef06f2142c30893b10af213ac6008b8718061b5c60344a5842a064c5f28bff08920fa433a8d7f26a624cc560821103921b82180d4751581064e10a81930602115c9a9851d188e131c40484a518c231c45cd86d718ad1476180935308ae064c10a8c470c4a129619d842b039611da227c67508ae3e1c2c4844f094a147428546258c8619d41bd845715da4d4c0d280cf1f0e03f411d8097032a35fca638c6118d6189461b8c710f5a1ca4633818d094e016c41d81670ad6162433c88b518a120ee0e68d2a86030c040c98215188e10ac6bf9353034a115c33a8aed1f0e075c53283b908220ef441d430183262b3c0c983008eef1ddc1ac4855a8e230fa381d47517390c0663088791735064e0eb867708ae19d4180846928ee3e1c9a98aed01fa08ec0c38097032610a41f491c9129620340e6833b061210441cc85ab046a01641bc849d0a1618449d886430af213ac67486610cf232043d687028b570e3c9c785d10b550e660078ff115ed064e9a98f8701fa08ec22b867515da061c0d294770cee21542178193045e0e644758dfb1585215622b86751bf611a422b8f8712664d4c07e823b0cea2bb40c38097067e152a184cf870cea115c5dd830908ce2bda180c67508ae531c18083e91afe513c9a9894b12660e1c0ca88551b06228c0c78adb07b2090c7e3902903ba3caa42ac457289e47246bf83e9070e3e1c070831d1266115c33a864304223a2c48686e105da02244458c908603215410a8ae911be531c01a86610cee0c0447587990376427c396864313fa243c46c8cc1204e32e2475c42f101e0e6246fd4c7006a11a45748661042217bc48688fb11be08442f7890d05da31f246fc0e101d24eac63b8cbb032a3a72381c90d11321c0c1a48dfb07190bb63d682ec8a5312d42ba89bf0eaa187c2948af690ab215422b8341239122d69158f9091472b6c3d68b070e522c3a33dc643042219ec487885f116a26a41fd4855842a33045748879176d1f2e33a845710aa237c57b47299c0e4d5a163c7ad07b20b1c45187ca8a1329a4394850891c751d491048df9c8e4e22464c90d11f625d458348b5a8ea2f2a1ccc45703ae037c9af83990df60a444194327889247241f48a9f01fa04040a78a7685db2264443832707b227944dd82ec911715dc0748ef513811ba633185730cf1180e8e9885f084e12ec51a87db016605e43968df28aff10fc37444e58afe51ba10ac21517ca0854a638d7f0876190c10984190c06198c2728c368a7f0f5c29f460384263174618866107ae27ca10ac215042611a4a638603123222e4498487ba1e61c9c42446038c8619f42f786631829085610a86030cea115c5768f8701fa061c9a9823b034a131c33b8459151e531c21d86430426106443d8193045e2b0c1e68461116e23a4745862519f6298c33f4603a6a619d422b867708b22a3c32d8f8701fa08ec04b8d7f1266084c43d822f0c0639c243dc2131afe531c21d86250f5e27cc19083d7175521961098eb08f5f084c1ae46258cc224b2227c58902021b040678928837b115c22789cf0f7206f43d745f7851e4d2a237c60d1349085610a846f1581085623782150bee155434045f78aee30622d3c5ef0aab246445c86b48a7f1eb4996446f88de1554109853e8aab1164191821308760d743318b028a7f116403e803509071984321867d123222e4440446f842a120c06a8661065211ba241c643042a21949108681123222e420c89c888df10ec1ae43fba8fe2f4a1fcc90f132a4a721f1c5771a250dae4e088e30ae90d763218b888257075c22b80df26be3e1c0959352813f193c3e7841d0186027ca0c894f12b22294413942885e30d2c21f934f0aa9068e3c387c71282250c47d91d31a79052e1a5843f06d5027e39880c31fea5062043cc6f09060ce4043833b063a08845f08d251aea309c20e82870c9e027c0e681a30f0e0f7c45d846f12aa255c39688931106169ca1b8a6f03ba404a04fc22109063494043864f06720cec5c082f102a6053c0a580e1184e110c3e78be1050e10746ba844b063a3444335809f08ea1e1c1ef88bb07f6253c1a591cd110e0fe4650409f984e35d45f0844b0a7e1cb42d38ddf252220040388399013e1a8c9bf42f189062e040438339184e0cec18e822106ba16240ac8d1105e203cc23a871723ee0f7c7c7435d89060ce4613844307c608842418d250c9e1f3c19c8c2706762f841438d75063a17dc05987a306ba)))) (q (q (ReplayFast.packedGroup 6 0x6cc93f86e10ec64df20dfc45504c206fc7fe903d26ca24b215ac45503aa17d41df82611a6624b47fe427b930e165c2d4904881a7006c04a80d3031e180430681d50e2e06fa069c27b0852111c8e4801b012a034c33888bf0c0e1b849be871705e606cc98e81d509320e0a069c6770c220ad40c580d321be140c7b192cd05fa0bec9b28de30df234cc9be881b24fe1afc4ea93432439034e98e8e4b096e0ddc17e8d3301a50ad60ea81bf04c23a6a126ca0f15b1006e1a68e27003610c4182818709961e444a5834d1c4e0c140c38ca30dde11341a3804914760ad412687b70735006e1a68e27089a09ec21491c907520c140c381d52382328c00d8793044a392c1df80d3a4b618c493f401b869a10a4651844d1eee323c93791ef0d66034c17e8631003509ee33b880f068e3a1482a827b20850c160ed8a58837f4c747258081037e4df400b8fbe856324a4575410583f206ac0d280230c5e26dc0828453012e08ec1cb89ba812b53b40ce809480eb10c4083807508a6237c5e7834717ae24b40258797071d06f638687c4833b07249a940959afe19dc04a819d1b2a3e1c0848107030e19d42298dfb037a0e3c4d3876d05621eec1a38d6c85633e1c46f86771b2a19d42298dfb0c0e1ed48ea8e4c837b19dc04a819d1b2a19d422981bd1a66127433b8095033a3e1c46f867508a637ec40784ec837b19dc04a819d1b2a0ac43d88235044a1a520cecf870212041c0c3867508a637ec04a8431033a06f41c4838f06a21e5c1128af7068e0d3a0dec67508a637ec21881bd069a0c120dec09508623e1c0848107030e19d42298dfb11be0d1c0de8797093a359a0dec45303ae295c1c68b4b046a24b20cec4311f0e042408381870cea114c6fd81bd052a180430382b101b6263c87e805b046a237c1a38717125a06743da87630e0d1306365923710850ac615884c08afb15f42bb947517811bd65288ae08b53267c8a0827b1dbd025622983e923921a74a0e887108a6513c1c384292392075c33a829f057a3e1c9a980e106060bd417d808315ee20cc699901f0dea1d2c33091c9063a0fa433b80950a5e1654321904920ee40ac90e826923e9025600b8015289e0fa433b809b0b521b8404a8596813715ac4c3809b06e919ce05e8a7a862f11546cd842f066e034418b93b312bd0c5e217828d066e034407f882905ae19cc18b802e916b2c5c45a8b5493c7198c58d429393522e7a07fc29301fe145406480b0862f040c18b499b8cc21c2a45fc7630f6a26f2371c6a10d462d9a31ac6e32091096e45f8aaa81ef266c07b825b13350eae7bc85da8323129c0c88fc30281093e31a83ab049d18d68a386351d6d09966e182651d12451a4e6c08126f926ee53c8c4a869f114c0eb840b069e24b24d4c4230c86078a498c52f19c524b62058351044a0c4a0cec45303ae4db40ce838c922b12ec9f58aba91bf0c3c6078d4090530cdc146842f1c11020e04183988e9b0a4c9a545c79436066c8e6890d1d1618542e346c1885220a2284c44b0852196c404862b28a214245b4874c8667237c06e8333040e2df2199c63d06661b0406a43338c7a237c1998fe317ba299c691433381ba049c31e88df16fa33ec22186651fc600143218bdd066619f246fc63d024e037446f8915040e0fa42148995125a0ceca05492d9fc6112c8e4831d0c022c8431f828701862e145fe8b768b67299c4b385b31611245609388df0c7e2454496863d07d2112c33885ed1fc624c48e490d7067625de4bb8a671c1a2eaa4bbce0d194924c603e8a2d2422284a48ac63d024e03741f4844b0ce217b486b89a891bf237c103891482c705940b18091019d245631e88df024e24541f489770c02252c3328d03126233da4bbc3e90852112c23b833b1296180432184430cca528c33e80f31a0e243c8e9833326ae2f4a199c90f10be24348e6842327d6078c0598332922b237c09389150c8601f457d86651b3e21ac42f8a44922b18f446f81270ce20dec03e8601122a20d45838d0728e22f6248ac443122a190ca5148df8c7a03744bb83e9129618045c286071f622ddc5b987850cc6237a4cac21115511cde04b873692ef26541f4844b1296472419d8976935338345a648bf952a2a944b088be932b2dac338837b132926966c5878516ed265603e8977970a2dcc300866312ee24c458e497995562c8ca388b7492ef109433185a116ed0abe4a78957114a220c1a48d8f055d250657e85a115f114762138665294614748504931884e1682496c57d0d8d24a655788bf15c9246e01485ed16890c9e4f983cd064d245607980e5160923ae32184430cca528c33e90a101e6243c6618a1710be4e7427c484d998632ec45f8bb0826f22cc45b91d311d2213409b89e891bf15cca4748b5884a26842d048a38cca2454574463d81ba18f4445c21310f3081c5ad463d8c7a049c43c84430cca0c941ae48798c7a049c32184430e5118f606e8b7d01ba049c300887916ee18f420c8b730876198c4c683d70bda2d3243cc0dd16b520de2b98b72901b190431e8d088e53528c341c0f319810fe690d8aa8824f064c5f240ed8832190c21e86651b7208541f7898d2142243c07880ed07ae217c09381e482170274085433382f21292193c41b085e19041fc8e96842b190c21e8665121a243c8e6885f04290c0641b8332842b) (q (ReplayFast.packedGroup 6 0x94c00d941d0cca190c12d429583ea07cc033816b030a213c4088a030336287a13ad1cd0f9e07d410e84f884b719f448691cd18fa286c66742538c020122125c60d130d085621c8b4e828f288c5b54089a7920752024c049012a051c59040498cca190c33e89191172243c42f80890862085421e841907de46fca4a929d01c205e41e6831d04960d3471391c10dde328c3c880488497246445c814700522eaa10ac147042a2eda0a3c24b012a051c321808904b62d342f6825304ea09ee7458b7c84eb243c42f896716d5096e04a824d88720f5c4f9883913360a545b5424b828e089604a8b5b042b507400d4147828e06ce21186430495051e0a381b2837715e450e41b38376006a0a3c6651b72022400d8147121e217c4b3941d1972333c12987c118f9051e487885f12ce006ca0e82951971022604a81b3028e2c7404a8088828f051c0d9883517b1002621e84270f9e199433e83ef2142243c42f91d313f2078c0f284f90fb21f6c10a818101461b142da800922ca248c288850f0e69051e0d98147157650745dc843d273a199432189b0836702540a381b3044a2aa4a0e824d116904be321867d245204ba126c42316ee4d8c2d0895b0cc21c2c33188b9123508960d98095170906ce0d98643028e2c3c112842304970cac3cf4225a83a33520d9c643028e199433e890f23a610943ed885f29f21e7c0d98b070377507466441b3884a19945884147822e006a076c6650cfa243c3e784270b4227e428e40d7963a0226591842713c6168200dc01b0112035c0c781bb0f323e040e9838e81af02247f181b30c86006c0448431028e025416e80d70496177411285dd0cca19f448c88b9121e217c16e896701da00a414a8ae081db2b4c56c896901d908965578ab712c603b206bc1b3003602242188147012a2a5454e908b153609d421c803501ae0a5455041b3844a1da41128665049a022421881b30036051c5d583e90cee238c1ec8295105d0936112866528ea0894332801b011210c40a389390c86246445c86b50569089604a8643044a0fe43f041b383661994a3a81b3003602242188147012a092c1f48447049a0e1c23d424d8bde24348e68a1b1755092e01a82750bde199448691cd14360f847484147869a0f940a341b3812a08945be81378cc251d2044c1370112006c04a81b3049609340c7842907d22f3c1a686430cca19f448691cd0c02001450d8ada849b190c332867d121e474c42f85b106b62bac4b586f521c614743bd84410c060f94569424b8c862aac54a8a9d14ce0fa455081bf121e258433e41bfa3a6180c3bd90e2836704dc3218089012a06fc21483e90496199433e890f12322c3c332864310be245405991d30f9e109c4188a351b0a0d241a681790e5a06cc12d85b3053a25044568259088215ac126425ba6ae2ada125c095026e096a0dfc2b10cca2a7209bc137031e022400d8095037e10a41f48bcf069a09ec332824b28ea2eb4220899d17a5092e33286410cfa243c48691cd031e10a41f48bcf069a0bcc50d824a85e7474c42f84bb21c61b5c339427b826e0894a3a8661049718040024225812a2c820dfc643037e199411294750cca19f448791d310be16c41ad89b90a3a36948718441175e1dec74883e50c0506fe58b89a128e904de09b866528ea022409b8665037e089400d83e90852092c0e78bce849704dc33281bf0c8619f448691cd121e217c1a68bad1fca0fea112d475177106fe09b86650c8619f448791d30112006c1129475037e190c332867d121a47347f292210cf506fe1f484290cca190c33e890f23a651d40df935717490896a3a9357176504de04a8b85012a04da0dfc34d028f034c5e74137934a2c82097d35716ed02260448643025e0f84112412f88b2025489683e108ca22dc4b094a881131dc404480050c02116404a912d0112001409b85ed21150226330877108b2006c04a912d0c8619f4487891923a622e423283cd211625e453e92890e5a1dec04485770afa180c4f44089869a389c0448095028e47d405980e1025e1d340c3838f009623bc0178df7220504be05e80bb1631006e00d83e904f606fc17986430496199433e890f10be04bc14a86f4825f006c1f4827b037e0bcc321824b07ca1994748844129460384097829501b504be1a3812e85e7092c00d83cd087a19944f9424b84f606fc00d83e9079a0254896824b05e611944d042f3812a22cc45b885f11d21a0414a856b068e036c09f93c0856b2e7c4348bb0837f09ec30082b500360f941f483cd037d0ad613d860100360fa404a912d079a092c4d08137812a04da125d12d0c8619f448c88b908ca092a13dc01b07d20f941e68095006a09d6330827504f6190c33e890d239a286c748427b8cc210f44f94275a25a190c33e8919117237bc125cb1728ea2a720dfc1bf0cca19f4486890f239a474c112884d056226747f283ed18f24d8c63f42258cca19f448c88b9087a26343578f08837f394c3d089b3101904de09b8464836723bc453838e834306841258ec28343068486590c8834309d43a890f081a70d347138305030d012611284550092068418a401b812a006c06984310cee252c1a381b3037e1c5c13d41bf831619dc0df85031ec64b349b286e30a5e18d473e41bfa63a392c25b88ef27261b8ca7541b388aa075415a81bf0ce2) (ReplayFast.packedGroup 6 0x58c571409f81ee190ca768d7f298e03740df821304a6099464a8bd5198a306c21f82bd050e027c68b426581ba094c9a981951afe332415e82650cc209d40978c8c84eb15bc3ab42658cc2342464d8c210ade0d2c21f83d30f5a19e42c283a484a735fc65a8cf3190a0af40978cf8837f53b406e94c71afe03dc3218213037e093466782bd04a6506c1b08bcc84a72f7c64f80c306960f4c366424d9afe32dc64382bd069633f41e99120837f53b406e818326a63e1c0ca80e11afe19842ce89db037e058c12682bd0092324a126c04918ed06fe06e81830b3a276c6bf81bf057a012464541bf81ba012463a41638ade143c33c890d247623ec2b38dd512e903de00880f70422084c6bf94c71616058c5658ae515b20af40978b0882c703dc1088213298e2c2c6bf801102c6065e15e859d0322060c4ed8049194906460088ace82c72c2c562804915a503de07b8147a6a63e1c07e823b012e21c404181a50cee113c308412f87a62512081caf721e60cf207bd4ed01ba084c6bf94c700eb333c6648c7d00930d2c1e982ea8023190c008401b841a035a008c01100ea0d6ca7680dc80230124008801b01ad03be1098b5281af084c5ad409b84262d7204ac417152501d6024801106b601d406e928e80eb012422a80110cee4a3ca3b8f87053e35fc1a388df00ea203c6ca80df1a661754132804b01ed01d69478f871afe0a7c0c584550cea37ec46f83470cea115403a854a80930d6c1f480950092112406e91c9283a026a060c211156d026e1ad80dd0d3a51dc3e986751f0e0a7c9a98303032a020c57b84671a664dfc3a5801101361f4c00286610182035c21287d30cf2243c8e994330fb61dec0c8821125d5035e3d286610cf251bc464409b813614ba060c01104222ae2024c01b07d20d6c060941d066619840c9809508522c8421282870896035c5a6834d01de15ac024818f0e760b0c7fe8bcf0362005438940498fa601245bb8179288a4d5a077d48f141e1dec9e18b7681d710943e9814716d6255c39892b51355035e3e7843f07b21eb4a1787110ef61e141a4838d031e2dda060c0110036265204ac3e906b6025406e941d129600441088b0e812b006c7f18b8480930d34a0e83e908521cec52f8f7703624a1c492402f81fe058c08180cf282200ba00dc207002302541ad801b01ba0044321833303263a2c48c88b911ce2d6c1ad801b0666037406080110c863a2c48791d30092063c2ee842907d2035c1a6844514be1bbc3bd90e30c1a1cec0df8b6481af0254211835b07d210a400d833301ba030400886431d16243c0c98287170a1f3c418857f1699025600880948183190c060835b0022006c199866101ba064c33e8919117204bc4738b5a81830d6c0248a250022006c19985dd01ba0bcc14e40118c860d6c00d83330cc219f448c88b9121e217c0c984432142065c48694a301de03ac06b80c1009216c4126844306b64e7413a81e303ca274c008424d91ce23aa06bc64301ad06fe5e788ef287e0ea44b740d786b60fa421480490182006c0c98443031e0ccc33094a30cfa4284079890d032a066c8e680d701121cec202834d26d611dc0aa8977094a320a06bc35b00360ccc330867d121e474c0c98443294603cc8488429009203042d880d727861dec0df9433160906fe55d89630a39035e22190a10336424456e89690a390306321835b009204bc512801b0326110c2d883330cc21774a51867d214203ac486890f1232066c8e6885f1172035c473829327d6030414a40d78092289406b412fa9a601261ad801b0666037402481bf0cc204bc5c241bf86b6006c19980dd009217bc48c88b9032606fc4738fe316b5089631b84e6837f0d6c00d83330bde246445c80dd03263f8c5368b1680930d6c0df864300360ccc2f7890f10be50340bc86770bba01240c984432142065411289191172239c394422587d21d020dfc35b0036064c221864325a6528a06bc35b00360ccc0c984430c8642840cd94a301e62e8a024c35b00360ccc33080dd009206fc06b842328ea2a942d08aaa81af0d6c00d80dd01ad06fe024864306b6006c19986610326110c0df834d07ca089412685ef2142243c48c819510be22e4a0688e702f20ac4214895c849b241452542258c8617bc848890f156e4b6c55d41bf8886190c0df85ef2142243c0cd91d315ba4d5c56c41bf8c864242024c35b00360ccc33080dd032601240df85ef121e246442f88b9012a51d44738a9d0a124f020dfc35b00360ccc3308193088608940df832306ba228a0dfc049003606fa112c35b0036064c22180490c860ccc3309091037e0c8c1ae8aae837f0f941a094d480930d6c00d83330cc203740c98049056a02561ad801b01ba2c82024c6430cc2110c02485c728ea528c0798ad68093110c84890a103362ab200dc049044a18041f28315049a190c00d8095170a299c5b581bf121e09ea112c225003602541298b4d0c8600a445b88e904f50c5612682250c86012400d809516460c541f28601163e3a2c487885f037e4f4c95a8b18862b1804179424d812a006c1128049144a1804179824d16990bce58f8fcd162a198453f42258036089215ad47515510a76a698b1684b7217c13a401b936a1994321867d0092006ca0e825b144a0f945db8643121e474c66a94330ef650643018cb884b7))) (q (ReplayFast.packedGroup 6 0x19f4487885f002204145cd4055803600ec321800f00ea019c33e8681146e233201dc03b0c8601bc0078b5b0cca19f4487885f00aa0a84664406f840e003c5ad803b803600ec057864300dd02be00d803b001e0fc45bb4067921e217c8a48b768077027c21e86650a36004432187af07de19f4850890f00ce217c8df93d302d600ec05181b3135e0c02056c3d7186d027e007807580222cf200dc00f003501be21e8665082a2c0202dc0b3142101560088c4680a3016c968896e801f075c03a809f0cea015400782bd1f0e115c0288d27015e19dc2ca852f26a603740378dfb038a173410890791f720d9c824406f80de02b2028c00f26a6069404f805500ea036c6bf82bd002219dc14f85950a5e063402880ad033a04fa056c74f01b648747a78fdd20ed01467c3845703ae4784239830305ea4c1457b400f813e015403a860d0cea115c6fd800f033a3e1c33b85910cea075c008852f0e9e203c05691ab01be041c90e89cb24d21c9c72e85cd01b201441b2400f8212037433b809f00aa01d430685910cea115c6fd80110a5e0d0c1919127001e233c2e885d306c601b2007c0750c0219dc008809f00aa18342c881bf01b614bc08483430646067c00781aa833f19d422b8dfb224e18347c3819d15ee46c46bf813f22722d6425a8ac8821301d404f8055033a3e1c306867508ae37ec0cf852f020e196433b859103ae004408488cf0b8618e428c86a30e320d1c4f6410980ea18047c381090732015404f852f002206ae3008d7f1a6606ac129419f8a5e19dc2c88af7061e49a436d4055a6a601d432b84570cea027c0eb86770c1a071402a8d691b0618e42e685c30b2e4ec202ac05526a6071433a84571bf601d4306819d10e2027c7c38d7f057a195c0088677053e165c253819f08ce34cc988874b0755067e33b8597130e2bdc18783030db5015603a860100a902b61a183230b2e203c8a14055813e01d4125819f015a004402a8435013e4d4c22b81d702e21ce20cfc011013e06fc02a80ad0c86198403a8f870cf2041c084890d033e23ec9a987a50cae06540d6823b0bca34cc253859b2622176a056c055015909360d690d2815b15249af4055813e01d41259353013e01540078075002219dc0d68171203e34cc126865708ae19d40eb8d691a4e095c37d80ad01bd09360d6824d053e129c129c4570cea19dc0ce860d1bf6165c824871909d62d62126c29f094e06ae33b819d0c1a4ebc2cb871909d5015603a809f002219dc9af8af708ae19d49a98d7f034a015469390f306b202b202ad35f15ee195c14f87630ec20634253811f00aa18342ed87e50b2e26420d4c66127162bf207bc9c7159d02b628a81d703fe360c05693410941027e04f8d7f00ea180464e8075013e53b406e9353032a3e1c0708601069603dc1e981ab087e093415e8d23083e1f3ca2c894f2476226445283a1050e0ba45e281a9179909365ee8ccf042620e467d40f7a9da037403a809f26a63e1c07e823b012e115c33a8aed033e18040d280cf094e016c11483d3035603dc15e841f1a461e1c354945881ef2f7421f834b049a1874331934f01ee32f2126c24d199d06ae03a809f0c0253b4612409f80ea53b412980dd1afe06ac132809f057a183432185790cc24e2c652409f9756198463e843b013d09960d594ed1afe2fca129c66126a63e1c07e823b012e115c33a8aed00ea067ca7680dd034a004406784a700b6094c320883b02ce15ac9c5425380ea35fc22b867515da4d4c0d2866129da3e1c07e819f0476025c25380cf00b608a40d58bf304a631f415e8ca484a72eac126c43b0426190c32b832116be2194396856b0b4906aea7680dd025e53b406e81ab049a2edc15e8be2849b53b49a9819501ba093421f834b0cc20f4c3d682f1074a1884777424da9da03740d58bff057a30a20d5c66108720f3c10989f282c7500445841478ad6059209bd3bb11410416109896718ad03de45980c184261c6a04fc3210f5d008e32b802303f2041407f862f0356069411d81c5019e129c18d805a80eb030403a809f002203dc09b8bb3172e21c415e81bf0d6e2f6a09bc011013e01d406080f702c604dc0df8871028d04de008809f00ea030407b813702c72b2c5728871057a06fc35b8b0881ef030403a809f00222c1c32180f7179615544e040f78c8651c450383dd18b5030603a809f0182058c1f880f682c701d47c3809f02c60fc40708011138e065c1978936832f00445cd4163883206448a4886110be224c45983dd08c20fcc1b740c180ea027c0088163032e06fc3308ee5121e217c8e9914901820af49ab8702837f00d415e8004832f027c03a8459006a3b9448c88b90d6a058e04f807516163b94487885f002245245674147a8e232ea07bc01110e22b1442a8b90818300445629475172101d6a6380c100ea345422c8643298e53b40a3826480eb0304a638d15018253b406e94c71afe027c03a94ed01ba35fc60f843b0cc232641e789f2818353b406e94c71afe027c8a492d910be22cc4878ee5018203dc15e81471a1e268c12640f7a9da03748a4885f116635fca63890f1dca333c060c71b17de239c5d3409f813e058c06080f701b619dc108821315f2216c57280c3057a16543a7921d1e9d058e9a981951f0e0384a638d7f013e03dc321821104262c2c0cb866115c2) (q (ReplayFast.packedGroup 6 0x4f2a150c2090cb90a760668828852b26dc2344293880618aa13dc42b0da1014614c805084cb0d6c199417582ea1dda065c0cb0bed064e1ad819284971154344420b8832282a0f0c21103c106ee27b84368283201c235410589ee14e205bc207016d04061ad801b01ad02de06b800f0e8e034432d84331512427c0448d7f1f0e4d4c49980fd0202069411d82b9012e073441f87fe811343bc22b9481298e35fc33a876524c6201200dc4fb01b9003e05b8665001e014408386430022006c5cd88bb12b223a4082867e8037006c0288be28037006c404800f0112041c33b860d0375041e05b86650c86003c0288011020e2f8c33e890f23a622ec5cd4107820e006c044865700a20c2c5ee4107816e006c0078051002217bc48691cd1436041c5f186b71735041e35e8baa816f0144083400f80a2003c1038b20813f1adc002405181121834028809f15e651c466f409f813e081c0288665002202dc2728643159e20848fd40b7813e19942728051161e022432c801b085a027c33284e500a20044a0f8acf06e64dd4924822b00d9014605b809f01120044103805119de314435b860119d1014638b809f040e02dc044801102820144115870d203501463d192bf00a1050604f82070c86006c33280890b62004433b8c7113f6147433e8443121e049c42f91d3067205049f58da71b09014646782370472253402880130d42241a05bc01b0896027c044842d0cb2252c40492a7267a1fd49298e130e2e081c05b40eb8e1a0f7c984409f801e027c554947116e5027e044860d001e006c04486430022027c33b80ea83232e140868b7281d72d8c59e81910e1a1c5c125822b07be2cc480d8b8520960a1c18f820b01d5092e38b844b085a1964404933d254e507c70980b6813f003c138809f083a006c044800f002219dc321822b03222cc418f827b07be092c5c28787117625544ab889311060dc40ee885884972cc4225842d10124a9c5a68e1304c90646115833928ae2e143c388bb07be2554449824b169a0f9c0a0860d032109ee04f801b0112003c00888cf046e4b4411c894d00261a8430686011f6213241ef802d1d7e11d475641418672233c44e87a3129a4afc98a814102ce18342c7420b919e494c44e87a3110906465b187170e1a42fa044c08903222f620cbc20b212106460c8814b0112065a0c8c00f164202260c8827b01120644583427ba8e2341a0c8c1910112003c008827b0ed22cf20c8c089001e064413dc27107e109d642e914884e3081c4ca41b581ce15d20d5c20704222a6204cc26103a902260d58641001e00440da945912b223a413d800f16ee003c0d58011011202640da82750c0e09c213ad45912aa208c38683df075d06d659e8c670cca109410385a08357022400d801104ea0f9c0da89cf0f721f441e383ff1e02254c9d481aa84eb003c04c801118e209d45c242838f16347213ac64304f6243c14182751a390a0e42f82a1193509d63c5827484f71994103867c84eb224412541ab9b2e07520a5c20707e1026600d80890022052c338894b28922024a2b837b274a09d404c81ab040e0a0a0d5cc850356302a13ac099024e30bc0d5c207048620720a5c0890036003c00886710896252c404837b10020f343d28b3d16d62ddc3c587c71286217c4574089829602240078011035602645c2941b16ed06ae59e80998cca18fc0618098811300440a586430036003c33b81ab083a09ec33282070cfa0fc4487885f23a626a40f291fb02f202cc67c8d172186326c1f382750112308213dcb7716fa060c4ff8b84837f0b240ea41ab8c862cf43328423040e06ac33e81bf0b8e243c42f91d3135207940bc80b304f64d8c633427b8c8619dc61c83e704f609d619c810b0c21052e13a814b040e006c2168011101221f41159024829709d400d86bd001e2ddc20e801b085a003c0088183129620241e693a510fa0a4c5a48b2d04560a1c6f3814a8527107411582ca84eb006c216800f00222cf43328643040e19f4487885f135205e414983e704e90a4e33b943504f7049c044c4430b9e022213ac207003610b4008844b129620249d28e1310fa074c3fd427196ca2d847d892d884cb090c853425791f2225ca1b42538e623352125c41d045650920f8c27304e23b7a0dfcc590b4231520d9c661160102e631f80b918c506ae63685a118c9069e21c9488833f0f7c1b6419d9886171c615418d87e2332a0c4c60d199104268d0917b0a4a3d32083c00f164104165e4856f17a103c60d38188817317c409340af8c7e17c203acb3713462ce201dd323180d006e32180af00ea199400d867d121e217c01d8bb712ce32e201dc643015e01d4332867d121e217c00d803b0022311c5db805d0172330432186650cfa243c42f94430c1a32bc2b98a290a362444411891311aa180466784b501b2207c46383df0e1a1f3436584e281b303c40cc81f0815f081c03ac00f16b6006e00d80750c8610f4332867d123222e4a33801103662e6a03ac03b003601d4007860d16c501d600788370d02246445c800f00222cf41ed8b2080df110c07985731241019e1d8924e80ab268c5b5403b80ce015401d8643001e00445ad86650cfa243c42f806f176645245c8406f92ce26a465a81831879019e02a800f10f1015600d803b0c860154332843d0cfa246445c94670c86) (ReplayFast.packedGroup 6 0x89c6ef8f8921de520420381290eca201209bc20705e103b610384430c86528c0798e8b123222e418a401b8112003c00d80ed0676112c8e48b3c81df2ce459f88c5167503b604480ed001e006c5ad8127001e006c2418265167903b6007801b11150226076814b0012003c07780890676042ca2b81370c1a341a09bc207249e02bc435920d1a05022607680ef0296107c0a18cc9011203cc68340ef81da052c0a18c1e80a310f402840ed801e0024076833b28ae027432180ef01ae04dc0e6410b86760344085420d968a2dd47db8b6c839b181c5be41378cc24e2c5c240ef867610ac225847703964d4a076c0ed01de04dc1f88b7702871834004413781da03bc445410da52a050c1b740ef8012531c30680ef07e23452077c213199d03b632180ed063a03bc4458e8b123222e49928b5a81df17741ad8009013a3e1c9a98d7f126603f40e6823b01061f2c1f5860d06ea142c2588e4c81db107c32180ed11162cc407d8b5a81db198420f8009013a190c0078f8726a635fc07e8195047603340b3856b0cf2243c47a8a8301da18340778cc901f710ec0d940ef84263322076c6610c8619e448788f5150600243068bfb026e2fb206bc56b146e059c0688b6a80df107c3218213036501461ee820a807708ec07d400980de003c01d80ed0012247c628800f0012247c19b842b01ae199427d8fb10c8633bc8fd90db12b2243c413867f00ba15ac0598167012e2592004c0d701de32bc00784fb1f620b743218051022e002467740ef81ae32bc0a5841f001e13ec7d88643087a03ba076c06f0076035c332800f09f63ec414683370c86006417582270af219fc48c88b928ae2d641588cae81af003c27d8b628113199421e830a80770224037820d00761c5c076800f0676112c215847704f6081c60280d7190233bc36f87870486122c7998481205d00ee01d80ed824e110c103864301da0432106c00f0a860224037820d195e049c12d826518a1096e1038482841b01bc6028caf0112110c0a5841f0cca081c037864307ba06cc10680f319ba180466d419184b622ca086c9f119c100ee1038643083e052c01d844301de32c465586b70c0232b2077d3230366339c3008cea807700ec5fa408980de003c044833b04f6515c5b1800f0036531c06bcc8119d204bc677408980de003c044801b16c50226044806f01ae32bc20f864317ce06cc5b194c719d1035e6bf8b62811301bc1098cae80df01bc22a800f066e190c04482070cca19f4487885f01ae10ac13d9457123e436c38b80ef0166017463840ef88560a3419b906105a20bcc8f588770b0225ba06bc0ef00de022406b800f066e081c32186650cfa243c0868cd51b52311a086c207136903be04480d7040e190c332867d123222e448791d323f6251c66a40d780de022410386430cca19f448c88b9001e006417580d7188e00a461b40d7801e10cc1468337044e52cc1758019040e190c332867d123222e448788d91122217c22a841f02960174a2180b302f24ecc54482d1267608a40ba8947013732e46608c7d1992509432c8a5d05cd0226007806f09f60cdc0449457123e064459e4089801e01bc27d86770136022440780ef167a035c5a68b7316b62e1421c8663064d03be27d87170e1a39141868b3c8137003c03784fb0c860224163809b021a1e1c0778b530e0a2d1204dc41f0c86026c5ae8b75169e0f7427a42c78cee203c0c9c00f09f6433405bc0d7170a1adc5be4089801e01bc27d801901ae0c8a037c00f00de112c19d91c928ae190c0448207016e049c2218332816f01bc007844b0112081c32186650cfa243c8e9885f067610ac23b945700ba47ec0598c290886528c07081d302b90226007844b06764724044801b16790226007833b28ae09ec04480b7001e0ceca2b81930f0e03ac8fd4193970a531c69140b7801e0ceca2b827b016e04bc5c2935302031c340ca82c6816f32940868c908113022459894c718490226614812f17e501be05b808906b618f40c985ef123222e4321810100de0c564408cc0820317bc48c88b9001e0d6c00d888116b5022605b800f0112040418a833d188e190c332867d121e474c8fd8cd4867b190c332867d123222e420c9495087a0f74199c0ed18e10c565ad8b8513ea0c5459e4101816e040419e83330c86199433e891911721064a4a802907ba30da19ec101001e02dc04483238646246445c89708647190c3748b72820302dc08083230667190c5ff806f19810c8e32186650cfa246445c8419292a0f74093806f18c1040600780b701122d6c59e83dd0832190c0078101213e1e544cd89f513190406a598681123222e44fa9466811319dc7c39353298e1ae46bf80fd04760224a59858f0f96260a044cf8701fa4d4c11d8097151e1d1c84f80891326129c41f896e816f003c10381011116084c007867703ae131c5478f8726a6531c33a86b9086602dc07e823b13d6163c04b871709d618442e885c30b961f8c3f7431fa1b6290a060d29b01810c6e0c184950a0d0c56a3391df28b10c2e1ee820d841a42a2180c3e5009d0bce708815c85e302bc63042eb866e115414e8d9b04be28cc396874315be00c48f141378f5a04dc48442e987ca1a72069c3e501a50b663338f908597467416c42bd8c8e16f215cc51b12750ad613887d6834f10540d342b1840a))))) (q (q (q (ReplayFast.packedGroup 6 0x240608661127201bc1ee890f1232217c44888b908ca0c74037800f28ce0fcc1ee841500ea03643a3909f0ef60db411482d50166190c9e940d981b20fc45068cf681b30fc4583406f800a0362012c009000a035c03780af006a03b43b885ef004a2daa076c005015e00d406b84150c8606cc21e8aa880df02bc002807501ae0f7420a803500de190c2f7890f01da2462037c9f500dd03b642f88b9001e07942328433051a1d1c059831d05ad035e00280d7016a1c8c340890f10be086465c40d7815e001406b80d987e2332206bc643000a00d4745890f10be01d433b800f0e8e427c20f81e5017302cc23740b5800a2ba2057c07d001d027e21e821480eb0014004800f00fa01d401a809f000a002433b8aa71afe084c0978d38813f0014004800f00fa00d435b8075801e01d41098075000a00241088aea80eb190c0578005001201f433b8d950f4a00d404f83dd1d16244448c882311724f3405a86af001201d40d48b09160a3e1c28780e1249612d43068af4816b02bc05a828d013e0f74002800900fa00d474589191172119418e8d6d0cee36543d2891110461f1c3bd93cd121e217c20a81b308721abc33a8add1612510c0f281ad01e21ecc0bc80b304021cfc24340b58c860014004807d006a027c20a80fb185102be04f80090c86001403e8035082a06cc21e8b84813f0014004807d006a19dc57586431d16243447d809f1b2a330c3d28577031a183465884b505b23a3c0ca861f073e4eaa04fc005001201f45ae809f006a190c745890f10be2bac20f81e5031a02d43068cb119863a2c487885f2886001448688fb247628c433080e701b212d42ba89bf103e187c28889350bc21ea43ad409f800a190c004807d006a00140048aeb032e2d74745890d11f648ec330818d0c1a32c466180e90a51001600480048113112c076876312e5001604f800f123e02bc0028211159d0016007809f000a10ac14683351ada19d42258d7f26a647fc6f081c70496122a002c00f013e0cd448f9457015e06ac04f80af001e03dc05c807d000a1984321867f121e022419a842b21b50226007807d000a198405780f70c8619fc487885f013e0cd4215844b167e318c044899d02460fb406b83b30ec61fc40778c5881730cd42158ad10d02436c48740b780223184a388b9a815f027c0579353016e003a057c271001e02bc04f9353016f072c8ff40af8cee02bc40480b7126102be00780d5015e112c05c809e81df0f9c1dd8537133203b61468335085641849d9859881af0a3419a81c08173003c06a80d701721d5435b8d1301ce190c0a5836b1a3a183467740d78d6e2c3a05cc28d066a0d6c0e040af8d6e2e1204fc009015e037404f80b91fc606aa05cc09f101219dc05c89308183035400740af86b6027c404844b052610b4057897d26be002437d894b28ae4d4c7c3812b076e05c403e926326760adc3f440af801219dc15a80b9013e202433b81110a5e16547d0850514e22bec55480af160502e604f80b7901212cc083409f813e03741ad800f0856112c0048d7f26a6069433a8aed1f0e075c53283b908220ef4470824c813f002400780b701721894093800900fa027a05cc0090cee0ad400780b7001201f400286610c8202e421385050182486c33f890d121e217c8e981e321c605e43bd86b7167a297c1768b4c818319040cb40b9801201f4002866100122c0c55486e7249d02de6148009170a2c3c32183e30d8d02b6583832d15b5026e44f807f87a2211203ac2b91a0501560c1849514c222ba028d39924b2006e03f815c803334740c18c7080130154007801b0012006413d891f00a2181c1038074811330e42e38c6c80eb30dc2e38c6a80a30144007801b00320024085842b00aa081c19b814b0286347467b831f1a0d0146007801b00320cdca2b40198032014402a8665040e002466a84270b420622028c055001e006c19b8009013a10f41f0820a80330154103800f00360024175801900a201d4303819c80eb015410386430cca006c0078337051a089c02889eb0cfe243c46c889110be00641758433083e052c02e9443016605e49d982d11512257c114817501350146007801b0032002419b82eb00aa027421e8051015a082a02ac00f0036015448f84fb167a003c00d833700aa515c004809d09f6035c8ff83cd04f6050c1068b4d0cc60d2c0868b7680ab003c00d84fb0012015403a8b3501122d7418b89a113d6283c3068b5480eb0154007801b09f60cdc1098419028601d4077842f062e02dc05c80291166436c5c240b9968e2d3c5a283b5168501d61098055001e006c27d828d066e089c00c82eb00ea07b459940b7866e0c02044c055001e006c27d82eb1679015602a800f003613ec5ad4055801e006c27d86430cee084c1ee83f100aa203c0c9808916f2125c5a340898036015400784fb001217fc05b4055801e006c27d828d066e089c00c821316e62d34060805480370224093801b0886081c004809d001e03b419d844b0216515c8e480b902521994103864303ea2484435856b10be1c7c0b340b981723162076c089024e006c2218665040e190c076831d29460d74341412981e63182076c089024e006c0768265088619941038009013a003c09b8c5701a216240b080e1025207d48e6853b18e104a60048589001e03443068747213e) (q (ReplayFast.packedGroup 6 0x272c38691ae817f02fc0c980b50356066456780bf188e02d433680dd10d6217c5068c571ff221ac42f8a0d18ae21b447f886f104a02d4336858718c2314407381b50eaa12344c487a5186e066c2f540dd83322b3c05f80dd188d06d64378825036a31820ccc199017f06a410680bf159e02d40a6866d27a243746c38c710ca21d3c4e58a5318cd083605a80bf272a2b3a002c0050fe5021e0028086841700141104209800a47da103c0051ae9080600290988083001402041f5800a48d20f7c005247d07b6002923c83c7001454341e1800a347a0e6c005042d071e0028d108383001467f41b3800a34620d6c00519d902fe0028c6f25261d549e88c711d32202c05f8b9b08564cd48798e1c817f3184002864f0322218c46e885d24764734637866d01ce3f9405f8c3718ae1ee43298c6b0d2615d42c38c508357181463541a9800a202c637419d800a182c6374193832606660028c4718de065e30280a6832700146238c6f100e31c45678209087a0f8492681110cd631820c8c20328d5063630484b0815302a40a492c283130a3498f920482c31ed46d7414388aa480209bc079099104ae333859d096a178a08cc0052705040ea76800504422a3a071c78d2701029e00280e30206029c1108c691a420f748fd895b11720ac44658b7b29da308a053c10301c60a640538119218a162c2c6860b18d633ec68a8ce9115e4f7c18d411998d6348c46d9279040a2df2081c00501c60154110814b000a088405a81190286040a08cc005044202d41ee814317060014102843d010e088414c88391a022f1c195884082072e0c2e48d1a80ab038c14c8055014f4ed497793530612069405383f70869029e7c3845703ae10449bc810280ab038c053812b02322e14862858b0b1a182c5b58b6316ee193402a41198cda081410f90c30c16347464c90c5100e11442c5858d1006341c67b8ce50eaa167a02ac59d00a9029e0538c710caa4314403856b0b16163430581bb167a318462b8c5118ce19a4102850f0c9a030c24a859d1b6e1562053cb3d000a1f4c20b8117087a19a4102848914ce473452381f30332315c2c5860b0ea6319c3c280d71a8641e405383210aae160a033c20500cd038e08c80e3026e348c0028d1f0f9e0f7420a91fb129e256c44c88b905622df49da92ef26a632744338c25032a0d2c7c182df034d04de00280e3026e058469241718cd2493c28784b50ada03cc92b4161826e04640718161276a32949a980490f5a344c0ca8d1d12122284306890305b233ba0b0cb85040a087c3058d1c826f046407181370286052ea768a8e828700141ee91fb12b622e41588b80826f47ec4aa88f71506253c44c812b276a182c64c812fa6a61eb49b0412b87ba47ec4ad88b90562255447b8a830c162dda094d24d0221049e3c286912129048e32984908233038c6388c6b021700140858c6e8223081421e864f08320ac450481911161042e085810da76a30dc29f860b18cd042e59e82050c1610f4633810787c24932071c0e3000a088430580050866088431184330caa201c3f687eb0e7a520408c9371091903de1028b7681c70014110865501c6431440380fb0c16183c2c581bb16262e5c5c98b95040a22aa071c0050442038c07b80fb800a0fdc11040f796420014110860b000a088430780fb178a2ef407b8bd481f7081410f8bd881ef0814862880702824032057c0af054103c60788b3b0f0a2cfa078c78713c103be29e919c80fb001403e4037800a00da076c0050e4103762dd8c6081b319bc34c40d78cd21f3c29040d5800a2f82069c0051a4903060028b80816f4b2415e40b5800a31ba057c8b1239a16ea03ec037161901d60028ca080bf0014586405d8cd22812012c005184d00461a583d32855003e0028cd080130c7486d4005801e002401280dd29da0014109805c80130024138800f800a19dc007845500be00446cd842f051a002403e806f015e01d405a40af801e017c00884551b3601bc002800901aa02d405785ef121a243c48c885f11b222e405b802915d2330465c8643017a07845588e87199102de56d80c118f902d602f8011001e11546cd806f000a002406a80b7016a17ba05bcb4d15b61dc463e40b5923222e448691cd14362d6c1988aa880eb075c69b8074815f0a34217845503ae34dc33a8d9b0cb61d1c3718a3d12f6097c0f7825d040101d64078d95075a037a037c42f07ca0c14069834d0dde389c55a405f8012009402f80b7159d017e02f802501aa169c567405f804a0014623400f80120094037800f01aa1984093805f0876037455488d706b901be3218025024e003c06a8e8b121a4734525924f1605017e004802501ba00145ad8643004a049c0cb80b4804b00240128213000a009402ec21115d10096004807501ae0094007909f0ef603543a383dd082a190c0d98e8b07e6243c48c885f112222e41b6846504520c7416a80b327a5009600780d700ea01bc32c802500ba14bc1ee835b27f61a0418e8329121e246442f88b90e3602bc02f80c1941a3222057ca0d1821017603a806f000a02bc01a80d707ba105401286431d1603ec0d9890f123210e442f88d91172119418e8ac10cb214bc32183810866075c1ad895f00be2b5c56a8175288601740bc80b314ba481202fc28d1ada10cc22b81d724e2017c85787ee80df) (ReplayFast.packedGroup 6 0xec0d186490d3e081422c85dd00aa06642668669037a00cc2c5805b26ae30a465283e5069a344c71383e1096a49648234033837a00ec0d186490d3e106410284590bba01540cc84cd0cd210f408b81ed0f9e4d8c71a894f12b2016c0c0817d239a08744138127148e07cc25d92870066130c25a816c83db13346528d0307ca125438b90fd0e1a416a0dec03b0cd2066422c85dd00aa068c34f859d037a081426681ed042a329468183e5092a28aa10ac64908324d8c3c2894f12aa473447b872b0b72125467841ed807619a40cc84590bba01540d1869f037a192420c820503da4d8c348805a83db133465281ed07ca125487e83e1208906f632482050b16016c9ab8d13081a220202dc419040a10f44a7895912b6473441388b9148e4f4c23180e100b5068e01d820508b2177402a835b033219a40d18d1d035f0f8408841a38cda201c1528d8708aa307c67b81711a0d066601d843d0bba116402a82050c1e339434f8c8108a20a940838cee807706bc0d185dd0cde4bbc22c84c71f0e03f4346860f007606620d7c1a316ee04ae2ce84590bba0154336812b169a14fc5c28655100e08d4218860f1b0e1dec3f68b6316e62dac39680be8257106422c85dd00aa11441528b8526c61e144a7895511f6208c0d781950c1e2d8c0958b72835f0f94392860f0f4a06f45b141a388b2082c056c14b0181022e10580d280bf02b4587808b1552017c22b82a5016a06bc10b8b070092068a0d7c24b1615068e9da8ada815b02b4574822715b60f5c0458aa926a6065411180b50f0e06bc58587ad0346184ca4641af81162aa402f9353044e2b6c10a80ad15d2022c554853f035e2c2a111c0ad15d2089c56d83d70872085c583853f249a088c5854227811635fc55441b7836e3aa451c40ad815a089c05a40ad80be022c55493b515b621c458580490475022e1258b0b0cd2017c056808b1d321e94305860f160e2bcc2ce8a8311e623ec2f084b51605092e302805e815b092c5858ae9087a022c0f4805f23ba49e45878807219a1804056424b80be022c0f491dd043e08ee3058b06811702d40f4805f0476022c111895115d2202c74c86c10eda4d22045c0b500be5154574808b00be02d411d84310f3214cc5838adb0f821814585408b81162c3a11dc0b50476089c574423b80be02d411a8b0f03d211648ee808a846b1954731422f8caa395a113d45500bd088e02f822328aa2ba2111c459298e477210ac5fd160d022e21e84270442085423188b310be22c48e6864f12fe088c5858669011607cc6a184f88447017c2fe8d43160d088621e9278842b0c743278427016a085442f91d309761f6c05982a30e5a2ae47d683251581085e305805e842b22cc1f082b0842705447c34211a9da131a0ffc03b1f0e03f4a6392ef0cde131c30581fe80773e1c07e9353034a1cdc977803b01f6531c22b82cf0cde075c2c580cf0c1637ec0e280a702ce084412c90eb13b20cfa108c2b7067e10bc11785ab082107fe3468199a6a606947c3845703ae066443d8af68333075c2338773260d062e949934d1d3105b6348907282372fa46098bf70a7e302a045c43d1ae501f60128335023605b406a818b008202d40c5807d0116484a0c5c18b067202d40cc8075037335fc15a419987a2034c01b82b51b320e1c0e3866726a606543d681a2831700dc03e808b0672034c15a8d9905d20e1c03a829f03160f643d6838f0ef650ba0b6c20d0237046c012407d867201f209ac42328460ab208ac64f0371022e19c808b00fb11d403e408b866a022c44e87a325a24afc4a69315023600dc239811501aa02d405d8135030606cc5e3816d040104d677f8efd0502393a08ac11b066a022c4a692d10f46227442b82fb022a3a04826828120fd046e19c805e81170ce402f808b06720ad4020408b808208441098429066a23bc19c84470236022c6a38f868117075c42581ff05ea0bec18181351a6e3d6402582350116391c10a81991e5e39641348f3683330bec0cc828104da3caa0ccc1350096066472a4215826a012c0eb82f507060104096821503320774733421583ba39aa0ccc26b03ae0bd417d81350822012c1bc87c31d4904d60eb82f51c42088a08dc20101b606642ca81351e9e458c94c92a502361a848d08f9f05b609ac88c4213866a1cb41148339063a084406a805f01a602ec1af8d848423111c214943c841b202401b41b5947e2daa0d5d3090fa904d608b8595033204d483b812d1e9d04d67408e5b026a3b820ccc1c70ae20702066c3e1001d00f62178411169600f4066819883530304102800e833b03849f8419987fe175a0c9c5ad260105060488254821b009492781c68217140402684ae81cf14cc63e40bf8a1e191424a856d0a4d02d605a80bf167a037463880df0ab6311a06fc0bf167a039c05a80bf167a4ed461b80dd18e20f5c0ce84590cde17743d680a7159e083c0008d3308ae201c862935301be183c0e48dfb0bf21bec62881410e1e3afa06ec0bf167a0374073d4c718d5037605a80bf167a03740868c4681bb06a405a80bf167a4ed433780dd188e21c42248dfb08fe3a6494991e10909037605a810b035502fe05a80bf0c16037463840bf817e081462393d10169037663387d30ea602fc1028c47016a080c56787850fa606a4307866d272a314438b8d870e9e))) (q (ReplayFast.packedGroup 6 0x3cca017c58b1b0e00bc31681cb03a205da091c339259e03fa08dc787050503fe07f811b01161e9434780dd0f0e50ba08dc08b0d1e0f7c06e40eb8f0e03ac3ec41018caa082a07fc3e701fd012e11b87a30096059a07fc339286a10b423f80ff1016034a07fc101067203fca1a84012666038422683ff078a065424f841308fe47fc347880b01821e1c8fd894f12aa4734449811b07e6042208dc1f70cbe49fa084c207033d040634780b481ff0ce423f8339089a50d41ff83c3078a0c3c08080ff059214dc39b815c8203202c19c868f089a50d41ff83c3061e10ac216874f078a0f2c10081c9125503f622693e281ef000c19f40e78872069c1e7834b1c8222c430b88a4817f10641078f43139102c6001920a80e30efc0388804808f262402340a589e64e6201cc03909d6289c2a04065831a42f2022c7170412421a013c647004d00760198d148007007421980a50c0a02c40018337067601140328cc917fe333c5ad889501cd023e2c58691017d019632a860f0e2e1814016803316fa081438680650b161a440dd80e312dd011607d801d814a181419b833b008a023c00e93b526a631f45ff8101199d007619d808f19aa0114052801d0d2218140588cc916b6333c213864f0b3a4d5c3c280d712aa143447b85b909261254091805a811f011419d80a5003a1a4430787170c0a02c4001833703fe023c03280f7040a04ac5be408f8e1a0112032ce7f20ea135c26e906920b6358c8758e70808b02943078605016200b419d80a50c1e32ba01cc4eb007213742678ed480733b2426b9170803b02943368d87066e131c30786050162000c08b80e3003900b60198ce8803b1c5c07e801d0ef212a200ec299005a3ec48438dcd20e6419474280650dd61b0c01c808f105a20ac918887525624dcc24d801d097e19142878a9104ea011481282bf05823c6c292908c81fb1c5c4c487fd008e34cc254802d1f620d5484340e3922e4a0c24640a5866e0cec18e80a481973e1c07e86ba81630cdc19d831d0c160296105814b0261000e0ac800302b6431202ac62910a1008605388bc800f194c6c38ddf0c5e5012001c15902b6182c0a78f8702aa0274048833706761c5c30281d3039e046c66a8007016200843ae800300aa1d4c45e908304ee414202ac33b013a056c0aa814f1f0e0564305860503a6073c08d8cd5000e0cdc04887170162008416281c900aa05c4065816c80431c5c12c80a5194e32d45a88cb70e1a038c3e08dbf187a31d41598020816343ac96386a104aa1dd2003c11b067605640ad80b10392073c302809d0e2e182c0a78f8702aa025c0488fb10e1a001c3b793990212500c2a8863302ee27441ff896c821315347c486330e8a05dc98092fb117a29ca003c33b029e3e1c08d809d1f621c3466a815902b607240e781d30c0a1c5c0aa80550c16025c04883370532045c2558007196a2d445fb8cb726ae1e14213889501ae255463a850d1046114449f87c50e6e1e9429b40079f6204243ee806302e2132445e91a3232e46147ab856d000d04265ad94470212148c28f8f4082370cec0ac815b0392073c0e98605013a1c5c0aa814f00aa182c7c38097066e0c74053842f056625b40b681db269600840b8939902fa046c02d81810ada08145b9418184920814845411b8946029484589f70832118c45891cd0236493c1ea8c828237046c606417d9f62029402d41718eba018c1c7416d812e024439b8bd7032502c60ad8155029e056434680558392073c30280550cda1a4c313862901621cdc0bb840506a60d5c900888d100505660a7809d1f0e1c5c105809d06760562098c0c1011606a400780250262071a0acc80f041206a484340c7851e031c05885170e91049e213805b0c961f3c10080d51b0a0a1c061895914820aba05fc12728aa02fc101805e817f016c09381e90b1a3ec405f82050c9a33543028ccf00b633043e7850f0c16332424a87850b3a2a442df40bf8caa4ab4218822f0fda1dec3968605040a33046648ccf0b3a02fa09ac60b1991049e0f481a900b600dc02f808b0c96082c21486c1267a0fa403a802508fe090c18e833b02b2080406a874f01860a1c798813502f24daa083c6a10971016e0e08127020e32e402d803302f9049e0e0812728aa02d2083c05f020e33ec0e08127016a32e410783e102da322402d8cf70a7e1f046818b6b08ae0a920b6c1c1024e02d49da845116d60a9421e86690252340a093c17116d6531c0b6845906b6029c1ad816d024e083c02f417186b605b4102812682db070430281c1197207bc79281c102da3224953842b1792514c681878719f6060c12b8a8282db05c467d4127816a049c0b6417d8c0a33ea0b6c16d19f6070410f8f2482e3016c0248cf682db07040b68b6b276a322402d832d19ed05b60b683dd00be105421e845d116247345c58cf082db070402f832f06522f24608845528ee17645b582211a05049e22c80a7020f18140e0405b8c16070202ac66d080e0a3414888d1240100ee327841901821814305860f16fa2ddc5b180330b3a4d8c3c2853f265a017c4aa8b4d0f4a083c47b8823102e038c2dc87cd0d2202d426d83e5209100ce019803b087a07a422c820b036606a408380d2806700ec2ee84590cda066402a820503461a7c0198807054a361c2288455191232440b88bf28067) (q (ReplayFast.packedGroup 6 0x9401b820b101e090c04583e9016a1e1c23a80450182071c3fb87f901e61de4879879d093a43fc7c6911d078209cc11e90a480fb009401b83cd009601d49af80c100fa19c40e381e101e61e049f8800f07d202d203ec80108960094022804b00ea001402cc24301ee4402022c045041600dc025881527da01640f086710a9e1ac202cc059001e0114025893301821e0403a40598096011449980c1048201d436f81e1033601f2022c04b006e011403a94ed01821104120820b079a02c43d280b907d202d41a583a31136474c02c40b9809600dc03a94ed0182110404583cd001e0fac0e3835b0cd606a4094405980b2022a058c67102c247649c98455100249fc2fd880f08e20c1c1f486f0808b53b4060824103c2011403ec08b006e0f3402580750f5a1e041d3800f11360fa48e98059a3f602d2022c04b00ea06540cd81f9018100de058807d004a011405c803700be012c9c982fd05f60164007807507aa53b406082051ed2413c823855f038d011602c803700be01f401294ed041602740d4880f008902e602c803700be01f401294ed08aa082c0d492cd1c961b544078e3680fb016401b805f0206030401b805f0162016400180d5009601d400783d7040a293c0e34059816200dc02f8087009601d403e83390172030402c86df26d607840c788950365016605c80c1009601d4058807d006e017c121808707b2112c00180d5050e10fc2148339011610943e7820b063a40a46f588890692049c11280590ce2168c0d981070f0a442c93991070c0e082202cc44b016200dc02f808708520ce4001804b00ea01f4121831d01161f3c05c80c101aa109414383d9205222241a4843f0416049c11281e10f5a225485981b31a66407c3a580588173012c03a80b100fa00dc02f808700060354143843f0852112c19c808b084a1f3c0eb94c70612078420887ad06921c4201bc037017203b4058807d05ba11b40698117009601d41ec8243019a0ad4438867504a207843d6910d262634cc0d9849d220e183410440cd809601d412182dd2052363412880e5018102e601b8117009601d44048089001e033405a806108724604196805b0366043409880d5213e02e4058831d006e2024007804b00ea022405a811700c2033421c918100b604c406a909f0ef6277c20a810d065a06cc23288b310be22c41a581e501ce1854826805b01aa427c3c7877b086628643e9804b00ea078c38e86970d92249c1a28a3d1386047c0f086e50f5a1dac4604131821a012c03a8037022e20240448061016a003c0668439230202c418e84651166217c4588899082a0d2c3e981e30176039c0ef828b051205fc0bd904d0536277c3c4877f0e66248c40888130f56091c1d1410d809601d401b81171012022403080b5065a06cc00780cd0872460402d80b1063a1194459887f10be10543e9872d0fbe1f943a381f5068602ec22a80e703be0aac142817906d2183479c8e1b0a8a10440ba94d6816302c4086811701da022400780cd016a018402580750872460402d865b009601d438d88b3082a0d2c3e98439206a36cc19780d503ea08ca086c0b100be082c0868dc5001d0436058810d29da0012086c08b0c9e043405a80b1001e106c0258075087206a409890ed2156390445982a308f20352098c0b101990436058810c825718040d9410d801e0d6c045864f014e531c06081a925e902c60258075089653540698427021a017c05891c9016a0d2c8fd878712aa224c084410d88965354069864f084e1f3c0258075022e00dc8e480b5069647ec3c3895512b2256c4498827284a0434114838710e2030415a8441032212ec45680d501660a149c8410d8896535406991c9016a03fe02580750f5a1e1c1e9942e81d7012c03a800f0232010438d80b481130464020404b825604c4045864f021a022422280b101aa109402580b5010e11dc1ff87d123f607844aa88f7150606cc30680eb0359012e025808901fe0094221808b0c9e043422280b101aa0a1c212820b069a10a48c48127063a17b411281e102b21cb402c81b326ae1e144aa895711ee220c8f6817903ba36c202cc18f0cae0e247fe82c300b2154a0acc5ed03c20224222804b23120c74214834d0116193c07f8025021a02c406a8287084a00c46c2895512ae23dc44189ad28be0aa43bd81dd045247b4377818f03650226025800f011208140604089852a0222095c1b900950226025800f014e520c0d440618232017a025c04b016a35fc0608061001e022402f81c70b76473445889468113022c6bf80c100c2003c21e804b24f202d2030c04b016a02240458d7f018203fc03091fa8113017c04480371afe030402580b51012034c8fd92d9129e06cc8e6860114960782044c037009602d4012880901a647ec3c389591b16209c06a82190976016c05980888247083402f411d882a0472025c04100be022c6bf80c10bda0784334804b001e0d6c01985b1035d012e1a6808b021a048c2148d7f00960302086c10d07ce003a086c10d00be11641e68119025604c66bf80c0823b02ec08e412b80be1abc45891cd087a2e2c0e3410d841611641f2880f219a029a030c94f239a0432025c83110d60432017c80b029a0ce423f844708fa0ffc0178a5518124bbc091804b0c0a182c30781d3150205940b3919d00c21c5c0e180391f62) (ReplayFast.packedGroup 6 0x3322032c65500090176004810f20c9016625a80088073142c01c8008809f1254004402d8bd218642f34009801200b4657404b808a0012024d3d1000900b601680378c0a0012016c005006e4ed47d8802928a600b41ad860b0ea6271484a4037805a0014640860b1d321e949e8835b138a0f4c6748049285e339a016c00528aa3142014c80b000900260148cef00ca10ec02585dd005a002401b800508b20b346a1805880970024602802d08b200d421d8029083200b4004803708b20b34579804f19de193c55f805d14023f0405f88b116c62efc3bd8179036e337c64080e905d900a6014802d001200dc0028459100e12cc025803500ca10ec1668af3177e01bc43588b314961c545b183dd08ae0a9406f404b801230140148005100e12cc016804b000a201c8668c8107ae00245f38419005a00dc22e88b315e601be0148005100e12cc5df885f006e047434d80df255a3392014c02d0052017a032c009180900a601b805b141a217c45986b4801301940148009015e337a032c05f005b001430280050c1600b2030d0c5000900a65b18029000a002414c92ef2406105c01b805f19de02ec99c864f13ba362c06f8a01140e218c3bd878507ea0f344418ce519a60a9a014c00500120a649779203006e0192004cbbf00c22d8c00284550bb201fc08b8459087a00a401a8009009f00dc677927918a1002621e8419006e10bc6cd804f10d647344588463001233ba027c037143601bc6404029800a11542ec8085005217f40444029887a106401b949508c600a41e6804e8113001445888b3239a474c2dd8089097a336a044c4550bb23382042c037010a22cc42f91d3010e27148718a2e810b021406e8cee810f17f4002404f863a013c6404085806e251a03fc05f177e01f60078075800a11640cb40678c160012030c00525de017c0eb82dd177e019c0308067190210e41eb9181006e00a445991d3000a114c2ec828d19de037c02d8d850e5a25ec06c406788a60014977866f006e11649da9477190207f401a871b032a058a032c807255d01865df80df061a301201bcfb108ae001422c94c700c2029c1528fb1000a4ed464094c7006e1eb4674403787ae0014305803680c300147d893b51902531c22c8035041e018457a853f0c162bc2030d3b51902115c152860b158e0124578405999d217f4672404b86521d9a022c6530b164372020c13f00bd00f6040839d077e51ec9ec403799ca4c4c6774025823602d2011c0e31579003e01182eb1a26008c002802f053a11546cd8a33051a000c18882eb062e10bc063800f01024eac07e8c9119822dcc1ea82050a8d008e002802f053a11546cd8a33051a000c18882eb062e10bc063800f010a38ac4cb81890166009432780370a1e008c25d886311ba010439682d304622a34217803d1a6a182c307860500ca52c401640418c9e12ec43188dd028e14aa01ec00302ca15ac2c6852b04fe1cb41698caf21ca25ba011c02308aa0a3400182eb062e10bc14e8d9b1466031c0078e2b02ca023c0024037862e016a012c2eb062e340c01182eb000a00bc66a8205083211541468003053a366c5198317085e031c00780fd132e06240598a8510be22cc8768ca480470a7422a8d9b14660a34001831105d60c5c21780c7001e02049d58b85000a00bc18b842f05d6000c22a829d1b3628cc1468311018e003c04093ab01fa2d6c5a683d50075003e0ec803c800b00dc002805f001e02d402083e90231003e002805f004607840258075004a003c3c080c101d622c444c812e804b011401280d2808b008c07f81e080470114069804b00ea00dc01183e9016a21c4060800500be0ad48fd894f239a3f940e340458046009600281228047001402f8037079a012c03a800f0872022405a8061082a1184459885f229204aa002c04b00ea001405a834b010e022c2138023008a1f3c012837d018211542208313050a22948f34025804a071c00280b50116082c8fd894f11320164007814b00ce030202cc005016a008c025807500fe1e943d689bd03c100160118045041600dc1e6804b00ea0fa4407800500fa0164012407d809601d401b83e9001e10e4045842704160f340228023000a193c9fc8f5b0f061df403e81b3101e078c16e80ad01aa1cbc30682090e2e46d488f82450f4e24bc17140ad809601d401b83e9001e10e40458427079a0114011800508be22cc00184fb085e06a486d4005801e022c18e800506560df406a80c1035210bc2a3407d809601d401b83e9001e10e4105880f0116193c01183cd0a7e4ffc0f082f70009008e045807d016a012c03a834b004600dc1e69121025501f603e802308aa19c4045820b006e0f341f4800f101e20043d2932d006e0fa4007835b00fa008c6cc80c1038e19ac04583cd0221008e1058037009601d40f0802307d2003c3c080ac8047078403e8045006e0f340258075016a026c007802309f6211c0ce80c08047012c03a80b5009206cc045878708420d2c03e820b006e0f341038109022a223c10088990046476c060409b88b2029a03ec0250eaa00dc025807500fa1e943f8809b016a0fa4002824301ee1a9a04dc35b010e00dc025807507d6026c97f80d480fb01f401280450116082c01b804b00ea203c1f480b50f0e090c05894c703c21de487987ad0f3a448a058c04b00ea)))) (q (q (ReplayFast.packedGroup 6 0x35c28987850c8e02dc286894f12aa05e447d88f71ebe16e463e84930306153401580b4808f0014013858b218a182c302812f00320c746678b7d1a2a348c21e82051a8500ae0aa83e5037d009e07f809f0262006400280ad05ba183c38b868b0d221a140a9815b0c0a182c0138395025e000c08b809b02522524015811501d604f40058047027504f609e8f94801707ac0058873039904f673080cd1f3104ee8019007019a39ba023c7170362072c7268953008d04a6002860f0e2e182c00187530e9e04a2098c0050c1e1c5c34586910c161b6452481bb0251042611c8e4c813f03fc08480050c16183c04f8717007212a436c86dd00c204a6002860b0c0a0064010809b0c1e04bc094813d01d64222092c1250182035476841259dba037c8bc411b8236464477180cd22fd027e002860f0c0a027c084c00502aa073c30280190c16183c4eb812f0e2e029409080eb023a03cc0608f4703ba3f5207fc027000a04bc00c8003069a0f9407f815b013a024430586050392073c4eb873b024a10c407e874f0e2e0484075813b2342460c060919481ff009c1f280050c1e182c30290fd069a04bc00c80050e2e02b407e8039022a1a4407580ff026210c492d8e2d1a8a033471140ff803202b4226800301621d3c09d885681fb1134469943f2619027e00181088133468406f8ee6812b03740048ee0804f0264013801907d610c400280190c4602b2013c099000a1814305860f079a04bc001831d012a04a402d809f0e62009c097800301fa2ddc3c08ba481fb192c027859d01f9009e380802717a9027e094812f0006027c0a780ff16fe08140ac414f825e000c5bb8bdb040a20e207fc003025e06d4097809f0006081434f814e812b07440e980050c0a182c0e5860f012a00640ae8cd5084e006466a864f01fe057c63a8cb51ebe1e146ad88fc82bf006466a864f000602ec0af8c7903361d3c38b900a82bf167402787850b8103fe3278019198a1e1405d80fe82bb0f34001831d083210f4102845d116247348558205087a053c50d815999fa20e45ef414f975a20e4645409583a2074c00286050c16072c30783cd025e2ddc0a7812f0006056404f8b7f16462d3c3d6809482b319240978785264203fa0a7c12f003233545ab8b41084e193c05d87ad0f0a1f24997822c828f4a0c9cb8804827704bc001813a821349646eb810881c7038c002402b8056130a09fc807000904c6001874f025e04fc09481311d0a41940669072827f3bc48cf80cd231500466678b5b198231f45ff80110169026601b8099013a056c0aa814f000a1c5c09f81c9039e182c4eb81470297029409041478e2e04bc00c80eb00061d3c09780191aae422ca238205025104fe0ad8060827b026c00c80030e9e00843a98129235d026601b813d013100ae35686a11e4600aa04cc0050c1e1c5c097860b013200e43488685003202b409f82f905fa200a09fc0050c1e1c5c097860b013200e434884ec827b00143078037186a001401b860f11a61c5c00184c30d42534204cc4ab245e026208dc11b22ea0354766411b81be046a09dc129026308140da412f803253b40564095817602541f08e188257036473e41298032000c5db825300b5046608c8e7c824f46744eb816682430484093905b018241a2093c0dd01a6415a092c3e5069a1cec1fe82ba824745848a880c722b1020e041883d073104868339059018e41d208fc059231904767ed907482233b3c0608eda815702ac0884119a0ea002482c4115822a046208dced901823b8a08cce791cfe031c73d40e9840603a2086c3c90219045608a905b019a41a208ac0d90012415a044c20f011104462988518811f023c551410f8d220012086c8d3078d042e30780048207004c2574045a732375c0b2401980060014081801927a22f8a00cc10300960014022880b0031040e025805b008a0c7408582870e6250644ab88830205042e002880b000a000c74c844b285a1e943288bd90f0a50bc1e683df08f610a405a40c39dd2468c06a91968033016c9e89293285a1d5431d86510186108c00c81e710ba218c443888305de29bc652822b0d8202d200cd3d128aa0062084d0f902bd011619c8003021200140228b8f28aa182c60f805b283602d2084c005067204244768c28821300149e88005000601143a74107809e461a081c4232895040637e8e14816f02dc9b140ff83aa0f340d540fd8aba12f207bc66d000903ce7e981dd1e8103b606980c722fd03ae95c8205264103a61078b528013137c004408d811a0022073c57b001103962b6800881bf137400440dd89b6002206cc4d90011035626b800881a7135400440cd89a60022063c4d1001103062678008817f138400440bb8e1a0022042c4fd0109011e9e3804681731b4c08540b1854a0012032c065280d02be2b4861b0ac902b619f80030689029e0538e7f20ea04947b740a7814e3e740908ede814f04ec972402b8fda00ac3f3408f840a2b8a044c20316b5021630591e480ff194c0024023841601fc2c680090e1a082c03f80230d22074c41f916900fe082c3488023107e150c0e49087010a073c0a88157027a022478181dd1f5d022e22d91468113422c0f58fa4810b01fc10980238416040421993f3041601fc348858b149216340048605004501fe862820a80df1c5c01c401d803a) (q (ReplayFast.packedGroup 6 0x3b2c06c9172802b005400480c71dad015627f89d6809f002c09740238046034c06e8fd080473f540608fd2800f008c38b8006805b044406f80d522ed008e005800300ce00b2003c00b000600dc0228067024200e400381c902924eac0118037003a028c02d402d824e008e07b816c8037002c00180232281001e005806700aa00dc04b801b000e12aa00dc01d039e002c0bd805b009e02ec07940178ea600940104015a32a0334773400b802a01a438b801700d6000c034808501fe016c016810f003601d40058079015605f409d808b225101e600b8069021e006c0e980758e2e0012035c01701fe02bc9b8845500d61d3c0588075005901ae07f8017015e4dc403e802c80a34cfc098402d81fe016c0a68cc10a1e00b45ad866b002e1d54034856b002a006c01b8ccf00b21584472806700b6332407786450b3a387c454401b810a01a403c40178036005604280ff00d2000c0338037095212ac35286a3002e16bc00a401b80a205540a680ff00b60214034801b021e00140a8805d00ce00dc0e780970392024400e81390145006e0428069003501460428069000601ac01b805080d7039407f80af00ce043c0018069010a05340a980a902aa016c035800502a200dc0e4801d03f6028e075810680d702140a080690006045c08a80a302a204f406380ed1ed640dc786905f05ca01ac07c86ec827b3c3c292905681db031c09e8f6a8157050483980c720c900560a980e5002902a635586a1095212b42e18015802a004c28c938c810b054c072808501561aac01980a881d3421c0748e848153043c0ab80a900d20554002408582aa03b4054815700d2043c04286ad00660012042c03700ce043c054815700d216bc00f9259000b001404280c701b23b420aac0690e2d04ce02c8004823b333c1bf80b481db18e408780690e2e39142018003081211f40ab80691a9e075c05480eb01d3002483240a981fe01a400184c5233a42f402985450d46053c05581530b8618e4201840f09e20b4c87c40859dd603348c3400f801e043c03381c90db24aac03740218042021406e80c1232d02168ba80d32309018e898913301a644ba023c0450071008e89c80c7226100868d180ed2321003e0c5810f001e1c5c01c80670db1003e0878021001e008c38b80b7021e4d5402382fb0582074c4c54047804602a44c0818b001e1c5c01581cf016e043c08e8063018e44e40238f4480c73cfc89880478266017a011c00f016e062c0878023008e260438b8120808f419c0238e7d20b2036404290748047003c0aa81fb00520222007c037021e1c5c0c580e90072073c087800f004301843a7400fa6a6063438b818b021e03a40908039001e1cb40188717015e043c03381d300c600a4011800301d6468c8a08021238a2882007c02325c21c5c0c5810f01d200e43968031015e055401480cb00ce026c0e9806314ae10bc1c68d53001e1014535418d8e2e062c08780e9012200e20c5c10f006e130c03087dc83133aac8a740e9809a4a82047c0e9011d027e04f921c8303141402f417f805211fa0bec45b22ae3cea077ccc9009e016a002c0ef000904a60948004805700ac0024085810a00120bdd233000900be0178004800f001c002405580aa00120bcc18b0009050e0a1800482eb123400241719d3200120b6cd870009058e9df800482c342b4002415fa8aa00120aed0dd000905360a6800482b74c6c0024159a52600120aac6870009054e3428004829f194400241358cde001207dc6930009039634580048197016c0728cc0815f3c8c01187dc805b35fc0164083809a00e2016c45701f63354a3b808315ee1e940028ccf26a6065466084270c1e016401688fd23a64d8c09a408398fa001406580970106333c660860f04221c5c02c87ad0fe2466476d860b017e02ba0a0d07f1e26149482d40798dfa006e928800300f2006a097c00300890136001804d028102be333866f03ae115c7c3935301c206540d2802d1202209405785630eaa143440188050d1a04ba05bc0b700bd0506029816681df3b740779193024a02fc8cd86d31bb61c64379848c81df182c76e9073029e05048bc80ef00be04b47a5414f80061a146c3860b1dba05048bc90eb23ca093a0a0c0090e2e466a09ec55f20be031c840413ba27e031c89b4131851a1604188412f8ee65312094c80b1215002e1c9800a81ff162c00240f5821e462a005c1c9001500fe00286912365002e27781510006045c01f86ff00d2028c07a80ff1f46402c00281d302821a4470788f105ba0e5400540ff818e03fa07ac1511f2e40140019135022e074c0a08e0f01ea455207fc003022e3e6c89e900903a60504707915d01eb0b741ca845b0015028e82e907f018e41aa01fc15702a200fc034c58d000900fe07f8069039e00fa034c069018e01ac7d140699f3601a488a403f8006045c07f8129228a3d547d1911b20163f7c01f80a305c2086c0b58819265241fca2380f48253031c89e8267222903fe00191352222099c8c140e78006059a06bc0d701ce465406091a081cf0374063918e81af460c8b980d322f902de073805a813f080c0da40898112017a023ce7d019a419a019ce3b000900ae3488120804f39e406e8e7e8033037c82d4003808e001401386530b164314305812f0032000c0198b5b19922edc66a859d084a) (ReplayFast.packedGroup 6 0x56c07d839300ce00c401687fd13120f2469992c7007900b603384ef005900f6085805c80630024044402d80ba1de4963402980fe03dc07d401f803e1c5c0a5401f8e2e0062004c02d003e0024014812908fe10ac1a0402f807e005a016c00907ce00dc0bc401f8062074c025802c8013012400a84470216019c01b8009005e010c087944f0ea600f46bf83e7008203f4713801f0632073c027403d8086043c0338447289e1d4c99a8009005e0054085803d02c2011c0e782ff009f009484a810b01763d5c0ee8fe0808f019c087810b006e038c00fc753021e007c29e804f008e02ec7ab805f025a3ba2023d08320de0364742401f8ea6045400f8046809f4b74078808d04063a1201ec4470086043ca279335002a00dc0e481cb02e200f46998108808f02ec8cb9185019a3ba2021c00900fe057200fc01f25b900be0258009805e002419a81628013002408580b70e9e036c02190771e22487405e805a8087042c2c94009888e042c0338593001210ac19a91ff051a0b2c02881d300dd00263a7810b0b26111c033803701ee1c5c0a38043013e002402a80d6808700a407b8447028901061ff8de4803f080c07840058216001200bc017003d00fe085803700d61bdc00c4017802e035405f9068804f07c475782792281006608c8019004d007e833812b20e9004e00f8013095e12ac352852d109100ee7f38feb01a63fa2011c347070a02b2010c02301ee114401085f30bf2040440240218046114407b803b0042072403390eb039607140d88061007e171436e879b130a1d7c4a98040807f018407b838f0176030c96e80a700e23932011c0370042072403390eb0396008c25786a10085008e033802121d6072c011803b0392098472693d913de0bec02040238042019c029919d095e1a940b9803f0045010e4e68e4c807f019c25781c921d613c404081cb1c9900ee01081c900ce039c02984af0d4a05cc8ce800302ca01ec278802381ee14d2010c1c9255600e200cc119017e006200bce7f01a639ea008c123007e030406e915a801f042c38b80230042019c08580030086024400790eb258e1a849be848e801f010c0e481cf0046008400880370216002c00780170292096401d80d700b6148c7a080d31e7900ee0858037009d005e085803700ce00440108023008607240058003008a4eac005800300c6048401f803b00c2005c0af8056801f002c00180472756003c0278063024200fc01d804b00af4ae48458f9503d6400a007c00b0006003a023c00b00060524023800f801e02bc23f813700c6048401d80ca808f002c001804f02f6018c090803f0c66145439b817726020ffc20291eb26a211dc075826f219d010e005810b006e000c023810b00ce0084011800b0006059402186a11a82359a021c00b009a12ba01fd15301a6453a01dc18908b6034c8a9402382161c5c01080230063000c0bf40238042019c085800b0006008c8758127009a044c00e80e702ca02cc06482c9006207541c592df030d0076033810b0016013408990eb006e073c274838f013602d4660801d199e060c02c80a0804735fc0108011006e042c00580030046073c0e4810d00c6048401d814901d603ca01dc03b01a64c8480081eb1f2500ee8a990031f2a116c0f58b5a804700dc085800b000600e44698cbe8043019c001810b0016008409381d3004500b603380030216002c09381650e2e00e48d881588043012c033810b005a43ac010402d8016074c0738003021600dc0168545007d00b600581d301ce02cc010802d006300dc04d8067023a0072016c10b0016074c07380670b8a0744001816501c202cc0e583cd006e0f94032839126a2007401686490eb200ec5c2402d803a31f46678aef16b5008e01b803e8023124c008802183a6015a008c00b092600840118259019224f402b8037000602440e781c902921cdc9d58177260231341ff84050816026c23b8c4b0021008e02d810b006e008402780dd0182147c38b91948043042c005803700060114005802101ce01a428d810b01be03042498023023600b473480430d9616dc46188530062072c736816b030a0d6c1b4823f1d1900c6734800300160594073851b03aa3aec03d84c102d2033a016c00b0216008424980230236037c06081d11d76124c00580390d9e1c643df802c804700840858493001601a407380d100ce4a14092402180d2146c08580dd0182124c03380370016074c04881cf0392013c38b8023200e456c0b584c1004203740608717000644ec8ad872d0062002c03a8061250a1d4c94391c504c6444a034c10b001e00dc005800300d2011403ac0dd0182466a034c10b001e1b3c705871902e9015e001800b006e042c01fc047002b042c38b4009802a002401f8ed71dc2034c773403f807e02fc06a9194807f468406c918e802b0024005803f0e2e00542c9809300ae01a403a800b0a7a01e47a4812d00bd01e606c829680af03940a990d900ae174c29681050c721a940b780370b5d01d683580d920fd01a67ef80d91fad00fe0878ef0801301a438b8075021e3bc4004803e80eb1c5c0348095013101a603580690e2e460a034c0691d9601d404390eb0e124cfc06240758066174403a8eec80d301ac0344075922e1ef2035c03700ce00ce01992590d42040a034c0bf01ea45f200ac0152306))) (q (ReplayFast.packedGroup 4 0x3a12003c0030016000408593530025000e000810b0012003c00b80190072001c006800302ce020c06486bb01d500360068016800f042c0338009095601340034019802e042c01b801c802f042c000802e801f042c0008067006e003c00b80330031003e00d800f0019006e0858037003641d400ec917025e042c48e80308037006c0859075006200849a9401b8216019c0018001007243ac013806c800307240004013821e002401b8035011e038c0994011a10e0364839400d8012001e9a98088800300449a98007006e042c0879399005a00dc08593990012004401a8007021e074c0e7806726a602e4963933721d602241c7803b001a01cc03b8013000234cc3f88451027e008c810802503023dc2009c5df1429004600481d3013a1c5c00e8037001e002c0018007008a006c015801108b600246608ccf04fa047a003c007002604d45264013821600a400f8037007a01fc01f806703a6054c0188041258e34cc78e807725d2004a020c0370e2e4e6402e403f8286001a01ec029003e164a014c037003e019c085802900aa0294016c717021600240448120803f001c04e800f29da00b2003c01f00120274003402d805a002c83e402d80161c5c00480eb2349007e0049353011200b401b807f029e042c0728055003d00b69a9803701ee) (q (ReplayFast.packedGroup 1 0x5400181cb00020682002c015000e000400240078006042c9554003802a00040858003021e001c00480e9021601aa004c0070006043c000810b0022) (ReplayFast.packedGroup 0 0x810f0006042c38b80208003019c085800521d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40412 : (runProg 6 (evenMask 217) (s40412,get4 s40412 0) p40412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h56 h60 h64 h76 h80 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3260 u125 125) 127),Z7353,(R u1 Z3 1)⟩,⟨Z776,Z4463,Z776,Z776⟩,⟨(R u93 Z1486 93),Z5542,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6462,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩⟩,⟨⟨(R u65 Z128 65),Z3530,(R Z7475 u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z1009 20),(R (R Z4679 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1658 u80 80),(R (R Z5668 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6788 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z331,Z3721,(R Z7577 u64 64),Z331⟩,⟨Z1183,(R Z4878 u103 103),Z1183,Z1183⟩,⟨Z1860,Z5809,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6918,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4034 u56 56) u120 120),(R Z7747 u64 64),(R u14 Z477 14)⟩,⟨Z1349,(R (R Z5303 u56 56) u120 120),Z1349,Z1349⟩,⟨(R Z2053 u56 56),Z6146,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2952,Z7087,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,(R Z7408 u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4531,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5570,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2307 45),Z6538,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z194,Z3578,Z7495,Z194⟩,⟨Z1108,Z4775,Z1108,Z1108⟩,⟨Z1749,(R (R Z5698 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6812,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z358,Z3773,Z7625,Z358⟩,⟨Z1203,(R (R Z5218 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6950,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4236,Z7803,(R Z536 u12 12)⟩,⟨Z1381,Z5445,Z1381,Z1381⟩,⟨(R u45 Z2096 45),Z6250,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2996 u124 124),(R Z7151 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R Z7432 u80 80),(R u1 Z43 1)⟩,⟨Z936,(R (R Z4576 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),Z6658,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3635,Z7517,(R u14 Z264 14)⟩,⟨Z1134,(R (R Z4822 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1800,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6834,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z374,Z3858,Z7661,Z374⟩,⟨(R (R Z1250 u84 84) u120 120),Z5247,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨Z2777,Z6995,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z593 76),Z4333,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1407,(R Z5473 u103 103),Z1407,Z1407⟩,⟨(R Z2162 u44 44),(R Z6330 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3061 60),Z7206,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R Z7450 u80 80),(R u1 Z90 1)⟩,⟨(R u20 Z993 20),(R Z4624 u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1629 u64 64),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u45 Z2383 45),Z6742,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z300,Z3679,Z7542,Z300⟩,⟨Z1154,Z4850,Z1154,Z1154⟩,⟨Z1837,(R Z5766 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6858,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z402,Z3984,Z7706,Z402⟩,⟨Z1315,Z5270,Z1315,Z1315⟩,⟨Z1998,Z6062,Z1998,Z1998⟩,⟨(R u127 Z2828 127),Z7054,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),(R Z4392 u103 103),(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5499 u56 56) u120 120),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2210 u44 44),Z6386,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3196,Z7280,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3294 127),Z7365,(R u1 Z11 1)⟩,⟨Z785,Z4487,Z785,Z785⟩,⟨(R u93 Z1491 93),(R Z5551 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2279 108),Z6482,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z141,Z3540,(R Z7480 u80 80),Z141⟩,⟨(R u29 Z1050 29),(R (R Z4694 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5676 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2469,Z6794,Z2469,Z2469⟩⟩,⟨⟨Z343,Z3738,Z7583,Z343⟩,⟨Z1190,Z4887,Z1190,Z1190⟩,⟨(R u108 Z1864 108),(R Z5821 u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2628,(R Z6934 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z489 76),Z4196,Z7761,(R u76 Z489 76)⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨Z2069,Z6186,Z2069,Z2069⟩,⟨(R u60 Z2961 60),Z7093,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R Z7412 u80 80),(R u65 Z30 65)⟩,⟨Z883,(R (R Z4537 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1527 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),(R Z6567 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z7501,(R u65 Z221 65)⟩,⟨Z1117,(R (R Z4780 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1759,(R Z5709 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z6818,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z362,Z3816,Z7637,Z362⟩,⟨Z1209,Z5226,Z1209,Z1209⟩,⟨Z1946,Z5919,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6957,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4247,Z7810,(R u76 Z542 76)⟩,⟨Z1385,Z5449,Z1385,Z1385⟩,⟨(R u109 Z2121 109),(R Z6298 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3007 60),(R Z7166 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,(R Z7436 u80 80),(R u65 Z63 65)⟩,⟨Z962,(R Z4590 u103 103),Z962,Z962⟩,⟨(R u93 Z1582 93),Z5606,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6678,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z277,Z3642,(R Z7521 u64 64),Z277⟩,⟨Z1138,(R Z4830 u103 103),Z1138,Z1138⟩,⟨Z1815,(R (R Z5734 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z380,Z3864,Z7680,Z380⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨Z1970,Z6014,Z1970,Z1970⟩,⟨(R Z2781 u120 120),Z7004,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4340 u103 103),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1411,(R (R Z5477 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2170,(R Z6343 u80 80),Z2170,Z2170⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7235,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R Z7455 u80 80),(R u1 Z100 1)⟩,⟨(R u20 Z997 20),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1637,Z5638,Z1637,Z1637⟩,⟨(R u45 Z2395 45),Z6755,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z310,Z3686,Z7552,Z310⟩,⟨Z1161,(R (R Z4855 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1848,(R (R Z5775 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6871,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z4001,(R Z7722 u64 64),Z406⟩,⟨Z1327,Z5278,Z1327,Z1327⟩,⟨Z2002,Z6082,Z2002,Z2002⟩,⟨(R u49 Z2895 49),(R Z7071 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,(R (R Z4406 u56 56) u120 120),Z724,Z724⟩,⟨(R u76 Z1451 76),Z5523,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2214 u44 44),Z6402,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3206 u125 125),(R Z7299 u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R Z7399 u80 80),(R u1 Z18 1)⟩,⟨(R u14 Z792 14),(R (R Z4498 u56 56) u120 120),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5555 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u108 Z2289 108) u124 124),Z6498,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩⟩,⟨⟨(R u76 Z172 76),Z3564,(R (R Z7485 u64 64) u80 80),(R u76 Z172 76)⟩,⟨(R u93 Z1077 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2478 108),Z6800,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z350 u103 103),Z3760,Z7592,(R Z350 u103 103)⟩,⟨Z1195,Z5208,Z1195,Z1195⟩,⟨(R u45 Z1885 45),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6938 u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z505,Z4218,Z7773,Z505⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨(R Z2078 u103 103),Z6202,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2979,(R Z7127 u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R Z7421 u80 80),Z35⟩,⟨Z927,Z4545,Z927,Z927⟩,⟨(R u93 Z1533 93),(R Z5590 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),Z6586,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3614,Z7507,Z244⟩,⟨Z1121,Z4803,Z1121,Z1121⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6823,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z366,Z3821,Z7644,Z366⟩,⟨(R u20 Z1218 20),(R (R Z5231 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1954,Z5962,Z1954,Z1954⟩,⟨Z2754,Z6966,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z546 76),Z4318,Z7835,(R u76 Z546 76)⟩,⟨Z1393,(R Z5456 u103 103),Z1393,Z1393⟩,⟨Z2136,(R Z6306 u80 80),Z2136,Z2136⟩,⟨(R u127 Z3037 127),Z7185,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R Z7441 u80 80),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z4600,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5613 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2356 109),(R Z6716 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z289,Z3649,Z7526,Z289⟩,⟨Z1142,Z4836,Z1142,Z1142⟩,⟨Z1821,(R (R Z5743 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z6847 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,Z3874,Z7689,Z386⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨Z2785,Z7012,Z2785,Z2785⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4356 u56 56) u120 120),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u20 Z1415 20),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2176 108),Z6351,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7248,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R Z7459 u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z1001 20),Z4656,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1645,(R (R Z5648 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6779 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z318,Z3696,(R Z7556 u64 64),Z318⟩,⟨Z1172,Z4861,Z1172,Z1172⟩,⟨(R u108 Z1852 108),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2591 49),(R Z6877 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4010,Z7735,(R u65 Z446 65)⟩,⟨Z1333,(R Z5287 u103 103),Z1333,Z1333⟩,⟨Z2034,(R Z6111 u80 80),Z2034,Z2034⟩,⟨(R u113 Z2928 113),(R Z7079 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u13 13),(R Z4439 u103 103),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u29 Z1472 29),Z5527,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2223 108),Z6418,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3242 127),Z7308,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7403 u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4522 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2302 45),Z6518,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z180,Z3572,Z7489,Z180⟩,⟨Z1095,Z4771,Z1095,Z1095⟩,⟨Z1734,(R (R Z5689 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2497 49),Z6806,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z354,Z3764,Z7607,Z354⟩,⟨Z1199,Z5213,Z1199,Z1199⟩,⟨(R Z1920 u103 103),(R (R Z5843 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6944 u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z530,Z4227,Z7785,Z530⟩,⟨Z1368,Z5437,Z1368,Z1368⟩,⟨(R Z2082 u120 120),(R Z6234 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2991,Z7139,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R Z7426 u80 80),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R Z4558 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1554 29),Z5596,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6614,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u14 Z255 14),Z3619,Z7512,(R u14 Z255 14)⟩,⟨Z1128,(R (R Z4809 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1783,(R (R Z5721 u56 56) u120 120),Z1783,Z1783⟩,⟨(R u113 Z2518 113),Z6829,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z370,Z3833,Z7652,Z370⟩,⟨Z1235,(R Z5239 u103 103),Z1235,Z1235⟩,⟨Z1961,Z5978,Z1961,Z1961⟩,⟨(R Z2760 u56 56),Z6989,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z551,Z4325,(R Z7845 u64 64),Z551⟩,⟨Z1401,Z5462,Z1401,Z1401⟩,⟨(R Z2157 u44 44),(R Z6314 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3044 127),(R Z7194 u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R Z7445 u80 80),(R u65 Z71 65)⟩,⟨Z988,(R (R Z4607 u56 56) u120 120),Z988,Z988⟩,⟨Z1606,Z5623,Z1606,Z1606⟩,⟨(R u109 Z2361 109),Z6725,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z296,Z3672,Z7535,Z296⟩,⟨Z1146,Z4842,Z1146,Z1146⟩,⟨Z1828,(R (R Z5757 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z395,Z3878,Z7697,Z395⟩,⟨Z1304,Z5263,Z1304,Z1304⟩,⟨Z1983,Z6050,Z1983,Z1983⟩,⟨(R (R Z2808 u56 56) u63 63),Z7029,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4382,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5490 u56 56) u120 120),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨(R Z3181 u64 64),Z7262,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R Z7465 u80 80),(R u65 Z118 65)⟩,⟨(R u20 Z1005 20),Z4667,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1654,Z5656,Z1654,Z1654⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6783 u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z323,Z3715,Z7568,Z323⟩,⟨Z1179,Z4869,Z1179,Z1179⟩,⟨Z1856,Z5800,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6896,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,(R Z4020 u103 103),(R Z7740 u64 64),Z459⟩,⟨Z1342,Z5296,Z1342,Z1342⟩,⟨Z2041,Z6126,Z2041,Z2041⟩,⟨(R Z2942 u125 125),Z7083,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z771 u80 80),Z4452,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5534 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,(R Z6446 u64 64),Z2235,Z2235⟩,⟨(R u127 Z3246 127),Z7312,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3261 u125 125) 127),Z7356,(R u1 Z4 1)⟩,⟨(R u14 Z779 14),Z4469,(R u14 Z779 14),(R u14 Z779 14)⟩,⟨(R u93 Z1487 93),(R Z5543 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2273 108),Z6470,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3531,(R Z7476 u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z1011 20),(R (R Z4680 u56 56) u120 120),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6791 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z332,Z3722,Z7578,Z332⟩,⟨Z1184,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1184,Z1184⟩,⟨(R u108 Z1861 108),(R (R Z5812 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2616 113),Z6926,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4035 u56 56) u120 120),Z7754,(R u14 Z478 14)⟩,⟨Z1350,Z5305,Z1350,Z1350⟩,⟨(R Z2054 u56 56),Z6150,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u60 Z2957 60),Z7089,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3333,(R Z7409 u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4532,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5572,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6546,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,Z7496,(R u1 Z195 1)⟩,⟨Z1111,(R Z4776 u103 103),Z1111,Z1111⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6813,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z359,Z3810,Z7630,Z359⟩,⟨Z1204,Z5220,Z1204,Z1204⟩,⟨Z1940,(R (R Z5858 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6951,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4238 u56 56) u120 120),Z7805,(R Z537 u12 12)⟩,⟨Z1382,(R Z5446 u103 103),Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z6270,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2998 u124 124),Z7158,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R (R Z7433 u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),Z4583,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1567 29),Z5602,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6666,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3637,Z7518,(R u14 Z267 14)⟩,⟨Z1135,Z4826,Z1135,Z1135⟩,⟨(R Z1812 u103 103),(R Z5730 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),(R Z6838 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z377,Z3859,(R Z7666 u64 64),Z377⟩,⟨(R Z1251 u120 120),Z5249,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1967,Z5998,Z1967,Z1967⟩,⟨Z2778,(R Z7000 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z594 76),Z4334,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1408,Z5474,Z1408,Z1408⟩,⟨(R u108 Z2164 108),(R Z6334 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z3067 60),Z7207,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z7451 u80 80),(R u1 Z91 1)⟩,⟨(R u20 Z994 20),(R Z4625 u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1630 u64 64),(R Z5630 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u45 Z2384 45),Z6743,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z302,Z3680,Z7543,Z302⟩,⟨Z1155,(R Z4851 u103 103),Z1155,Z1155⟩,⟨(R Z1839 u44 44),Z5769,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2574,Z6860,Z2574,Z2574⟩⟩,⟨⟨(R Z403 u80 80),Z3989,Z7707,(R Z403 u80 80)⟩,⟨Z1321,(R (R Z5273 u56 56) u120 120),Z1321,Z1321⟩,⟨Z1999,Z6066,Z1999,Z1999⟩,⟨(R u127 Z2831 127),(R Z7068 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4401,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨Z1440,(R (R Z5504 u56 56) u120 120),Z1440,Z1440⟩,⟨(R Z2211 u44 44),Z6394,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3198,Z7285,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3300 127),Z7383,(R u1 Z12 1)⟩,⟨Z786,Z4491,Z786,Z786⟩,⟨(R u93 Z1493 93),Z5552,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6486,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩⟩,⟨⟨(R u20 Z147 20),Z3542,(R Z7481 u80 80),(R u20 Z147 20)⟩,⟨(R u29 Z1051 29),(R (R Z4695 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5678,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2472 108),Z6795,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z347,Z3756,Z7585,Z347⟩,⟨Z1191,(R (R Z4890 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1867,(R Z5823 u103 103),Z1867,Z1867⟩,⟨(R u60 (R u20 Z2637 20) 60),(R Z6935 u80 80),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4203,(R Z7762 u64 64),(R u76 Z499 76)⟩,⟨Z1355,(R Z5423 u103 103),Z1355,Z1355⟩,⟨Z2071,Z6190,Z2071,Z2071⟩,⟨(R u60 Z2962 60),(R Z7094 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z7415 u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z894 20),(R (R Z4538 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1528 93),Z5587,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),Z6570,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,Z7503,(R u65 Z227 65)⟩,⟨Z1118,Z4782,Z1118,Z1118⟩,⟨Z1760,Z5710,Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z6819,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z363,Z3817,Z7638,Z363⟩,⟨(R u20 Z1212 20),(R Z5227 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1948,Z5935,Z1948,Z1948⟩,⟨(R Z2731 u125 125),Z6960,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u76 Z543 76),Z4314,(R Z7811 u64 64),(R u76 Z543 76)⟩,⟨Z1388,(R (R Z5450 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u109 Z2122 109),(R Z6299 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3008 60),(R Z7171 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,(R Z7438 u80 80),(R u65 Z64 65)⟩,⟨Z979,(R Z4592 u103 103),Z979,Z979⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5608,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2337 45),Z6682,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z283,Z3644,Z7522,Z283⟩,⟨Z1139,Z4831,Z1139,Z1139⟩,⟨(R Z1817 u103 103),Z5736,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6843,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z382,Z3866,(R Z7681 u64 64),Z382⟩,⟨(R u29 Z1255 29),Z5253,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6018,Z1971,Z1971⟩,⟨(R Z2782 u120 120),(R Z7008 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4344,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1412,(R Z5481 u103 103),Z1412,Z1412⟩,⟨(R u108 Z2173 108),(R (R Z6346 u64 64) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7239,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R Z7456 u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z998 20),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1639,(R (R Z5639 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u45 Z2397 45),Z6758,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z314,Z3689,Z7553,Z314⟩,⟨Z1167,Z4857,Z1167,Z1167⟩,⟨(R u108 Z1849 108),Z5777,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2578 49),(R Z6873 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4005,Z7725,(R u1 Z408 1)⟩,⟨Z1328,(R (R Z5281 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2030,Z6086,Z2030,Z2030⟩,⟨Z2916,(R Z7072 u80 80),Z2916,Z2916⟩⟩,⟨⟨Z729,Z4427,Z729,Z729⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5524 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2215,Z6406,Z2215,Z2215⟩,⟨(R Z3207 u125 125),(R Z7301 u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z7400 u80 80),(R u65 Z19 65)⟩,⟨(R u14 Z793 14),(R (R Z4499 u56 56) u120 120),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z6502,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z174,Z3566,(R Z7486 u80 80),Z174⟩,⟨(R u93 Z1082 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,(R Z5685 u103 103),Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6801,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z351 u103 103),Z3761,Z7599,(R Z351 u103 103)⟩,⟨Z1196,Z5209,Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6940 u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4220,(R Z7775 u64 64),(R Z510 u78 78)⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨(R (R Z2079 u103 103) u120 120),Z6210,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2982,Z7128,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R (R Z7422 u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z928,Z4553,Z928,Z928⟩,⟨(R u93 Z1535 93),Z5592,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),(R Z6599 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3615,Z7509,Z247⟩,⟨Z1122,Z4804,Z1122,Z1122⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6824,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z367,Z3823,Z7646,Z367⟩,⟨(R Z1225 u56 56),Z5235,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1956,Z5966,Z1956,Z1956⟩,⟨(R Z2755 u56 56),Z6974,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z547 76),Z4320,(R Z7836 u64 64),(R u76 Z547 76)⟩,⟨Z1394,Z5457,Z1394,Z1394⟩,⟨Z2145,(R Z6307 u80 80),Z2145,Z2145⟩,⟨(R u127 Z3038 127),(R Z7188 u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R Z7442 u80 80),(R u65 Z68 65)⟩,⟨(R Z984 u84 84),Z4602,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1593 93),Z5615,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6719,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z292,Z3651,Z7529,Z292⟩,⟨Z1143,Z4838,Z1143,Z1143⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6848,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z389,Z3875,Z7691,Z389⟩,⟨(R u93 Z1292 93),(R Z5260 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R Z7015 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4361,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u60 Z1417 60),(R Z5486 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2177 108),Z6354,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3158,Z7251,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3469,(R (R Z7460 u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R u20 Z1002 20),(R (R Z4658 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1647,Z5653,Z1647,Z1647⟩,⟨(R u109 Z2421 109),(R Z6780 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z320,Z3707,Z7559,Z320⟩,⟨Z1175,(R (R Z4864 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u108 Z1853 108),Z5796,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2602 113),(R Z6886 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4012,Z7736,(R u65 Z447 65)⟩,⟨Z1335,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1335,Z1335⟩,⟨Z2035,Z6114,Z2035,Z2035⟩,⟨(R u113 Z2933 113),(R Z7080 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u13 13),Z4443,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u29 Z1473 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2224 108),Z6426,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3243 127),Z7309,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R Z7405 u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4524 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5566,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),Z6522,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3574,Z7490,(R u76 Z182 76)⟩,⟨Z1102,Z4772,Z1102,Z1102⟩,⟨Z1735,Z5691,Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z6807,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z355,Z3765,Z7618,Z355⟩,⟨Z1200,(R Z5214 u103 103),Z1200,Z1200⟩,⟨Z1924,Z5845,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z4231,(R Z7786 u64 64),Z531⟩,⟨Z1370,(R (R Z5439 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2083,Z6238,Z2083,Z2083⟩,⟨(R Z2993 u124 124),Z7140,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R Z7428 u80 80),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R Z4559 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1555 29),Z5598,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z6618,Z2329,Z2329⟩⟩,⟨⟨(R u14 Z261 14),Z3620,Z7513,(R u14 Z261 14)⟩,⟨Z1131,Z4811,Z1131,Z1131⟩,⟨Z1787,(R Z5725 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2519 113),Z6830,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z371,Z3854,Z7654,Z371⟩,⟨Z1241,Z5240,Z1241,Z1241⟩,⟨Z1962,Z5982,Z1962,Z1962⟩,⟨Z2768,(R Z6991 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z555,Z4326,Z7846,Z555⟩,⟨Z1402,Z5464,Z1402,Z1402⟩,⟨(R Z2158 u44 44),(R Z6315 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3049 u124 124),(R Z7196 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3428,(R Z7447 u80 80),Z87⟩,⟨(R u20 Z990 20),(R (R Z4608 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1623,(R Z5625 u103 103),Z1623,Z1623⟩,⟨(R u109 Z2363 109),Z6726,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3674,Z7536,(R Z297 u78 78)⟩,⟨Z1147,(R (R Z4845 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1830,(R Z5761 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6854,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z398,Z3879,Z7699,Z398⟩,⟨Z1307,(R (R Z5264 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1984,Z6054,Z1984,Z1984⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7030 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4386,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1424 20),Z5492,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2187,Z6370,Z2187,Z2187⟩,⟨(R Z3182 u64 64),Z7266,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3512,(R Z7466 u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z1006 20),Z4668,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1655 u80 80),Z5658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2457 u44 44),(R Z6784 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z325,Z3716,Z7570,Z325⟩,⟨Z1180,(R (R Z4872 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1857,(R (R Z5803 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R Z6900 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4030,Z7742,(R u14 Z465 14)⟩,⟨Z1344,Z5298,Z1344,Z1344⟩,⟨Z2043,Z6130,Z2043,Z2043⟩,⟨Z2946,Z7084,Z2946,Z2946⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4453 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5535,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨(R u127 Z3254 127),Z7314,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R Z3263 u125 125) 127),Z7357,(R u1 Z6 1)⟩,⟨(R u14 Z780 14),Z4471,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u93 Z1489 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6474,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3533,(R Z7477 u80 80),(R u65 Z130 65)⟩,⟨Z1042,Z4687,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5673,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2466 108),(R (R Z6792 u64 64) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z334,Z3733,Z7580,Z334⟩,⟨Z1186,(R Z4881 u103 103),Z1186,Z1186⟩,⟨(R u108 Z1862 108),(R Z5817 u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2617 113),(R Z6932 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4036 u56 56) u120 120),Z7756,(R Z483 u12 12)⟩,⟨Z1351,(R (R Z5308 u56 56) u120 120),Z1351,Z1351⟩,⟨(R Z2056 u56 56),Z6154,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z2958 60),Z7091,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,(R (R Z7410 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4534,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),Z6550,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,Z7498,(R u1 Z201 1)⟩,⟨Z1114,Z4777,Z1114,Z1114⟩,⟨Z1751,(R (R Z5703 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6815,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z360,Z3811,Z7633,Z360⟩,⟨(R u20 Z1206 20),Z5223,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1943,(R (R Z5864 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6953,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4239 u56 56) u120 120),(R Z7807 u64 64),(R u76 Z539 76)⟩,⟨Z1383,Z5447,Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6274,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R Z7162 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3386,(R Z7434 u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z945 20),Z4584,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u93 Z1580 93),Z5603,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),(R Z6670 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z270,Z3639,Z7519,Z270⟩,⟨Z1136,Z4827,Z1136,Z1136⟩,⟨(R Z1813 u103 103),Z5732,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),Z6839,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z378,Z3860,Z7673,Z378⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5250 u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨Z2779,Z7001,Z2779,Z2779⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4336,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1409,Z5475,Z1409,Z1409⟩,⟨(R u108 Z2165 108),(R Z6338 u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7209,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R (R Z7452 u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R u20 Z995 20),(R Z4627 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1631 u64 64),Z5632,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u45 Z2386 45),(R Z6747 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z308,Z3682,Z7544,Z308⟩,⟨Z1158,Z4852,Z1158,Z1158⟩,⟨(R u108 Z1846 108),(R (R Z5770 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2575,(R Z6862 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z404 u80 80),Z3994,(R Z7711 u64 64),(R Z404 u80 80)⟩,⟨Z1322,Z5275,Z1322,Z1322⟩,⟨Z2000,Z6070,Z2000,Z2000⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7069 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4402,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u76 Z1442 76),(R (R Z5517 u56 56) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2212 u44 44),(R Z6398 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3199,(R Z7293 u80 80),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3306,Z7390,(R u1 Z15 1)⟩,⟨Z787,Z4494,Z787,Z787⟩,⟨(R u93 Z1494 93),Z5553,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6490 u64 64),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩⟩,⟨⟨(R u20 Z160 20),Z3551,(R (R Z7482 u64 64) u80 80),(R u20 Z160 20)⟩,⟨(R u93 Z1070 93),(R (R Z4696 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5680 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2473 108),Z6797,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z348 u103 103),Z3758,Z7586,(R Z348 u103 103)⟩,⟨Z1192,(R (R Z4894 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1871,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1871,Z1871⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6936 u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4210,Z7770,(R u76 Z500 76)⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨Z2074,Z6194,Z2074,Z2074⟩,⟨Z2965,Z7104,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z7417 u80 80),(R u65 Z32 65)⟩,⟨Z908,(R (R Z4539 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1530 93),Z5588,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z6578,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z7504,(R u65 Z232 65)⟩,⟨Z1119,Z4801,Z1119,Z1119⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z6820,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z364,Z3818,(R Z7642 u64 64),Z364⟩,⟨(R u20 Z1213 20),Z5229,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1951,Z5954,Z1951,Z1951⟩,⟨Z2734,Z6963,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z544 76),Z4316,(R Z7816 u64 64),(R u76 Z544 76)⟩,⟨Z1390,Z5452,Z1390,Z1390⟩,⟨(R u109 Z2128 109),(R Z6302 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3009 60),Z7174,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R Z7439 u80 80),(R u65 Z65 65)⟩,⟨Z980,Z4596,Z980,Z980⟩,⟨(R u93 Z1590 93),(R Z5609 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6686 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z285,Z3645,Z7523,Z285⟩,⟨Z1140,Z4833,Z1140,Z1140⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6845,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3868,(R Z7687 u64 64),Z383⟩,⟨(R u93 Z1281 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z6022,Z1972,Z1972⟩,⟨(R Z2783 u120 120),Z7010,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4354 u56 56) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1413,(R Z5482 u103 103),Z1413,Z1413⟩,⟨(R u108 Z2174 108),(R (R Z6347 u64 64) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7242,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R Z7457 u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z999 20),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1641,Z5641,Z1641,Z1641⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6770,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z315,Z3690,Z7554,Z315⟩,⟨Z1169,Z4859,Z1169,Z1169⟩,⟨Z1850,(R (R Z5779 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6875,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R Z7726 u64 64),(R u1 Z414 1)⟩,⟨Z1329,(R Z5285 u103 103),Z1329,Z1329⟩,⟨Z2031,Z6090,Z2031,Z2031⟩,⟨(R u113 Z2921 113),(R Z7074 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z731,Z4436,Z731,Z731⟩,⟨(R u29 Z1468 29),Z5525,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2218 108),Z6410,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3208 u125 125),(R Z7305 u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7401 u80 80),(R u65 Z20 65)⟩,⟨Z797,Z4520,Z797,Z797⟩,⟨(R u29 Z1501 29),(R Z5560 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),Z6510,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3569,(R (R Z7487 u64 64) u80 80),(R u76 Z176 76)⟩,⟨(R u93 Z1083 93),Z4769,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5687,Z1723,Z1723⟩,⟨(R u49 Z2490 49),Z6803,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3762,Z7600,(R Z352 u103 103)⟩,⟨Z1197,Z5210,Z1197,Z1197⟩,⟨(R u109 Z1906 109),(R (R Z5839 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6941 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z512,(R Z4223 u103 103),Z7782,Z512⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R (R Z2080 u103 103) u120 120),Z6214,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2989,Z7131,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R Z7423 u80 80),(R u1 Z37 1)⟩,⟨Z929,Z4556,Z929,Z929⟩,⟨(R Z1552 u78 78),Z5593,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3617,Z7510,(R u14 Z249 14)⟩,⟨Z1124,(R Z4805 u103 103),Z1124,Z1124⟩,⟨Z1770,Z5718,Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z6826,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z368,Z3825,Z7647,Z368⟩,⟨Z1229,Z5236,Z1229,Z1229⟩,⟨Z1957,(R Z5970 u80 80),Z1957,Z1957⟩,⟨(R Z2757 u56 56),(R Z6981 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z548 76),Z4322,(R Z7839 u64 64),(R u76 Z548 76)⟩,⟨Z1395,Z5459,Z1395,Z1395⟩,⟨Z2146,(R Z6310 u80 80),Z2146,Z2146⟩,⟨(R u127 Z3042 127),(R Z7190 u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,(R (R Z7443 u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R Z985 u84 84),Z4604,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5618,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2358 109),Z6720,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3656,Z7531,(R Z294 u78 78)⟩,⟨Z1144,Z4840,Z1144,Z1144⟩,⟨Z1824,(R (R Z5748 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z391,Z3876,Z7692,Z391⟩,⟨(R u93 Z1293 93),Z5261,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R Z6042 u80 80),Z1976,Z1976⟩,⟨Z2787,Z7022,Z2787,Z2787⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4362,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u20 Z1418 20),Z5488,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2178 108),Z6358,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3179 u64 64),Z7259,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z7462 u80 80),(R u65 Z116 65)⟩,⟨(R u20 Z1003 20),(R (R Z4659 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1650,Z5654,Z1650,Z1650⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6781 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z321,Z3708,(R Z7563 u64 64),Z321⟩,⟨Z1177,Z4866,Z1177,Z1177⟩,⟨Z1854,Z5797,Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6887,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4014,Z7738,(R u65 Z452 65)⟩,⟨Z1337,(R Z5290 u103 103),Z1337,Z1337⟩,⟨Z2037,Z6118,Z2037,Z2037⟩,⟨(R u113 Z2934 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u13 13),Z4447,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u29 Z1474 29),Z5532,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2225 108),Z6430,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3244 127),Z7310,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R Z7406 u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4527,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5567,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),Z6534,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u76 Z185 76),Z3575,Z7492,(R u76 Z185 76)⟩,⟨Z1105,Z4773,Z1105,Z1105⟩,⟨Z1736,(R (R Z5694 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2502 49),Z6808,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z356,Z3767,Z7620,Z356⟩,⟨Z1201,Z5215,Z1201,Z1201⟩,⟨Z1931,(R (R Z5848 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u49 Z2688 49),Z6948,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z533 u12 12),Z4232,Z7789,(R Z533 u12 12)⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨(R u45 Z2084 45),Z6242,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2994 u124 124),Z7146,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R Z7429 u80 80),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),(R Z4560 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1556 29),Z5599,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),Z6622,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3632,Z7514,(R u14 Z262 14)⟩,⟨Z1132,Z4814,Z1132,Z1132⟩,⟨Z1788,(R Z5726 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2521 113),Z6831,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z372,Z3855,Z7655,Z372⟩,⟨(R Z1248 u84 84),(R (R Z5243 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨Z2769,Z6992,Z2769,Z2769⟩⟩,⟨⟨Z557,Z4328,Z557,Z557⟩,⟨Z1404,Z5467,Z1404,Z1404⟩,⟨(R Z2159 u44 44),(R Z6318 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3054 60),(R Z7200 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R Z7448 u80 80),Z88⟩,⟨(R u20 Z991 20),Z4615,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1627,(R Z5626 u103 103),Z1627,Z1627⟩,⟨(R Z2381 u78 78),(R Z6730 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z298 u78 78),Z3675,Z7540,(R Z298 u78 78)⟩,⟨Z1148,Z4847,Z1148,Z1148⟩,⟨Z1831,(R Z5762 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3881,Z7700,(R Z400 u80 80)⟩,⟨Z1309,Z5266,Z1309,Z1309⟩,⟨Z1987,Z6055,Z1987,Z1987⟩,⟨(R Z2810 u56 56),(R Z7033 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u14 Z682 14),Z4388,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u60 Z1426 60),(R (R Z5495 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3183,Z7267,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,(R (R Z7467 u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z1007 20),Z4676,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1656 u80 80),(R (R Z5659 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6785 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z328,Z3718,Z7572,Z328⟩,⟨Z1181,Z4874,Z1181,Z1181⟩,⟨(R u108 Z1858 108),Z5805,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2613 113),Z6906,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4032,Z7743,(R u14 Z466 14)⟩,⟨Z1347,(R (R Z5299 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2045,Z6134,Z2045,Z2045⟩,⟨(R u60 Z2947 60),Z7085,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4454 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2269 108),Z6454,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7317,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3293 127),Z7364,(R u1 Z8 1)⟩,⟨(R u14 Z781 14),(R Z4482 u103 103),(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u93 Z1490 93),Z5549,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6478,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩⟩,⟨⟨Z139,Z3536,(R (R Z7478 u64 64) u80 80),Z139⟩,⟨(R u29 Z1044 29),(R (R Z4693 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5674,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2467 108),Z6793,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z340,Z3735,Z7582,Z340⟩,⟨Z1187,(R (R Z4885 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1863,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1863,Z1863⟩,⟨Z2626,(R Z6933 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u76 Z488 76),Z4194,(R Z7758 u64 64),(R u76 Z488 76)⟩,⟨Z1353,Z5421,Z1353,Z1353⟩,⟨Z2067,Z6178,Z2067,Z2067⟩,⟨(R u60 Z2959 60),Z7092,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,(R Z7411 u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4536,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5577 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2314 109),Z6554,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3591,(R Z7500 u64 64),(R u1 Z207 1)⟩,⟨Z1116,Z4779,Z1116,Z1116⟩,⟨Z1756,Z5708,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z6817 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z361,Z3813,Z7635,Z361⟩,⟨(R u20 Z1207 20),Z5224,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1945,Z5875,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6954,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4240 u56 56) u120 120),Z7808,(R u76 Z541 76)⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R u109 Z2116 109),(R Z6294 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3002 60),Z7165,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,(R Z7435 u80 80),(R u65 Z62 65)⟩,⟨Z956,(R Z4589 u103 103),Z956,Z956⟩,⟨(R u93 Z1581 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z6674,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z276,Z3641,Z7520,Z276⟩,⟨Z1137,Z4828,Z1137,Z1137⟩,⟨(R Z1814 u103 103),Z5733,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z379,Z3861,(R Z7677 u64 64),Z379⟩,⟨(R (R Z1253 u84 84) u120 120),Z5251,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1969,Z6010,Z1969,Z1969⟩,⟨Z2780,Z7003,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z599 76),(R Z4338 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1410,Z5476,Z1410,Z1410⟩,⟨(R u108 Z2166 108),(R Z6342 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7216,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,(R Z7453 u80 80),(R u1 Z99 1)⟩,⟨(R u20 Z996 20),(R Z4628 u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1632 u64 64),(R (R Z5634 u56 56) u120 120),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u45 Z2393 45),Z6753,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z309,Z3684,(R Z7545 u64 64),Z309⟩,⟨Z1160,Z4854,Z1160,Z1160⟩,⟨Z1847,Z5772,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3996,Z7718,(R Z405 u80 80)⟩,⟨Z1323,(R Z5277 u103 103),Z1323,Z1323⟩,⟨Z2001,Z6078,Z2001,Z2001⟩,⟨Z2893,(R Z7070 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4405 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u76 Z1445 76),Z5522,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2213 u44 44),(R Z6399 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3205 u125 125),(R Z7298 u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3316 u120 120) u124 124),(R Z7398 u80 80),(R u1 Z16 1)⟩,⟨(R u14 Z791 14),Z4496,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u93 Z1496 93),Z5554,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6494,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩⟩,⟨⟨(R Z163 u12 12),Z3563,(R Z7484 u80 80),(R Z163 u12 12)⟩,⟨(R u93 Z1076 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5682 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,Z6798,Z2475,Z2475⟩⟩,⟨⟨(R Z349 u103 103),Z3759,(R Z7587 u64 64),(R Z349 u103 103)⟩,⟨Z1193,(R (R Z4899 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u45 Z1873 45),(R Z5826 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6937 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4212,Z7771,(R u76 Z501 76)⟩,⟨Z1357,(R (R Z5427 u56 56) u120 120),Z1357,Z1357⟩,⟨(R (R Z2077 u103 103) u120 120),Z6198,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2978,Z7122,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R Z7420 u80 80),(R u65 Z34 65)⟩,⟨Z926,(R (R Z4540 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1531 93),Z5589,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,Z7506,(R u65 Z233 65)⟩,⟨Z1120,Z4802,Z1120,Z1120⟩,⟨Z1762,(R (R Z5713 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z6821,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z365,Z3820,Z7643,Z365⟩,⟨Z1215,Z5230,Z1215,Z1215⟩,⟨Z1953,Z5958,Z1953,Z1953⟩,⟨Z2743,Z6965,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z545 76),Z4317,Z7834,(R u76 Z545 76)⟩,⟨Z1391,Z5455,Z1391,Z1391⟩,⟨Z2133,(R Z6303 u80 80),Z2133,Z2133⟩,⟨(R Z3025 u63 63),Z7182,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R Z7440 u80 80),(R u65 Z66 65)⟩,⟨Z981,Z4599,Z981,Z981⟩,⟨(R u93 Z1591 93),Z5610,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6714,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z286,Z3647,Z7525,Z286⟩,⟨Z1141,(R (R Z4834 u56 56) u120 120),Z1141,Z1141⟩,⟨Z1819,(R (R Z5739 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6846,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3873,Z7688,Z385⟩,⟨(R u93 Z1286 93),Z5256,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,(R Z6026 u64 64),Z1973,Z1973⟩,⟨(R Z2784 u120 120),Z7011,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4355 u56 56) u120 120),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1414,(R Z5483 u103 103),Z1414,Z1414⟩,⟨(R u108 Z2175 108),Z6350,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7245,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,(R Z7458 u80 80),(R u1 Z103 1)⟩,⟨(R u20 Z1000 20),Z4651,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1643,(R (R Z5643 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u109 Z2412 109),Z6773,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z317,Z3691,Z7555,Z317⟩,⟨Z1170,(R Z4860 u103 103),Z1170,Z1170⟩,⟨Z1851,(R (R Z5784 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z6876,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,Z7733,(R u65 Z441 65)⟩,⟨Z1330,(R Z5286 u103 103),Z1330,Z1330⟩,⟨Z2032,(R Z6110 u80 80),Z2032,Z2032⟩,⟨(R u113 Z2927 113),(R Z7076 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z745 u13 13),(R Z4438 u103 103),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2219 108),Z6414,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3209 u125 125),Z7307,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z7402 u80 80),(R u65 Z21 65)⟩,⟨(R Z802 u12 12),(R Z4521 u103 103),(R Z802 u12 12),(R Z802 u12 12)⟩,⟨(R u29 Z1502 29),(R Z5561 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z6514,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3570,(R (R Z7488 u64 64) u80 80),(R u76 Z178 76)⟩,⟨Z1091,Z4770,Z1091,Z1091⟩,⟨Z1733,Z5688,Z1733,Z1733⟩,⟨(R u49 Z2491 49),(R Z6805 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z353,Z3763,Z7606,Z353⟩,⟨Z1198,Z5211,Z1198,Z1198⟩,⟨(R u109 Z1917 109),Z5841,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6943 u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z525,(R Z4224 u103 103),Z7784,Z525⟩,⟨Z1365,Z5436,Z1365,Z1365⟩,⟨(R (R Z2081 u103 103) u120 120),Z6218,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2990,Z7132,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R Z7424 u80 80),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R Z4557 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1553,(R (R Z5594 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6610,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z251,Z3618,(R Z7511 u64 64),Z251⟩,⟨Z1125,Z4806,Z1125,Z1125⟩,⟨Z1782,Z5719,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z6828 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z369,Z3830,(R Z7651 u64 64),Z369⟩,⟨Z1230,Z5238,Z1230,Z1230⟩,⟨Z1960,Z5974,Z1960,Z1960⟩,⟨(R Z2758 u56 56),Z6986,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z550,Z4324,Z7844,Z550⟩,⟨Z1396,(R (R Z5460 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2156,(R Z6311 u80 80),Z2156,Z2156⟩,⟨(R u127 Z3043 127),(R Z7192 u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3424,(R Z7444 u80 80),(R u65 Z70 65)⟩,⟨(R Z986 u84 84),(R (R Z4606 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5621 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2360 109),Z6723,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3671,Z7533,(R Z295 u78 78)⟩,⟨Z1145,(R Z4841 u103 103),Z1145,Z1145⟩,⟨Z1825,(R Z5753 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z392,Z3877,(R Z7696 u64 64),Z392⟩,⟨(R u93 Z1299 93),Z5262,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1981,Z6046,Z1981,Z1981⟩,⟨Z2803,Z7024,Z2803,Z2803⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4364,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),Z5489,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2181,Z6362,Z2181,Z2181⟩,⟨(R Z3180 u64 64),Z7260,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R Z7463 u80 80),(R u65 Z117 65)⟩,⟨(R u20 Z1004 20),(R (R Z4660 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1653 u80 80),(R Z5655 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,(R Z6782 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z322,Z3710,Z7567,Z322⟩,⟨Z1178,(R Z4868 u103 103),Z1178,Z1178⟩,⟨(R u108 Z1855 108),(R (R Z5798 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2604 113),Z6893,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z4016,Z7739,Z455⟩,⟨Z1341,(R (R Z5294 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2039,Z6122,Z2039,Z2039⟩,⟨(R u113 Z2939 113),Z7082,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z750 u13 13),Z4450,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1476 29),Z5533,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2232,Z6434,Z2232,Z2232⟩,⟨(R u127 Z3245 127),Z7311,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z7407 u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4529,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5568 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2306 45),Z6535,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3577,Z7493,(R Z190 u84 84)⟩,⟨Z1107,Z4774,Z1107,Z1107⟩,⟨Z1737,Z5696,Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6810,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z357,Z3769,(R Z7622 u64 64),Z357⟩,⟨(R u20 Z1202 20),Z5216,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1936,(R (R Z5853 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u49 Z2694 49),Z6949,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z534 u12 12),Z4234,(R Z7790 u64 64),(R Z534 u12 12)⟩,⟨Z1380,Z5443,Z1380,Z1380⟩,⟨(R u45 Z2095 45),Z6246,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2995 u124 124),Z7147,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7431 u80 80),(R u1 Z42 1)⟩,⟨Z934,Z4567,Z934,Z934⟩,⟨(R u29 Z1564 29),(R Z5600 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3633,Z7516,Z263⟩,⟨Z1133,(R Z4818 u103 103),Z1133,Z1133⟩,⟨Z1789,(R Z5727 u103 103),Z1789,Z1789⟩,⟨Z2522,Z6833,Z2522,Z2522⟩⟩,⟨⟨Z373,Z3856,(R Z7659 u64 64),Z373⟩,⟨(R (R Z1249 u84 84) u120 120),Z5245,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1964,Z5990,Z1964,Z1964⟩,⟨Z2770,Z6993,Z2770,Z2770⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨Z1406,(R (R Z5469 u56 56) u120 120),Z1406,Z1406⟩,⟨(R Z2160 u44 44),(R Z6326 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3056 60),Z7205,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R Z7449 u80 80),(R u1 Z89 1)⟩,⟨(R u20 Z992 20),Z4616,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1628 u64 64),(R Z5627 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2382,(R Z6733 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z299 u78 78),Z3677,Z7541,(R Z299 u78 78)⟩,⟨Z1149,Z4849,Z1149,Z1149⟩,⟨Z1834,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3982,Z7702,(R Z401 u80 80)⟩,⟨Z1310,(R Z5269 u103 103),Z1310,Z1310⟩,⟨Z1996,Z6058,Z1996,Z1996⟩,⟨(R (R Z2812 u56 56) u63 63),Z7039,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),(R Z4390 u103 103),(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5497,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2209,Z6382,Z2209,Z2209⟩,⟨Z3195,Z7278,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R Z7474 u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z1008 20),(R (R Z4678 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1657 u80 80),Z5661,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2459 u64 64),(R Z6787 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z329,Z3719,Z7575,Z329⟩,⟨Z1182,(R Z4876 u103 103),Z1182,Z1182⟩,⟨(R u108 Z1859 108),(R (R Z5807 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2614 113),Z6911,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4033 u56 56) u120 120),Z7745,(R u14 Z476 14)⟩,⟨Z1348,Z5301,Z1348,Z1348⟩,⟨Z2048,Z6138,Z2048,Z2048⟩,⟨(R u60 Z2950 60),Z7086,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4456 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2270 108),Z6458,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7318,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40412 ok40412)
