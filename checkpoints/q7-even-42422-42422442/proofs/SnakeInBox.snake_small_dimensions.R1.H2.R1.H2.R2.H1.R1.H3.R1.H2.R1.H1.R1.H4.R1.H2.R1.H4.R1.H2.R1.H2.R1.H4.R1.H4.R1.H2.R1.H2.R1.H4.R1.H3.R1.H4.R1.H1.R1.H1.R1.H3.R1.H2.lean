import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s24662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 61026049810471) (lf 123159530176596) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513262256791060496) (lf 1130537660177088582) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 140203773485231)) (node (node (lf 1122313) (lf 810743601377476654) (lf 1122313) (lf 1122313)) (node (lf 103916265447573) (lf 8264961099116549947444) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384981) (lf 7231862344203410636812) (lf 14564384981) (lf 14564384981)) (lf 140204310323383)) (node (node (lf 5704687637) (lf 1135030264486920288) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 1135039061183922252) (lf 8389140541) (lf 8389140541)) (node (lf 6510321745) (lf 9002758786880050085908) (lf 6510321745) (lf 6510321745)) (lf 3293449)) (node (node (lf 319523) (lf 7084360459103108497438) (lf 319523) (lf 319523)) (node (lf 1468229558381068294) (lf 1130512368053829652) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577781927) (lf 1107975676206120996) (lf 16577781927) (lf 16577781927)) (lf 3293511))) (node (node (node (lf 1597575) (lf 138546787147792) (lf 1597575) (lf 1597575)) (node (lf 131404458746023) (lf 9371729710346070769708) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 1130538761970434152) (lf 48933972254741) (lf 48933972254741)) (lf 132506990739632)) (node (node (lf 13758472331) (lf 918833285130903604) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508503) (lf 9298122882434240004148) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 6493920524759159963662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1108019664322756792)) (node (node (lf 118208171532435) (lf 11677319184) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 16844980251) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 9076536757075279380502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 1026919682161262724) (lf 8265096195010743402526) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143173) (lf 1130504672680280102) (lf 15638143173) (lf 15638143173)) (node (lf 1925227) (lf 7305793459875714990136) (lf 1925227) (lf 1925227)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 1008913529518686238) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381414416) (lf 9371810775139363586092) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 9003002017000365523092) (lf 639585919246123016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549875)) (node (node (lf 96217938911371) (lf 1144014371850010678) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 9298167919530025418806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 7969732108252646506510) (lf 6241820749) (lf 6241820749)) (lf 139104664527037)) (node (node (lf 5973155863) (lf 1008905279020367888) (lf 5973155863) (lf 5973155863)) (node (lf 12819226783) (lf 1130537656016338952) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 8707610890496253411364) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1130534360165761072) (lf 1679437) (lf 1679437)) (lf 139104396091627) (lf 3473761))) (node (node (node (lf 1543626759) (lf 15033720928) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 9371756733043346669614) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 8560181037701221892104) (lf 118211661586583) (lf 118211661586583)) (lf 65427854778423)) (node (node (lf 44533509398541) (lf 1135019264605519939) (lf 44533509398541) (lf 44533509398541)) (node (lf 1007679) (lf 9371909865326282195008) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 6493929535256949604372) (lf 6510338079) (lf 6510338079)) (lf 8523849825)) (node (node (lf 10551816850382935736334) (lf 1008922871206674448) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 1130537656284774412) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 7969876235535350530084) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 97318390243469) (lf 16107618358) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 972885277557686299) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368016167116) (lf 3482023)))) (node (node (node (node (lf 90119) (lf 1597456) (lf 90119) (lf 90119)) (node (lf 91277957943850287122169870) (lf 123159664394326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 138004547862608) (lf 1728595) (lf 1728595)) (lf 16040911023)) (node (node (lf 1138699) (lf 963865988708352046) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 7822284277342989189172) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 8560027917512914272268) (lf 15101272277) (lf 15101272277)) (lf 16577896681)) (node (node (lf 12147925125) (lf 138554572562556) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 9371909876321398472788) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 972858889278717972) (lf 843877) (lf 843877)) (lf 3162383)) (node (node (lf 1368227) (lf 7527091324072197799966) (lf 1368227) (lf 1368227)) (node (lf 1892551) (lf 1130533258775068692) (lf 1892551) (lf 1892551)) (node (lf 197919140266084) (lf 9076770951952484466724) (lf 197919140266084) (lf 197919140266084)) (lf 3440973))) (node (node (node (lf 1597587) (lf 810737553727979550) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651750) (lf 9297969755648862617644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762089264516544363790356) (lf 1130538762373087342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 13758734477) (lf 131953475477556) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 1144046258828066868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 6051207674188580175886) (lf 2056413) (lf 2056413)) (lf 1024123)) (node (node (lf 118209782145159) (lf 14362001424) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 1130494775062216712) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 792716003158392854) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 10847144907794593103878) (lf 9298167906335885885470) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127557845958852) (lf 1130522264866586662) (lf 127557845958852) (lf 127557845958852)) (node (lf 15906726059) (lf 8560262135479863541828) (lf 15906726059) (lf 15906726059)) (lf 3539287))) (node (node (node (lf 13221568645) (lf 1134993975838007326) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 9371900847131911159852) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (lf 16980549861)) (node (node (lf 10671480967) (lf 954868679756505152) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558581) (lf 9372080996614564446262) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 9002749776382260445198) (lf 15101305037) (lf 15101305037)) (lf 1139548160517701820)) (node (node (lf 5973155849) (lf 864791188308672528) (lf 5973155849) (lf 5973155849)) (node (lf 4362543153) (lf 1130500272888872972) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 7969786163542802956324) (lf 16443580645) (lf 16443580645)) (lf 3244337)) (node (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1130511270958104632) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639725) (lf 3195235))) (node (node (node (lf 4764917767) (lf 1966275) (lf 4764917767) (lf 4764917767)) (node (lf 31339638579237) (lf 7527136368864564609070) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 6051171644292049518604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13798700558169410289718)) (node (node (lf 1204243) (lf 131955623100483) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 1144046259633373248) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 9002686729286012026900) (lf 15101321431) (lf 15101321431)) (lf 3162371)) (node (node (lf 10671546511) (lf 1008923970718318608) (lf 10671546511) (lf 10671546511)) (node (lf 11953940565911115702338) (lf 1130511268139532302) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927719) (lf 9076680879959936892964) (lf 7449927719) (lf 7449927719)) (lf 3473729)) (node (node (lf 103915460010125) (lf 117660629778496) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 1130534361507938372) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1648378493627318318) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 105557613084688) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 16107962464) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 1044953867785797659) (lf 14295916691) (lf 14295916691)) (lf 132507192107185)) (node (node (lf 11476787339) (lf 131953072824366) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 9371810779537410097204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 9076536751577721241612) (lf 761939) (lf 761939)) (lf 16577667257)) (node (node (lf 1237015) (lf 1144052854756982908) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 9298167937122211463254) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 6493992586751244533782) (lf 827427) (lf 827427)) (lf 3457297)) (node (node (lf 10773348923200854310916) (lf 1080969474288910366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909063) (lf 1130494776001740822) (lf 15503909063) (lf 15503909063)) (node (lf 24160051302) (lf 9076861023945032040484) (lf 24160051302) (lf 24160051302)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 864777994370547742) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 8264961094718503436332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 6493884492663606050824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9224480056519836713138)) (node (node (lf 25840603766799) (lf 918834384642531382) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 7822338321638029361206) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 8781325797102559870990) (lf 1728715) (lf 1728715)) (lf 2056435)) (node (node (lf 963870385950048390) (lf 17046683664) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 1130511267736879112) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 972859988790345750) (lf 1990819) (lf 1990819)) (lf 3227943)) (node (node (lf 127005875364007) (lf 9372080983420424912926) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557845958792) (lf 1130537658029604902) (lf 127557845958792) (lf 127557845958792)) (node (lf 1941613) (lf 1108015258624950352) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 11074183301) (lf 11544059948) (lf 11074183301) (lf 11074183301)) (node (lf 131954281685166) (lf 1135039059036438572) (lf 131954281685166) (lf 131954281685166)) (node (lf 103366625961301253300994070) (lf 738665111048454152) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16443547829)) (node (node (lf 9346855575561) (lf 1008913531800387648) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719541) (lf 9298077853035035983936) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353237) (lf 6789194530728616263694) (lf 16980353237) (lf 16980353237)) (lf 69826975227999)) (node (node (lf 1261056277933621256) (lf 1144014369366392848) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559217) (lf 891789696731144204) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 7305739405685070168100) (lf 15906676933) (lf 15906676933)) (lf 3506485)) (node (node (lf 26941055131685) (lf 139649654702126) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 1130531062167699512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057823917) (lf 3228009))) (node (node (node (lf 11208302727) (lf 17046683683) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 8265096203806836424750) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 7969633027961332547596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577880247)) (node (node (lf 14161191059) (lf 131955757965398) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 1080980472492359756) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 7231862348601457147924) (lf 1827031) (lf 1827031)) (lf 3318163)) (node (node (lf 14966579343) (lf 139654083887120) (lf 14966579343) (lf 14966579343)) (node (lf 14295867589) (lf 1130533258372415502) (lf 14295867589) (lf 14295867589)) (node (lf 16040927463) (lf 8707755005684329529380) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 8707709976289488486540) (lf 139650862661696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040648847) (lf 138001997496390) (lf 16040648847) (lf 16040648847)) (lf 132507192090799) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 117660831105040) (lf 1597573) (lf 1597573)) (node (lf 131403519221903) (lf 17047617662) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 1130538760896692312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1085498367919587504)) (node (node (lf 42334217707533) (lf 1144009971319988270) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 828739302619283468) (lf 778315) (lf 778315)) (lf 15638143161)) (node (node (lf 5838725143) (lf 131951998779408) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 9372081014206750490710) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 7969732112650693017622) (lf 843811) (lf 843811)) (lf 3522841)) (node (node (lf 125905692565637) (lf 8265060166213724373022) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277897) (lf 137998776270870) (lf 13356277897) (lf 13356277897)) (node (lf 1908967) (lf 891809488611885104) (lf 1908967) (lf 1908967)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 963859941058854942) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622097) (lf 7822284272944942678060) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406084) (lf 5534662808028219293704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329169461)) (node (node (lf 9961448974183116652550) (lf 1008906378532118582) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015642742935) (lf 9371864823832450269238) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 6789140487533087719438) (lf 1810525) (lf 1810525)) (lf 8389566525)) (node (node (lf 3825393685) (lf 131953072652304) (lf 3825393685) (lf 3825393685)) (node (lf 17114341567) (lf 972852292208517128) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 7305658340891777351716) (lf 7852597349) (lf 7852597349)) (lf 3391789)) (node (node (lf 1035923583015338118) (lf 116559775957036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772262603) (lf 138000521101360) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590604) (lf 9076897092324469669996) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 13690830883) (lf 1006706695) (lf 1006706695)) (node (lf 12282405043) (lf 7527082325669036064814) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 828737103596027912) (lf 135804250415303) (lf 135804250415303)) (lf 9298262528114529304756)) (node (node (lf 44531361898505) (lf 954875276826345539) (lf 44531361898505) (lf 44531361898505)) (node (lf 105565532897460) (lf 9298113881832055013440) (lf 105565532897460) (lf 105565532897460)) (node (lf 2072797) (lf 828740402130911246) (lf 2072797) (lf 2072797)) (lf 1148555360443678910)) (node (node (lf 1810581) (lf 1135012667535654928) (lf 1810581) (lf 1810581)) (node (lf 581699) (lf 1130522263121756172) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8707691955289546227748) (lf 15369543845) (lf 15369543845)) (lf 3522871)) (node (node (lf 90673421238059478307651596) (lf 16107601972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 891820483057057819) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590605) (lf 3244397))) (node (node (node (lf 13355835527) (lf 1008900885470511148) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 9371909855430677545006) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 675616915288408076) (lf 5973401685) (lf 5973401685)) (lf 16577781975)) (node (node (lf 945853788350218387) (lf 1144031961552699459) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056363) (lf 9298122895628379537484) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 8560027921910960783380) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 1843359) (lf 16107421726) (lf 1843359) (lf 1843359)) (node (lf 8412670172895966150788) (lf 1130500273425743892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1044925280483409956) (lf 16577847527) (lf 16577847527)) (lf 3162439)) (node (node (lf 26941189316623) (lf 16107798604) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528078) (lf 1130531063107223622) (lf 130856783528078) (lf 130856783528078)) (lf 17114734831) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 89620801110032) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 16107864148) (lf 61026049777679) (lf 61026049777679)) (node (lf 184723389906960) (lf 1130538759688732742) (lf 184723389906960) (lf 184723389906960)) (lf 16040943791)) (node (node (lf 1140924423) (lf 819750800632234030) (lf 1140924423) (lf 1140924423)) (node (lf 101716973625493) (lf 9297978767246163886132) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384981) (lf 7305649320498383061004) (lf 14564384981) (lf 14564384981)) (lf 140204310192311)) (node (node (lf 12147925139) (lf 1144037461594194016) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 1144046260438679628) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 6789194534027151147028) (lf 6510288977) (lf 6510288977)) (lf 3326217)) (node (node (lf 352291) (lf 7527082316872943042590) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 137998642053140) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 8560262117887677497380) (lf 15503777959) (lf 15503777959)) (lf 3342663))) (node (node (node (lf 1204363) (lf 139648916504592) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 7084360466799689891884) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 1130534364192292972) (lf 64327403610133) (lf 64327403610133)) (lf 7986913395)) (node (node (lf 11610988677) (lf 1008905283517022260) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 9371909858729212428340) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 6789068429939049660430) (lf 1827037) (lf 1827037)) (lf 135255501242552)) (node (node (lf 118209782145171) (lf 12214255632) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 1130480481410842632) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 6494001593950499291158) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 8412526040113556504708) (lf 1080980469405351966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564237449) (lf 1130511269750145062) (lf 14564237449) (lf 14564237449)) (node (lf 7449976939) (lf 9076861034940148318264) (lf 7449976939) (lf 7449976939)) (lf 3408215))) (node (node (node (lf 9463472261) (lf 131952335372318) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834291348) (lf 7969633025762309292040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16443662549)) (node (node (lf 10671480971) (lf 1144014369366499382) (lf 10671480971) (lf 10671480971)) (node (lf 9076626847213796245654) (lf 9371954895824997842998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 8560027918612425900046) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703836)) (node (node (lf 3825377289) (lf 131953475354640) (lf 3825377289) (lf 3825377289)) (node (lf 17114325167) (lf 1130538755527983112) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 7231916400593078714404) (lf 7852564517) (lf 7852564517)) (lf 3457327)) (node (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1130537658700693552) (lf 44535388921925) (lf 44535388921925)) (lf 132507057873101) (lf 3514795))) (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (node (lf 16308920467) (lf 7084369475098456277038) (lf 16308920467) (lf 16308920467)) (node (lf 135804653068487) (lf 972852292208951304) (lf 135804653068487) (lf 135804653068487)) (lf 13798732086116386390102)) (node (node (lf 44533509398537) (lf 1144026463994478659) (lf 44533509398537) (lf 44533509398537)) (node (lf 417835) (lf 1080987068756918336) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 7305586274501646270484) (lf 8523604055) (lf 8523604055)) (lf 8523849793)) (node (node (lf 10551960965571011592206) (lf 131955623100432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1130538755796418572) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 8560172045895129923620) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 130304007577765) (lf 138550679928886) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097464516) (lf 1044942872669356059) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8855504637150434525356) (lf 3195253)))) (node (node (node (node (lf 548871) (lf 95668450738192) (lf 548871) (lf 548871)) (node (lf 97318524510375) (lf 16107880534) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 138004682096720) (lf 5839167571) (lf 5839167571)) (lf 17114718383)) (node (node (lf 1006739467) (lf 1008901984982138926) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 7896071253637961613364) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777877) (lf 8707601870102859120652) (lf 1777877) (lf 1777877)) (lf 16577896665)) (node (node (lf 14295408773) (lf 138554572243011) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 9371954912317672259668) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 9076861015148939018260) (lf 876645) (lf 876645)) (lf 3211535)) (node (node (lf 1400995) (lf 8264961087021922041886) (lf 1400995) (lf 1400995)) (node (lf 1630343) (lf 1130534358286712852) (lf 1630343) (lf 1630343)) (node (lf 197919140266084) (lf 8707908128071660404772) (lf 197919140266084) (lf 197919140266084)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 810734798842003486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 9371756731943835041836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632852) (lf 1130538762775740532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880275)) (node (node (lf 918828891447050372) (lf 1135006073083625524) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 9372080995515052818484) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 6124994650483552600078) (lf 1827027) (lf 1827027)) (lf 1040507)) (node (node (lf 819742003734659206) (lf 15033171984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 1130500272620437512) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 7969786155846221561878) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 10847144912192639614982) (lf 9371954882630858309662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118760544960648) (lf 1130531060959739942) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943819) (lf 9076861041537218084932) (lf 16040943819) (lf 16040943819)) (lf 3178841))) (node (node (node (lf 10000375941) (lf 1144003926154002462) (lf 10000375941) (lf 10000375941)) (node (lf 105564995961004) (lf 8265105209906579554348) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426915254295) (lf 6493929528659879837704) (lf 65426915254295) (lf 65426915254295)) (lf 16980549845)) (node (node (lf 11745222791) (lf 963875879145463872) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 7822338327135587500096) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 9076536752677232869390) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 1261038683465875464) (lf 918834384642424848) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 11806208975238779568176) (lf 1130504670935449612) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 8560081973902582349860) (lf 15638241477) (lf 15638241477)) (lf 3375413)) (node (node (lf 15772016811) (lf 123156980039726) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1130512370469748792) (lf 59928820162573) (lf 59928820162573)) (lf 130307900154029) (lf 3309923))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 1080969475362652206) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 6493893502061884063756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13798732086115580952630)) (node (node (lf 1543675923) (lf 1135023662652096579) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 9372081002112122585152) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 6125057704176870785044) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 12819095703) (lf 131955757334544) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918561476612) (lf 1130512367651176462) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986798663) (lf 891802891542118436) (lf 7986798663) (lf 7986798663)) (lf 3506497)) (node (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 1098986069003108379) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1648386740300070958) (lf 3277175)))) (node (node (node (node (lf 1138821) (lf 116553870237712) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 138553498501216) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309215443) (lf 1130531064315183192) (lf 16309215443) (lf 16309215443)) (lf 132507192074417)) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 7822338320538517733428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007709) (lf 6789194529629104635916) (lf 1007709) (lf 1007709)) (lf 16443580633)) (node (node (lf 2080563219) (lf 1144052852273938499) (lf 2080563219) (lf 2080563219)) (node (lf 1548469) (lf 9371954913417183887446) (lf 1548469) (lf 1548469)) (node (lf 876647) (lf 7231862349700968775702) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 10773348927598900822020) (lf 9298023791147809767454) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430036103) (lf 1130500273559961622) (lf 14430036103) (lf 14430036103)) (node (lf 24160051300) (lf 9076861025044543668262) (lf 24160051300) (lf 24160051300)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 918821190502998046) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 9297978762848117375020) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 6789032397843495747592) (lf 134704738771141) (lf 134704738771141)) (lf 2007157)) (node (node (lf 25840603750411) (lf 954863182198366262) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 9076473702282449567758) (lf 2056403) (lf 2056403)) (lf 2056427)) (node (node (lf 963870386419851398) (lf 864785690750451728) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 891787497707888648) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 9076861016248450646038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 127005875298439) (lf 95669054717996) (lf 127005875298439) (lf 127005875298439)) (node (lf 127557845942408) (lf 1130504673351368752) (lf 127557845942408) (lf 127557845942408)) (node (lf 68726792478797) (lf 9076861052532334362712) (lf 68726792478797) (lf 68726792478797)) (lf 3440987))) (node (node (node (lf 13221666949) (lf 11678277678) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 1144046258291195948) (lf 131954281685164) (lf 131954281685164)) (node (lf 103367511432038939215151126) (lf 6789194527430081380360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443416757)) (node (node (lf 26939175854093) (lf 131954280783936) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 9371864829330008408128) (lf 12416639157) (lf 12416639157)) (node (lf 1810645) (lf 792711605111881742) (lf 1810645) (lf 1810645)) (lf 69826975227967)) (node (node (lf 253979) (lf 918839882200645648) (lf 253979) (lf 253979)) (node (lf 12953526449) (lf 1130512367516958732) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 828752496758816804) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 1130533261190987832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104396091597) (lf 3309929))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 1080980470479093806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 6051198665889813790732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783975)) (node (node (lf 12013723795) (lf 131955757334595) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 9298113888429124780108) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 7305649324896429572116) (lf 17114587351) (lf 17114587351)) (lf 3326211)) (node (node (lf 105014031999119) (lf 1144052852273938448) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369609413) (lf 675621316220600340) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 9002902910864219226148) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 8707709974640019669132) (lf 116561923440716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528134) (lf 972886377069330459) (lf 130856783528134) (lf 130856783528134)) (lf 140203907735783) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 123151745310736) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 139654889193596) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1130533264412213352) (lf 1744981) (lf 1744981)) (lf 1085498367919587504)) (node (node (lf 9887652990688889487364) (lf 819754099167117364) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772796967) (lf 8265096207105371308084) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 9076861010750892507148) (lf 680011) (lf 680011)) (lf 135256306680024)) (node (node (lf 5838921751) (lf 1134993975837704208) (lf 5838921751) (lf 5838921751)) (node (lf 2072765) (lf 1135039062526099552) (lf 2072765) (lf 2072765)) (node (lf 942187) (lf 8560027923010472411158) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 810742502000967812) (lf 1080976071358775326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638143175) (lf 1130533258909286422) (lf 15638143175) (lf 15638143175)) (node (lf 16175145189) (lf 972874282441506864) (lf 16175145189) (lf 16175145189)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 963857187447791646) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605713) (lf 7896071249239915102252) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117540287063797563540) (lf 6124958618387998687240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936101522781798484)) (node (node (lf 9961448981879765196810) (lf 131953609695286) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 135801968320663) (lf 8265096208204882935862) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 7231862345302922264590) (lf 6510321749) (lf 6510321749)) (lf 68727329366077)) (node (node (lf 5972877333) (lf 1144009971319816208) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 747687703466000420) (lf 7047258181) (lf 7047258181)) (lf 3440941)) (node (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 1130522265537675312) (lf 13758980235) (lf 13758980235)) (lf 13429788191944845590572) (lf 3375457))) (node (node (node (lf 1543577607) (lf 13691805772) (lf 1543577607) (lf 1543577607)) (node (lf 12148170899) (lf 8264952088618760306734) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 7969876220142187741192) (lf 119311441649815) (lf 119311441649815)) (lf 2023543)) (node (node (lf 44533509398543) (lf 963882476215304259) (lf 44533509398543) (lf 44533509398543)) (node (lf 499763) (lf 8265105220901695832128) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 972855590743834638) (lf 1826911) (lf 1826911)) (lf 1148555360443547838)) (node (node (lf 1810573) (lf 1144019866924613648) (lf 1810573) (lf 1810573)) (node (lf 614467) (lf 1130531059214909452) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 8781478931584518651940) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359035)) (node (node (lf 97318390292621) (lf 138550545711156) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1130512371275055172) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590573) (lf 3162479))) (node (node (node (lf 11208417415) (lf 1008900880973979692) (lf 11208417415) (lf 11208417415)) (node (lf 99517816152213) (lf 1135039059170656302) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 6125057699778824273932) (lf 6510288983) (lf 6510288983)) (lf 16577781943)) (node (node (lf 1220629) (lf 131956428505155) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187498) (lf 9371909871923351961676) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17114587295) (lf 8707601874500905631764) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 1843393) (lf 138549069316126) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 1130504671472320532) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1062939679261327396) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 61026184060967) (lf 138552156323916) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783495310) (lf 1062958370958917659) (lf 130856783495310) (lf 130856783495310)) (lf 140203907735727) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 86865915133968) (lf 286725) (lf 286725)) (node (lf 91276186993368266130636814) (lf 138552693194836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 184724396580880) (lf 138003205521488) (lf 184724396580880) (lf 184724396580880)) (lf 17114718439)) (node (node (lf 1188959098322862084) (lf 864786790463569966) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134702591025317) (lf 9371765743541136310324) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272279) (lf 738667310071709708) (lf 15101272279) (lf 15101272279)) (lf 135805189939383)) (node (node (lf 14295408787) (lf 1144037459110920259) (lf 14295408787) (lf 14295408787)) (node (lf 8389107765) (lf 9372081008709192351820) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 792714903646765076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149)) (node (node (lf 417827) (lf 1080962877219045406) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 1130522263658627092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 8707836070477622345764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375437))) (node (node (node (lf 1335435) (lf 139646432993296) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 7527082324569524437036) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 1130537662727225452) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 13758472325) (lf 1008905279020490804) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 9371954894725486215220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 666610815545278478) (lf 1810643) (lf 1810643)) (lf 134155989614776)) (node (node (lf 100615985488007) (lf 12885426192) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523358271) (lf 1130481580922486792) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 747680006884605974) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 1368103) (lf 8265105202209998159902) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 1130512369261789222) (lf 15637979273) (lf 15637979273)) (node (lf 16040960235) (lf 7969885260326791331908) (lf 16040960235) (lf 16040960235)) (lf 3424599))) (node (node (node (lf 10000343173) (lf 131951999082526) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 9371864818334892130348) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 6493920521460625080328) (lf 1761367) (lf 1761367)) (lf 16443662517)) (node (node (lf 11745222795) (lf 918839882200670272) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1135039059707527222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 8707601871202370748430) (lf 8389369933) (lf 8389369933)) (lf 1139548161054703804)) (node (node (lf 5972860937) (lf 1135006070465789968) (lf 5972860937) (lf 5972860937)) (node (lf 17114325151) (lf 1130484879725854732) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 7305703376888051138596) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 1130538758212337712) (lf 59928551710789) (lf 59928551710789)) (lf 132507057873069) (lf 3539297))) (node (node (node (lf 4764852231) (lf 1966115) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 8264961095818015064110) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122609976533143) (lf 8560262102494514708488) (lf 122609976533143) (lf 122609976533143)) (lf 13798732086116386390070)) (node (node (lf 10035389090457605750796) (lf 963886874261880899) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 94905178124558540946620442) (lf 9298167925027583557696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 675621313334919188) (lf 6376054815) (lf 6376054815)) (lf 8523620417)) (node (node (lf 10551960982613777399830) (lf 1135023662652096528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 1130493675953225742) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 8707745998485074772004) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 103915728511117) (lf 139650191573046) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 1130531062973005892) (lf 990904631520952460) (lf 990904631520952460)) (lf 9298226494919463764140) (lf 3309941)))) (node (node (node (node (lf 548875) (lf 98966985670672) (lf 548875) (lf 548875)) (node (lf 97318524510351) (lf 138552827412566) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 138005084799056) (lf 14430150867) (lf 14430150867)) (lf 9372026984762366017710)) (node (node (lf 9597722763) (lf 1008901980485607470) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1080969475765305396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843417) (lf 8781388846397831544844) (lf 1843417) (lf 1843417)) (lf 16577798361)) (node (node (lf 14295670933) (lf 139654084190334) (lf 14295670933) (lf 14295670933)) (node (lf 1581245) (lf 1135039061720793172) (lf 1581245) (lf 1581245)) (node (lf 942181) (lf 9076897043945958047764) (lf 942181) (lf 942181)) (lf 3244303)) (node (node (lf 1466531) (lf 7527136360068471586846) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 1130537656821645332) (lf 15503909063) (lf 15503909063)) (node (lf 197919140266084) (lf 8781695104366632828964) (lf 197919140266084) (lf 197919140266084)) (lf 3490125))) (node (node (node (lf 1089541) (lf 819744752982736926) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651726) (lf 7084369473998944649260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974708232082422267924) (lf 5239505895649074839560) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577880243)) (node (node (lf 1171471) (lf 1144013272338382900) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 7527136373262611120182) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 6493929531958414721038) (lf 1827019) (lf 1827019)) (lf 2072827)) (node (node (lf 963857191810515078) (lf 1966096) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 1130504670667014152) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 9002803823975835500566) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 88859811120685952352403462) (lf 1135039058096914462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556637982856) (lf 1130533259983028262) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 8560262136579375169606) (lf 16040943787) (lf 16040943787)) (lf 3277145))) (node (node (node (lf 11074117765) (lf 1144001175226966046) (lf 11074117765) (lf 11074117765)) (node (lf 131953275027628) (lf 9371909854331165917228) (lf 131953275027628) (lf 131953275027628)) (node (lf 65426780905495) (lf 6789077433839769534472) (lf 65426780905495) (lf 65426780905495)) (lf 16980549813)) (node (node (lf 11745353871) (lf 1008911880586788928) (lf 11745353871) (lf 11745353871)) (node (lf 4362543159) (lf 7896125303430559924288) (lf 4362543159) (lf 4362543159)) (node (lf 1843421) (lf 6789149494732342476814) (lf 1843421) (lf 1843421)) (lf 2089087)) (node (node (lf 1261056277933637652) (lf 1008906378532012048) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953575609) (lf 882782497342185484) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 8707655926492527198244) (lf 15638241445) (lf 15638241445)) (lf 3391797)) (node (node (lf 8633859947400709554314) (lf 16107552814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468997) (lf 138001057972280) (lf 59929625468997) (lf 59929625468997)) (lf 139104396091621) (lf 3178857))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 9298023799943902789678) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 6789041407241773760524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783987)) (node (node (lf 10134659219) (lf 1144030862041055299) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 7896161338824648720460) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 6493992585651732906004) (lf 17114603743) (lf 17114603743)) (lf 3195139)) (node (node (lf 14966579351) (lf 1144037459110920208) (lf 14966579351) (lf 14966579351)) (node (lf 11953940561512599404548) (lf 137998239399950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 7969885242734605287460) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 6936768500368374268044) (lf 16107700288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624729743) (lf 1130537660042870852) (lf 13624729743) (lf 13624729743)) (lf 140203907735787) (lf 3309943)))) (node (node (node (node (lf 1204357) (lf 117658683621392) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 139653010145376) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1062968266563715099) (lf 14430134419) (lf 14430134419)) (lf 132507057856689)) (node (node (lf 909820592747806859) (lf 1135002771931029550) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002857884217955877012) (lf 1080976072835170356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761883) (lf 792710505600253964) (lf 761883) (lf 761883)) (lf 16443580601)) (node (node (lf 5838659603) (lf 963857187447488528) (lf 5838659603) (lf 5838659603)) (node (lf 16980091061) (lf 1135039061855010902) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 7305649325995941199894) (lf 942183) (lf 942183)) (lf 3408153)) (node (node (lf 99517413499013) (lf 9371810767442782191646) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564253893) (lf 1130511268676403222) (lf 14564253893) (lf 14564253893)) (node (lf 16175145191) (lf 828759093828583472) (lf 16175145191) (lf 16175145191)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 954852741804097566) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622125) (lf 9371765739143089799212) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 630578719991365640) (lf 134704738771093) (lf 134704738771093)) (lf 68727329415253)) (node (node (lf 81604190059559036492267526) (lf 963870386754863158) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669463) (lf 1080976072969388086) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 6125057700878335901710) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 131952938418192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 1130512367248523272) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 6494001601647080685604) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 819750800901554310) (lf 105564659515436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1130511270421233712) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 9076861061328427384936) (lf 68726792478765) (lf 68726792478765)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 792708306576998408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104664461525)) (node (node (lf 44531361898509) (lf 1135012667535679552) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526455) (lf 7896161332227578953792) (lf 12953526455) (lf 12953526455)) (node (lf 16980353229) (lf 7969786151448175050766) (lf 16980353229) (lf 16980353229)) (lf 115457101795695841518534718)) (node (node (lf 1220749) (lf 954868679756480528) (lf 1220749) (lf 1220749)) (node (lf 869299194305118384) (lf 137998105182220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 7969822192339821985828) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 59926672416781) (lf 116560312827956) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 1130534360702631992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091565) (lf 3342697))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 9371900848231422787630) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 6051207673089068548108) (lf 1777753) (lf 1777753)) (lf 17114783959)) (node (node (lf 14161207443) (lf 1135024764781297750) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 9371900864724097204300) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 738671708118220820) (lf 14967038111) (lf 14967038111)) (lf 3449251)) (node (node (lf 999903581552427150) (lf 112160789856286) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15369674949) (lf 1130485979774369812) (lf 15369674949) (lf 15369674949)) (node (lf 15638257863) (lf 9076689887159191650340) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 122059348295822) (lf 1130522267014070342) (lf 122059348295822) (lf 122059348295822)) (lf 16175194343) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 16107462672) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 1130534363923857512) (lf 64327135158341) (lf 64327135158341)) (lf 132507124990128)) (node (node (lf 9887797105876965343236) (lf 864790095440904244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 9298113875234985246772) (lf 31339772698647) (lf 31339772698647)) (node (lf 679963) (lf 5534689832924518449166) (lf 679963) (lf 679963)) (lf 135256306679992)) (node (node (lf 47832447049751) (lf 1144001175226662928) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1144046261780856928) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 8707601875600417259542) (lf 876611) (lf 876611)) (lf 3408159)) (node (node (lf 1026919682631049378) (lf 9298077834343338311710) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564253833) (lf 137999715794980) (lf 14564253833) (lf 14564253833)) (node (lf 1908965) (lf 1107982273275887664) (lf 1908965) (lf 1908965)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 1008895937332641822) (lf 2483200005) (lf 2483200005)) (node (lf 1369121227842879504) (lf 1080969475228434476) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 6493893499862860808200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724936101522781798452)) (node (node (lf 9961448981879765196806) (lf 1135007172595253302) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7010591510958326464662) (lf 9298113876334496874550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 7305649321597894688782) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 3825393673) (lf 864790088797028368) (lf 3825393673) (lf 3825393673)) (node (lf 12819292319) (lf 1130533257969762312) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 7969741127546529169444) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 8486322024707295297670) (lf 16107536428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1925323) (lf 1130531061630828592) (lf 1925323) (lf 1925323)) (lf 13429720636300764741676) (lf 3408225))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 1080962878292787246) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 8560172030501967134728) (lf 135804250415255) (lf 135804250415255)) (lf 65428660084791)) (node (node (lf 26939175837705) (lf 1008918473160097859) (lf 26939175837705) (lf 26939175837705)) (node (lf 516147) (lf 1080981571198697536) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 9076861011850404134926) (lf 6510338135) (lf 6510338135)) (lf 1148555359906676926)) (node (node (lf 120958896734348) (lf 1144026463994478608) (lf 120958896734348) (lf 120958896734348)) (node (lf 680003) (lf 1130533258238197772) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 7305793448880598712356) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 130304007577771) (lf 139650057355316) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 107757508788251) (lf 130306960629957) (lf 130306960629957)) (lf 130307497500845) (lf 3244399))) (node (node (node (lf 13355901063) (lf 1135001675037114412) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 1144046258425413678) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 6493992581253686394892) (lf 6510288981) (lf 6510288981)) (lf 16577650871)) (node (node (lf 5704425491) (lf 1135030262339436640) (lf 5704425491) (lf 5704425491)) (node (lf 4362575925) (lf 9298167931624653324364) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 9002749779680795328532) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 15033958558) (lf 139648580960286) (lf 15033958558) (lf 15033958558)) (node (lf 1468229559387742274) (lf 882786895388696596) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16040911015) (lf 1071946878650286116) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 61026184060943) (lf 139651667968076) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978770662473870) (lf 1130533262130511942) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175194287) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 1335312) (lf 548869) (lf 548869)) (node (lf 91277957943850287122169894) (lf 139652204838996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513262256791060496) (lf 138004279394384) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 140203773452463)) (node (node (lf 9195012228) (lf 954858789453594670) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025301) (lf 7527136372163099492404) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777879) (lf 7969732107153134878732) (lf 1777879) (lf 1777879)) (lf 9372058511608756486326)) (node (node (lf 117110136283283) (lf 1144037463741677664) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 1080981572540874836) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 7969786154746709934100) (lf 123709958095064) (lf 123709958095064)) (lf 3244301)) (node (node (lf 1351843) (lf 9371756724247253647390) (lf 1351843) (lf 1351843)) (node (lf 1761479) (lf 1130531059751780372) (lf 1761479) (lf 1761479)) (node (lf 1908841) (lf 8781623046772594769956) (lf 1908841) (lf 1908841)) (lf 3391821))) (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (node (lf 7010555477762724118670) (lf 8264952087519248678956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632900) (lf 1130538762238869612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662547)) (node (node (lf 112711552835717) (lf 131953476263988) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 1135039059573309492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 9002677718788222386190) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 118209782210711) (lf 13690830864) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 1130484879457419272) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 6789194535126662774806) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 10847144912193109418018) (lf 9371909846634584522782) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15638143113) (lf 137999850012710) (lf 15638143113) (lf 15638143113)) (node (lf 15906726091) (lf 8560181070686570725444) (lf 15906726091) (lf 15906726091)) (lf 3490135))) (node (node (node (lf 11074084997) (lf 1134996726899245086) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607919) (lf 8265096202707324796972) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426915254343) (lf 666607517010395144) (lf 65426915254343) (lf 65426915254343)) (lf 139104664576213)) (node (node (lf 96217938911367) (lf 954868685058244672) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515577) (lf 1144046258962284598) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 8781388847497343172622) (lf 15101305045) (lf 15101305045)) (lf 1139548161054572732)) (node (node (lf 5973155861) (lf 1144013269854748688) (lf 5973155861) (lf 5973155861)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 792723699739787300) (lf 15906709733) (lf 15906709733)) (lf 3178801)) (node (node (lf 15772000427) (lf 112161863598126) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 882806686598234139) (lf 59928820162629) (lf 59928820162629)) (lf 139104127639757) (lf 3162467))) (node (node (node (lf 2617434119) (lf 1966243) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9076861008551869251592) (lf 135804116066455) (lf 135804116066455)) (lf 13798732086116386258998)) (node (node (lf 10035389090457605734408) (lf 1008922871206674499) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1564861) (lf 1135039060378615872) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 8559964871516177481748) (lf 8523603999) (lf 8523603999)) (lf 8389402689)) (node (node (lf 10551960982613777399822) (lf 1144030862041055248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 1130500273023090702) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 8781532974780047196196) (lf 7449927751) (lf 7449927751)) (lf 3440961)) (node (node (lf 130304007577741) (lf 112163071557696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1130533261996294212) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1957999) (lf 3162487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221931) (lf 139652339056726) (lf 131403519221931) (lf 131403519221931)) (node (lf 16309199059) (lf 138005219033168) (lf 16309199059) (lf 16309199059)) (lf 132507192107241)) (node (node (lf 11476770955) (lf 131953073610798) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 9298023803242437673012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 9002749775282748817420) (lf 778333) (lf 778333)) (lf 16577798329)) (node (node (lf 954862087049461892) (lf 139654083887171) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980123837) (lf 1144046260975550548) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 6125057705276382412822) (lf 827459) (lf 827459)) (lf 3408145)) (node (node (lf 1351717) (lf 7896071241543333707806) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 1130538756333289492) (lf 15503777927) (lf 15503777927)) (node (lf 197919140266084) (lf 9003056033251550101540) (lf 197919140266084) (lf 197919140266084)) (lf 3178833))) (node (node (node (lf 872488965) (lf 819741998096760862) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715618958) (lf 7527091331768779194412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726246480931749908) (lf 5534653800828964536328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16309182643)) (node (node (lf 25839664226315) (lf 864791188510081078) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015777091735) (lf 1080969475899523126) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 6789077437138304417806) (lf 2056415) (lf 2056415)) (lf 2089211)) (node (node (lf 963870386419851410) (lf 16912449552) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 882780298318929928) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 828744800177422358) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 100617059360903) (lf 1144046257351671838) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874094915720) (lf 1130534359494672422) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9224444023324234301610) (lf 9076861042636729712710) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 11543085091) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564880044) (lf 9298167914032467279916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151174) (lf 675614716265152520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443547861)) (node (node (lf 783713206178758790) (lf 1008911876090257472) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 1080976073640476736) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 7969741115451901263886) (lf 14832804045) (lf 14832804045)) (lf 8523800687)) (node (node (lf 1261056277933637640) (lf 1135007169977434128) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953575601) (lf 1130511268005314572) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 7231952429390097743908) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1130522266074546232) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823949) (lf 3211625))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 9371810776238875213870) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 639588118269378572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577880279)) (node (node (lf 12013707411) (lf 1008923970718318659) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 8265096220299510841420) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 6789140490831622602772) (lf 15101321375) (lf 15101321375)) (lf 3219847)) (node (node (lf 12819095695) (lf 138554572242960) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565910645915652) (lf 1130531059349127182) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 8560181053094384680996) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966907023) (lf 1130538759554515012) (lf 14966907023) (lf 14966907023)) (lf 16175194347) (lf 3342711)))) (node (node (node (node (lf 1335429) (lf 117653516083216) (lf 1335429) (lf 1335429)) (node (lf 131404458762415) (lf 16913399932) (lf 131404458762415) (lf 131404458762415)) (node (lf 16309182611) (lf 1130533263338471512) (lf 16309182611) (lf 16309182611)) (lf 132507124990184)) (node (node (lf 1155085) (lf 1144009973803499566) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 9298077846437966217268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778323) (lf 7969786150348663422988) (lf 778323) (lf 778323)) (lf 16443449529)) (node (node (lf 3691241495) (lf 1008893184392282128) (lf 3691241495) (lf 3691241495)) (node (lf 1548461) (lf 1144046261109768278) (lf 1548461) (lf 1548461)) (node (lf 843843) (lf 738672807629848598) (lf 843843) (lf 843843)) (lf 3424537)) (node (node (lf 125906229502117) (lf 7822338308443889827870) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995717) (lf 1130512368188047382) (lf 15637995717) (lf 15637995717)) (node (lf 16175145191) (lf 7969822198936891752496) (lf 16175145191) (lf 16175145191)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 954849988058832926) (lf 1409392645) (lf 1409392645)) (node (lf 26941189365777) (lf 7527136367765052981292) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 7969624018563054534664) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415221)) (node (node (lf 9961376916589078724614) (lf 1008906383028650038) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 100617327796375) (lf 9298077847537477845046) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967398977738) (lf 6493992582353198022670) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 8389566573)) (node (node (lf 1543675913) (lf 1144008871808172048) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 137997836746760) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 7231871364596804927524) (lf 7315726437) (lf 7315726437)) (lf 3375405)) (node (node (lf 1035927981531652258) (lf 112161729380396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679563) (lf 1130512369932877872) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 9076870070726705397868) (lf 68726792233005) (lf 68726792233005)) (lf 3539291))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 7084360467899201519662) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7969786148149640167432) (lf 119311441748167) (lf 119311441748167)) (lf 139104664330421)) (node (node (lf 26939175854089) (lf 1144019866924638272) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526453) (lf 1080980471687053376) (lf 12953526453) (lf 12953526453)) (node (lf 1810637) (lf 9076590795872761413646) (lf 1810637) (lf 1810637)) (lf 1148555360443678942)) (node (node (lf 1548437) (lf 131954280759312) (lf 1548437) (lf 1548437)) (node (lf 565315) (lf 972854491231772684) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 8560118002699601379364) (lf 16443547813) (lf 16443547813)) (lf 3506487)) (node (node (lf 90671650296583557193433100) (lf 123157382692916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 1130537659237564472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507057627309) (lf 3195245))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 8265105211006091182126) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 6493929530858903093260) (lf 53332287348821) (lf 53332287348821)) (lf 17114783927)) (node (node (lf 14161436819) (lf 1135024762163740739) (lf 14161436819) (lf 14161436819)) (node (lf 2056371) (lf 8265105227498765598796) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 7969732111551181389844) (lf 2089183) (lf 2089183)) (lf 3482023)) (node (node (lf 1581215) (lf 123155906297886) (lf 1581215) (lf 1581215)) (node (lf 125908377247941) (lf 1130494775867523092) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 972867685371740196) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 26941189349415) (lf 123158993305676) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855441318030) (lf 1044943972181000219) (lf 130855441318030) (lf 130855441318030)) (lf 132507192058031) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 138549404860432) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 1080959579623637036) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1130537662458789992) (lf 64327403610181) (lf 64327403610181)) (lf 132507124957360)) (node (node (lf 11610988683) (lf 864790088998453300) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508519) (lf 8265105214304626065460) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 6051198666989325418510) (lf 614427) (lf 614427)) (lf 135256306548920)) (node (node (lf 100615985488019) (lf 11543085072) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 1144052859924365436) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 8781388851895389683734) (lf 942147) (lf 942147)) (lf 3440927)) (node (node (lf 1026915284114751620) (lf 9371864810638310735902) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995657) (lf 1130500274633703462) (lf 15637995657) (lf 15637995657)) (node (lf 1974505) (lf 9076861030542101807152) (lf 1974505) (lf 1974505)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 1008893184392585246) (lf 4630683653) (lf 4630683653)) (node (lf 1369129474381430800) (lf 9298023798844391161900) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9002984002601856041108) (lf 6789041405042750504968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724904574675183108148)) (node (node (lf 9961448981879698046982) (lf 1135007169977540662) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361651925158) (lf 8265105215404137693238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 738668409583337486) (lf 8389402717) (lf 8389402717)) (lf 139104664527069)) (node (node (lf 5972877321) (lf 918833285130780688) (lf 5972877321) (lf 5972877321)) (node (lf 17114325175) (lf 1130534357481406472) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 8560036937906308562980) (lf 7315693637) (lf 7315693637)) (lf 3506477)) (node (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1130533260654116912) (lf 1663115) (lf 1663115)) (lf 13429788191944442740780) (lf 3440993))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 9297969756748374245422) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 7969885227341442498568) (lf 135804116164807) (lf 135804116164807)) (lf 69826975031351)) (node (node (lf 44531361882121) (lf 131955087138892) (lf 44531361882121) (lf 44531361882121)) (node (lf 516139) (lf 9298122889031309770816) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 6051207677487115059220) (lf 8523620447) (lf 8523620447)) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 963886874261880848) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1130534357749841932) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 882795692287361060) (lf 7449944167) (lf 7449944167)) (lf 3506491)) (node (node (lf 130303739125901) (lf 123157516910646) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 138001863278660) (lf 121509793800333) (lf 121509793800333)) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 13356032135) (lf 1144008874291871788) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 7527091336166825705524) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054346977364) (lf 6789140486433576091660) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 140204310421687)) (node (node (lf 5704425477) (lf 1135030259721961539) (lf 5704425477) (lf 5704425477)) (node (lf 4362575917) (lf 9371954907919625748556) (lf 4362575917) (lf 4362575917)) (node (lf 6510321753) (lf 9076536755975767752724) (lf 6510321753) (lf 6510321753)) (lf 3227913)) (node (node (lf 303139) (lf 9371720695450234617886) (lf 303139) (lf 303139)) (node (lf 1468220762288046086) (lf 1130511268542185492) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16577781959) (lf 1098968476817162276) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 25841409253391) (lf 117661971955796) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 1130534361642156102) (lf 53331750395921) (lf 53331750395921)) (lf 17114718443) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p24662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b6a78bcd7d07e232fa78ac18100ba39962b68e649e270acc0dd4f1186ae00d41b74f0f853e1ee43998ef89e1b3bac77f4f0b888a0a640984f098ade399a781cd791af63b8c1cd8d771e0634ec02e8f011aa63c1c37e87f50fc61a3c34a8d811afe188c35b863b083e3c12783c085006a3c161cb8d5e9e070e6c6bb85751e023b6c6a94f0187363bfe0a48d769ca7072c17d466b9ca61dca333c66b0a2a199a77ec0351d6d3bb622d8efa9dc735e46b58ee31dda35e277dc13d1a2d3be60c0856f03553bde2bb8e1e9ddb3bac7768d810ad6399a776cedd1a763bb468b8ef1056604f46a94ef59dd6399a779c7f90f7a1412778c5771ddf06240dd4eed8aee062415d81ba847f0d2411f4edd80be3bac76e80849dd700d41d08d5e9dd305a465f4ee78aee3b6a772c1f903513b8e76b868f1dc335ac6bb805f1b023b4c3bc87f30df602140a28ea91dbf055467a4edd8e061d843c18e609db7387c76cc13f1a2d3b5e6bb8ed58292354a769c3590ad6111c1c14ed1842a0d42767c6230cd13b36756873483cb07940ed82fa9d9702bc0074ec9884a33d221ac011003a10d4143810e9d8f1ee43994ebf8f023afc2c44e799cf21dc2761c1e71d853b16760858f1af614ec0f38d5f1d870f840554ec18a6e163a75fc7b90fa53af62c78ebb9cbe38fc3e640b580f634ec03e8d6b0ade01d465f80030002001400381f9016a06a40af87350ec21e0c1c18445088e04bc15a8d809d7307ec0d44eb786ae150420f836e9d6b1c0c238c7610f06397a1bfc35906fd11be23784ab08e13ace206846c9d6318942aa85329d5f10841b7429785460a5a756c7610faa162a755c3950b1e14ec6af4ea9806600bc6424ea78ad611341c14ea582da39fa162c7b90e010b0e16182ef05893a8e0218e709c7705fc71d429783020a5a750c181053e06ac7258590816b06040fc81a9016a3a7e398870d8fd21c3274ec015002204aa74dc01102590a5e2b2806703550a4e14b82e905253a66278838708d11e9e03f87a69d2f13dc2fc86d69bc70d0c6f14e939d263a5637386e514353a4e50986e314293a4625484a3067e1b6a099c043010e006c055412f826600740974e1d8cee3872332c5610a72188c2c487cd0fe61f9c3324e8f830e01340cd4e8d876e0fd2745c7fd0e7b1f8439e409387f60fcc04980ce9d13158c2c74e878ef23982742c1c10411068e2ac81a29d07169430641bd867a0d040de4e8186760af273fc0ed025939f629185250c1939ee3b087d49cf31fcc3bc8e5e9cef03b40874e75821a0a42739c08d019d39c604680aa9cdf16040de47558fe21d52736c40f0c6139ae3bd8e698fea1f8a0e2c18b038a00aa733c05f1c8d399614f81aa9cc7007c2994e618ade397e1ac83809cbb0d6403583829cb706242be85329cb31db437d4e578afa01c40dc4e5580da38da394c0850e52394e3fa86fc9ca31f443a4c7e90e91393e2c68e4d8352392e3b687cc8e8f1fcc3a34e499c7e1e3a723c359070202143bc8e458fe61bea721c1c3044d39063fd87998fe21e62315c5330d6218ac25b436d86ae0db21bec35906f938fe3f98778832305fc0c846278d62189a71ec3570a760db20eec1dd05f5189e31384b69c7709b429e803d032538e629d858e9c6f070c04880ce8caf195c36346dd89f60d1436e4e3587fe0392719c4cf06e20f92341c6af09e61a0c36d4e3182a60ca408b81649c5f167c31046478caa191c2994e2d8d5e0ce436e4b1d88a62c6e37a871e95c72b8c58e86e316351b2626a86c89c570ef435984f70bfe1b7417885ae9c531ab436386c90c4a153c2994e27830e011c2ab828503411bbe00786ef0dd93896357866d0db612ac31847178fe21c5a704c3431c11388e2af85909c4314f40c84e1f83120ac40dd4e1d867e1b621a8c1890aee06e210dc0910436033a106c6690a1a163a079c1691c1e04cc096833b041a03cc07a82fb07da0fbc1a884b71bfb13340be400b801600046fe4e1b84c20bea70cc6530d41385e12c82be9c1f05a470780ce9c2b014c0874e1380a6384621b810e9c1f008c0964e0d8fe61f32705c0ed0261382635786de9c0f0d7c0c3805500550f762a883dd06f1381626784b68fcb38142c747db8fe61f6a378c6f10fc938166ff87ce9c071ee43bb4e0182d204ac01180ce9bff1fd439442118422082c17d4dfd8a76163c6ea836e8f5b1f7c3d64dfb876e0f926f5c6e114a11c6e6f5871a9bf31abc36e4df78b0206ea6fac60b1bdd37ce079812a9be303b40954def876e0fe26f6c0cd045937ae3ff87ba9bd3042c082802a9bcf03340e1822c9bcb133c21d4de38d5e13dc30586dc9bc306242c181bc8e0f1fa438347d98fd21f626efc6ad0d9137763fa87728f4f160c0dd47a18ffe1e8239cc7f90e711bd637a87a48eaf1e9c3e187569bb71ddc3dc872a8db31abc36c4dd98016000429d836d1baf163c6eac7730fea1f3a6e9c1c304510b6e16d82a89ba3062c0c682fa9b9f070c0f84dcd85d608a23e3c31f0f8d1bde37b871101c91d363fc874c86c70d8c1b284b69b97102c2294dc984b2371e0e1831105f51f1e12b82a88edb1fcc39646f98df21db2375c6eb0f8e14823a1c7e10e851d063ff87409b8b103421e47f78ff21fda6e1c7631b831ffc38d47238f861c8a6dfc31103dd36f60a984e1064605926ddc3bd07e5) (q (ReplayFast.packedGroup 6 0x3aa4799c0d101090e063c183809cdf01ec0c482bb1cdd1cce1af80b50ac63a2476085350e6635ea781cc5100be3b7638187611db31e0c05a87ef8ac6397a106c565030206ac39a87610faa1fbc1064e459e4e3b622c5c0b518a2162c7818e451e5604fc68b8f271a76159476e87350ec21f540a28cf501da3cc671c858f1abe14e46bf82871c253c9e0c48f269dbb02d42b2818103523c8c76e4f2f818a00aa781c0b50b1611d4764c58707613aee22483829c8b314476a858b98a202d46bb8ebb1c8a1a4434b8f2b1b0235fc2b085391d92162a776c29905461eac69d4ec98f9e1fd43b980b50a720e546af8357006a3c0c764836e9d73060475c4e459d7635dc6288d531dda354c75d8c51027a050c68b8cf500fa39fc0af8169197e016406b8155190a3aa404580851c8a02da795c05d1e56062469d4f2d83120aec3d347a589421e943f887b29e57017402d8d3b1a2e3c9e15887a69e4715947724f219df6314278ec53b1e33157c2c64ebb9aee314405a8d6b1e321a5c6bf8ebb1e253c666288d53028631446b5805f016a158c67a8155190a3aa406e80851e2f1c0c3b087d50b213bce77987969e2714e47444ebb80be02d42b18eba9e1f1f343f9877907013c362c08f129e0b169c25b4e459c8a1c22781c0350fa61ee4380808501ba05546424eeb9baa3a22756cead0e0539ee73d870288c7182c704445f88c6117a770c14519e90fbe1f784b69dbb07ec78b45eb8d9e17aa3ebc7f50fad0fee1db84b687ef0fdc25683fa9af31504212863e8fbb057c096475b81721b7e3f987088cc71fa43ee43df87be08f22b6c089017109e60b4812c842f1ffc3ad82e482db345c0b5cd53027a314205acd7902d602d403e80731a2e314410b869902d9085e0398c5100fa3b8205ac16b00ae35e46b5856d016a01bc0388d171a7615bc34c868f0d2a35dc6c08d7f08923b4c31182a30dbd02d66bc816b0ada35ac5ce8c511dba34ec2b786990d1e1a546bb8d811afe3c0c22386230f021ee43f686690cc60a6415186cf1a2e35f405a8d470c26051467a820f86a60b6413c828104a2085c10782fa816b01d465f805701ae3b9439687f30df6021477580b51aed3b960c08ee49dff046c1c14ef19bfa05f4771c4eb0a0d3b76628807b1a2e05b434c856d9aa615b40378d17074e3b8a2b6cd531ad6314477f8d531dc201ec03a8d3b197e3b74068856c8fc7142472f4443853a3be20b5c16b18a235e41cf84428f5706243d3463b8cfa0b0a221c16b18a235e46b584430d321a3c34a8d771b0235fc2b584470c463bc468b8ef71a7601ac769877b0f021de43fa87b90fe61f8c3f687ab0cc60e946af8541083e18ec370847e9de315ac1ac80691d4e1e043dc87ed0cd20a641518ef11a75110e6a983a71e0a35da21fc43f094a110a782c1471e0333d4773c045010d3a0e0458e828b4301ac2d04ee3828235da76fc67d08dd3a0e7418ed29db7397c741c0b91ccb1c343be47c9896212b423447478ee61fd40358e8288e3010c04343df8e8e1cb20b8c56f00d611c20b5cd7902d605c41ef8f011aa61a547864777853a06aa1efc1710a1a14246b5805f07be354c34c868f1aee36040a2813f1da6111c67a8d170f0203b43dc87ed0cd20a646f8813109ea05a41fa84b108d10f7e1ef8d6a8e670f841bc42a18a1e1434284844d1d4e0a8436fc7810eee19a22d0ced31d8e1a320b8cb9d02e2399436f8d530d321a3c34a8d771b0235fc31185a11ad6051409f8cf51a2e0d4c0aa8c8501a232fc0b480f302fa37f423285068b430d6476984470ad61dec3c087f50f721f2439987ed0cc61b343678d7d0ae23b443098d3b030206a429081f50b421832732c05d00b23c8469d46df87be3c62346c1811cc90f7e3468d810dbe0f7c69d46df9e4615b67738c8487bf017414f8f271df105c66a380d701ba32fc64283df0d321a3c6bb8d811dbe35ac76d8d3b030201742b6817103ea06a439787f50ee63b8c78241719b022e74739817102de0fc436f8d7d0d9e07ec4e84edb8d323b6c6bb4edf87be1a3c6c08d4701ae32fc02f8edf1e3a34ea1efcd531e323cac6c08d5300be3b7c1ef8d3b1e1e1e02795cd530d1b1a3477f4f298b4616f2793c7350ec21e0c78f4f2586a60942791c0dd01a2351c790ccbf06a3084c1a84f1f80be3982763cec70f013c760c0856b07be1e043dc87331df206a414c82a303ea380468b4edf9a8e037464285771dce354c70f8d17026e3b7a1efc56b1cbd0f6e1ef83db096d117e22f84b69e3713c425b4ee782863b7a771c03506ae0374642836f08423b7a770cefb1aa53b5e2b385e88a23159c72f416b9af214440b5447188e21cd2288c5110a123b5c6c08ee31a763b9c6a986990d2a3b84786cd7f0a823c12773c05d053e06ac39687f30df63c340424ee39dce3b8c6a94ee79dce3c667808d6a87b30f6425b4f078cda14ca781c05f1da53bd60a18cf502d239fa773ceff0a123bd2771c6991dce35da76bc68d0d1e3b5a360c7f50f9214820eec5e10bc61b040ee47778f721fb2378c6f10eed1f9e3f987e69d071dec730416d827e35da0b5cd79173a3c0c7718575073635dc7808d530d1e360476d8d3b030201742b68f070e021ee439981ab035204fc0a2829903ea345c67a8df102d605b40b486db197e07e41018d471afa18547414edb8aea) (ReplayFast.packedGroup 6 0x1dce03784708e5b01ac77c41bd831206f20d1c18703451c260c48e568dbb1ac473646db8d5e3a5a36bc06b1cc11b2635686c88d9701ec70f421b80ee086a318c6b10c6107360c581cc8d8f1abc36b46c58d5e1b6a0dcc189037106de0c481b68343061c0d0419d830e06720cfc187033d06d60c481b486f30d7c1bc45af8d6616ba361c6ad0d8d1a0e35686c488331ab43614265831a09921b2c3650831066e0c3819a88c71ab4365446180f611821a8c4f708c50aae03d8ef6835701dc1a840fd867e1a0a079c6af0db902fe03f8de0816b01940358cb480cf0bd417882be801702fc00580f300ce01bc05a8587010e012424383a8817f002c6b587d500ca32fc079806700de05a404380150259002e079806700de0d840d58f271aa60e746bb814719ea03b40c480450056022405a83991abe14ec2c18387055639fc6c0815f02d2158465f858f0f9a1fcc384800b017e07d40dc400b816a03cc03381ab1e4e354c1ce8d77028e33d40378387055636042b083991abe14ec752836101da0624022802b077e163c3e787f50ee62e74000800b1d6e106c07e46ed8dbe1dc20d5c0b501e60e646af839d1aee34ec2b280670b1638e467a87cd01da1fcc39680b50aca0604079806700de0e1c376812d035605a40318cbe82b3142c2f440fd9afe056407e4e4d8aca060476681aa8ddb0e1c14c80f300ce01bc3764e0d80e2062410981b89a2f1b94554406781e6019c6bb8e0d01e6019c6bb8d1700d20e746b5406781e6019c0388e4d1a2d019e68b8d3b1c9e35dc09d8cf500ce1f5407980451af701cc04347b589420b946bd87b49c9f03cc0338e0c9c9b04ec7804e45811602e21eec03f07b938361ce87d49c13057c0be4df7810e01241d443838ac60e0c7068e888ef306042b183591d121f343f9872d0ef23bfc0d54dc980de021a6bec33b1b9135ee3e1875e837701c40c48e570afa087411081ba9a8f01c404342ab81da0aaa628c267021d1f5605a8d6b0f4f158c1ac8f0f0b210836038820c8e6b1d8439a4797868205f21c1c18106b21cb43bc81ab1e160e0a155c2bb026106ee0dd82ab05f51cce0c08e2303f63932381c3b707d11c060c081fb1c9d1bb6098868d802a021a313c4f31c11162e01f8e391baa0f72232cecd0d1911860c482bb1bed0f66258847286df0edc1f942b5831206ec0dc82ab042108360c48f0c82d71fe43cb40f398a203cc69d805d016a03cc69d85650e060d8415a844518a2189c67a836f1a2e1184233846500fa360410682991be2162c6af816b07b1162e05a8e3902d71f4c3dc87011e6903ce381816b01e635dc7228c5087bb0d5c29d8eae87b3014c05a8b9d0b1e3b0429a85391af635fc21b837907ba0f6215acc51016a05ac2c582b51b02158437680ed0e0601f47938e0b1a760a640c0805d03561cd43b087d51e611c0e05a80f31d911bb662880f31dc235da15ac58b02d6314415a862719ea382c02b807d00ea35ac65f8edd1d51189e0798d77028a31422c5cd1706df03cc6bb813f18a105b61ac8eba82d703cc6bb8ed518a103f631384b701ea1062079c58b1a8e314405a8b9d02d603cc222845908b6360468b805b027a354c776820d0f4e34ea079c16b18a205b4795816d02d6162c6a38c51016a2e747438d1700fa1c0c75a8d810ac21ccc67a8031010a03cc65f86971afe14e42c787cd0fe61cb407e85830af634ec6be8181040606a207ec73319ea01f470f8d3b030202d41ca8eab1abe1f3c3e683570a761fd43f987730dda1cb41b781a901fa3b2a399c07d016a382c14c82b11a76060439981aa8e0705ac05a87031cde1d8469d87d50aca3aaa76cc4251d8b0d5c1b74e8782da02d47438d3b0aca3ad46c082970e671cd43b087d50e66163a75ac69102d93a1e628816d02d6162c6a38b9d0f4f062403f85830f4e06e409b82ab0422055c67a4e6f8e061d843ea816d02d602d40c487a7072a0acc6af8d810a7632162b0858c82db31446a9816d00ae016c02c8d171dea32fa0b6cd5302da05ac03e8c851e723142642c16b0b16351c05a87030ec21f547908c851b0215847554c85816a3aac2af85651afa39bc69d4777830206aa1c0c1810aca1dda0b5cc51016a35ac1ac856300be05ac1c084451d6a0e0a399c5391d0d0e066b58c5100be0e0468b8ec51a763b6477d8c5100be04bc78187810f721f4c3998c851dd13c0e78f8c508e6702d47898e891afe14ec6af8433009e1cca77dc0b50ac60a861ac829905423be276ccf031ad53b166b5816b0702345c2c58d4703120ac403d8e1f036a15f410983f687030e046c08d6b02d6314402f8359016a3a9c75ac7810f721f4c7898e878d2e35fa737c2151cdd0e066b5869102d7314402f80b51aa605ac69d83811a2e3a1c22e84451b020a7c1064e8798a2017c76e8d5302d634ec1c08d1718a2017c05a85630b16351c0a18cf51d6a006c0088075197e3a1c6428e0d1d893ad602f8f368a1b158c75a438198a2017c05a856306b2110c150c7350ec20e020b5cd5318a2017c05a856306b2162c6a3818902d611141c187810ef21ee43f987d30fda1bec76c8d811d12143415086691a2e0a6403d81b50426050c65f8ea919e93b66628816b1aa6117477d416b9aa6314402f816b1a2e01ec76c87610e063ce60a18cf51e6f39fc79ac169197e3aa60aa8c85990a))) (q (ReplayFast.packedGroup 6 0x33146b64eb19aca359c730c1e70c220932678cd131a3a38f40f383c1026502ce6ee80630302057c096812f1cfe03a414c81ad01661bbc6788c81007e31ca678cd77006e33c26acc06319f60e046894d5586ae018c0c08d5492d312344b44d41811639846bb4cfb8a76163c3e787cd1bba3ac46bb806f08e23c7a662cd3d0dae38fc3e685931b05083e00784750752012467d8cb5198632f477480b51b9232a422483850f0638fc39a87cd1d8233141c08cb916ca04ec64f835307ee184412881f5035a0a641074cfb801e11d41d48049001633ec69f8d3900ca158c72f8e3f0f9a3b046a08dc91a1e356406a8c7b03ce0f840994d599a7211242b18e5f1c7e1f347608d4107ee18444b54cfb801e11d41d4804900163ba46ac8cfb1ade021c0378d1b08923afc06a8c8902763b0e0aa8cf89d7f11d43ef85031dc625a2379c06f08e2322404580b702be04b473f80e919f200dc3794cfb8092021c00d801d00de002c7a380d51d863afc09d8f4f0dae11243bf8e3f0f5a1f3423f841b1d8233ec70a8155050e3c2c6474f4f99063d260aa8cf29d7f34547a486d70a6e3afa761c503001533ee67d8ec318e53d1e0058f471e9b1b5c7a5c77d0f263d127a4cc751d8634727a3c47500163454281813b19e63d1c0aa8c829e8f002c0458f491e8e25a27a4c063023202dc36f878f08093d1e3ef8ee29e87106c1bc4d59801e11d41d480491ab2355c043806f1e793566007847507520124043806f00363ba40058f431aa21b5c3be8e3f0f261f347a380d518fe3b0c7608d589e8f002c7a2c50308093d0e7548eb180c61db471f83810dae3452007c00b073a01cc1cc800f196a34fc69e847118f603542818d3718f6393c758400f873201cc005800f1e83330c65d85650a7611c46348dd71aed3cfe09d8c729e770f7479d47dd86ae022c6bb803b0fba1dc277ac35701aa022c1e487dd1e851a363e7858c801f0e64039839d001611c40078d831ac23bd4643400f80e611c403181810d1a3cfc7a08d1b1912022c01d83c9001e3b9c67c400f86ae03ac210800f1e871dc41b54f4180e6159471c858b0f9e37746bb8ee718e53cfe7738e1f9e1a344a346c07308e2018c0c0868d06ae387c64480d5011600ec1e487dd0ee21e3c1b5847d08011f7636f800f016e03a43ee4e1f8aca14ec71c858b1c9a1f3c14c8ddd1c163cea346c07308e21a3470f812c9e7b050468d4f3b9aee31ca79cc147193d3cde1d18d5c9cdb036c7364e4b9c96380277fceff1c013cd60aa80949e631f34795ce3f0dad3c8e1e083c701563c860f38d849e3f320c63d8c810dae14ec71f87cd1d113c0e0af80b69deb15943ff4e1f8262057c14c8d631a6e320403185650eee03540458e1e9cdb140c78184049aab022c01d8e6c8ddb02e4376836a99df3bd4677813b1aa93c3e68a8d1318ea019404583c91d0f3a1c05c4f0d99e204ec6b04ec99aae31fc7648d4e820f041c07c4f0b8a72163a6bbc03b1aed3c0e3c987d10b253b3e3478ccb05463b3a780c5411d893bfe3b68ea89df737541b44ec78eee3b1c1c24ef99a9204ec6764ef789f20cf40ba4ef58272050467b4eed8bfa0fda774c5650ade35ba3fac1f90fe91fce03287f31a1d3b8668780631a2a1fce3f98d109dbb0a746bf4ed584b603e2765c1890afa3bbc015825f01f139b67368d769d9300ec6bb85631cf13aee03887ea9d6b31d468d8d151a26158c032803b1cf235da758c03b1aee1004757c7930ee93aae39284a09d531f342c9c5930a121642753cc750892321a397c181053a0e04726872f0a1e1bba752c5510e053a8627d81749d3f019472b8e9708c215dc0dc81f5017a1c2c3868ddd0efa397c284856b1ad232441e4836c9d2f019463d8d371c9e022c05b8e878e161c346ee877d0fc71f8c1b64e6f81b6035463e4e6d801e1dc2730c6ed016d395e03286d70efa1c3405b80bd011607e463e4e4f98f60f2469b4e4b9c9638e2710cd4f079231fa70fc7310e1a02da707ce390a7600fc3e78ddd1d8938060318f229bc315940d44d818ac6397c72484049aff1b5c763872c9aef0f2471e4d6b806e10841e4836a8fe31fc436b4d5f8a72164a6a9c0370ddd34ee0a38cf899eb35b40a38cf2997f12ac25883f4973b118466547ff879200ec29d8dd71c791fe614c86868feb02e474f81a88fe71b5c2b781f90fe31e0c39a81a88fd708543f4c57d03711f7e25187de8fc30a6409747df894e0fd20eec54f03b91f562b28ea08e03159438047cb8aca1cca232c56508c91f1e03a8e008f8701d470747b980da021a3dbc05d1dc91ece1af8eb08f3b0d64753444380d6110a0bfc17f1c41195e356865682c3054c0b0416782a6059a35ec6a90d79064e0bf819286d30d5c1b4436b86ae0daa3b7c2c90f8d05960a9816482c7054c0b141ad830206b20d4c1810351069e0c081a68dab1aac36a438586b20e123acc76f0eb11c963b787248e331dbc38c478d8f861e723b0c7c30f191bce3b086f28f031ee43c0478b8fc21e2a388c7e10e211d3e3f8874e8ebb1fe43ae46e98ff21ba23c3c7f90f0d1d7e3ff875e8ea71ffc3a947b18fbe1faa3c9c7e90f251c163fa8704801f1fcc00745218f961482250c7b709411ebe3d984a08ebf1ebc250475d8f621282172c75f05c91ba63ae82e4801f1ba400746f38de6003a288c0650a21) (q (ReplayFast.packedGroup 6 0x3846348773195232d40898cbd0ade02d422483850efe1e0c3d88735035a330c2218400835b03a465a800b001e044c65e856f016a32dc08a80e118d21dcc6548449070a38fc3e68590822b03a465a800b022632f42b780b5022a33041d383a3198632ec71c87cf0f9a37743b68e3f1aee1ddc1c28c690ee6046c654411581d232d400581131e9a32f2089c39f00e60e647a040e98226019407481151a7a0e9c1d18968822b044c005806501d2003c69a81151a1e11241bf877d0f26036c7a2411581b601bc3b981ad074a045469f41ad98f6019469b8e4f00763a5c0af8e7f19d6108477a836b0a3239e208ac0db00ca158c7a58e5e81d3044c032800b0dae1e0c39a856f01d207e40d680db0efa1c3405e81170226019400586d70f061cd42b780e903f2036c3be870d0b7e003c3f940e9822a0e9c089800b001e03a46a48d1108fe140c737447f8226003c00580e91a2204541d38d4908920dec75f41158226002c36b87830e6a1df4386856f00ca0dec007811501b607e405e81ad0b7e045c77041158226002c36b8e3f0f9a15bc1bd800f1a9603a477081151cde11fc281c47502aa3be208ac00f02261b5c6a58e3f0f9a15bc08a847f9a920e8c71c8d42822b003c089800b1a960dec0748ee108ea0ea402484490dae38fc3e6877f0f5a15bc7608d4d0aa2140c08a847f07823d0a074c6d70ef60604032835900de1dcc7378e5718fa057c0458e7f025a33b40748d528b7f1bbc05e4113801e002c0898d351a72036c1cf8073073234fc2388d371c9e31ec2018eaf1aed044e005800f0fc216fc1d28d5d074e35b46a287f50226320a3fac1f901b6018c66247e1873e01cc1cc84711cde018c3f08cc90aca38043fa876d01161f346454cc983f2018c6b18c89198b022c01d83c901721c2c6ee836d0a121fd23f0cd4b1a8631f42b287ff1a951e7621c810e8ddf057c3f081ac8b7f351477f8d6e89930f1c71e420f9d5e100a057c0af073a3cda057cd6d07323582007c00b001e0e9c1cf83a5015e32d46608cbd197602d42b7820f195211241c2877f0f620504200ccb91d9e1a54664420f8ee63724634802d008a0f2464f84210e8e0daa08ac6d71c921002057c00f074a0e7c1d3800b015e34e469e8d3700ca0454687844906fe1dec382843518f604ec0aa8cea822b01bc3b98dc918f6005401680d5025a057c74b40af801e0e9c00580af0dae1dec6ee8705022a083c21a8c87008611c43b9801b1a323c8c0aa8cf7099200fc30a836d0a7e3612264ccf719de00fc1a9836d04a614fc790443581aa16fa107c00b074e045436b877f0f5a1dec3828ddd074a10d410780d509920114043801d02aa31d4753814118fe140c23f841b083e043c1438c8e8993002c36b877b1bba1c143bf87ad022a0e9c1d28435041e035426486ef089204ec677850308fe107c34a8cfc841f002c1cf83a70b7e083c0aa800b1d4e3afa107c39f0016132410786ef99be00fc210836b07820f1c09981e71a39132679f8380886b1dec3828ddd0ee6372401680451d6e132406a843489933adc2df843598e6323c210836b0d2a051c710438198ea35ac66f411580161b5c3be870d00c60e941d3811501aa32043b98d1302aa3c3208ac3a5074e3584005839f022a344c107c4491d7d045603787731b92320400a808b1e0604b2057c00f073e0e9c6b680af02271dcc68a813b1e9102ce2648506815f003c1cf83a51aba0d5c1d38d6d00c606040058c8301aa022c01d83c9015e34540058ebf0a0610043c881150ddd02be01d8063030201bc6e4804519e6108477a400f8016003c10780af196a330c6608cbd1dd20e8c05a8cbb0a761d1c6bb8c690ee6163465487cd0eda38fc1c0879d19721a4466540af841e003c0058cc50752044c1ac806512d2060477486d701661dec3c180d51bba1cd421a8d6319121dcc68d8cf11b16079c09983c102aa33e401f80eb06da1bbc2a080af1b1e06b414e86971aad33c61e3853f06da00fc761443580ca25a436b8e3f0f9a1e0c39a877d0cc63ba47608cf10ee6356421a83531c7235940f38253049618440fa85891ace142c76b4cf180ca25a436b8e3f0f9a03547748c8b9c7232024b4cd3f1a6e1bce2b180b78a763af2059c11300ca3ba436b877b0efa1e0c382870d0f261cd405980b71ac6346c2df8c890de61f7605e811703591bce0fa82031b1a39846c583c7080516fe045803b0792027205bc11301661b5c71f87cd0f061cd43be870d0ef6377477480651d82356421a8353016e16fc05e81f5040638e475845bf92d2344c6788155007e337a05bceb512d202dc05e808b03ea080c64582510c22323221ace391a9d02ce36b8e3f0f9a1e0c39a877d0e1a1dec774818100ca0d6403787730de602cc76080b7017a022c0fa82031902322c6468cfb0c223c9476441139ade34e46ae856500c633ec29d8d5106a6044c06a8c830ee611c42c68d150f9e1f346a087d71bba1db40d681f50496073c0f38434822734e46b785651aba33ec6a883530fba34544b48112886b35c41e385bf1c7a1adc01f8d73086a33ca6a0c2a30d2235d2089c53b00c615940898c830b1a1f3c3e68ddd0dbe02f405b81f50006092c71e81e7078e35c24b4c15f02fa13f408c89688227018c6a081131aa91f766ae8d3900c606046b7806f0ee61f746414cc58746) (ReplayFast.packedGroup 6 0xe7c0dd8db4817701146a38d9301d23374030811108ea0dec224856f08de10141a980bb0f061cd43bb8299086a0b640be8281050610040aa82f1068207cc1254435822e05540bc8c9b122a03546d844058282368a1bec7471d8903a6074837d07d70e8c6d5437d81d21ee41ce83a71b5e36d46d8856306f903a66d984051a1603a46da81ab1b260e946d5803f08421ee40238d910a8a0e7c76287471b5d03a61f58db3080a342c2c58dab00da03a2202c06d1dcd0fae2ae85651c1a364a1f3c0430f710df602187ff1935088e1e48926837736c46d5853b0aca163c3e78ddd1aee06b62388c9a808301047628193083631420b6c5651c9505661f384a707d504562b7806b03f61fc2057c5d70c35003e29d8eeb1aed002e11187e88013003c004800b197a01c40578ca9073a330404380450276327a057c39d1e4e32e403881591981002e0578009001e01c40058087005a01240218045197631a464f83c901c232dc3f58cc70ace045466183a7198210841b587711c7e0df405d8447173a32a208ac5670ffd02ee034816c816b190429940af8012003c05d80b5195202bc66081ad07ee2d940dd813b022906b600480b5195202bc6608141197102be00483a319760e9c661800b015e003a0accee71e7102d6004800f0176002c05a807107ee33045b2857d03723bbc110821d056e0ac417d8cb9028e04560ab8c9e816b0e9c1d180b481770024007800b073e0e6405accc3197602be0388471016a31a2004c00f00e2002c05783a7073e15dc1d281b903ea11c400480d51cde3b9c0438c831902321c28c8c73005a159c28884210ef61df46ee866302b23b12004c00f015e01c42388577037207d41d2839f074e002c2028065001202ec08a8c8701160f2401d8e86822b01c42bb81b903ea11c405d8065022a3a9c63a837f0ef61df46ee870d0172000c75b8c8f02821a5463f411580ca022c01d80b91e1e1c34224877d06fd02ee032811508fe39941bf4009880a0194005800f015e01c42388577037207d41d283a7055611840d68ed10012321c6c4808b0ad63b6a004c065086a02ec73f815f00123a7c386803b0efa3b4c64840bb817631fc0a38c7281770194045803b017202ec38684210efa3b4c67f443580ca32047418d68880b003c05783a5073e357403884711906002c1e4808b0aee06e40fa84051a2a018405c86df0f1e100a202c071073e0e9c1558d511dce33d20efc06506fe20643be8cbf0e1a15b476541ad815e0e7c1fb41159ac2112468940e98092021a047c1df0b52023a05dc08b07921bb2057c00b0176003c03880af01d20e8c08a8d4b01b6358c03281ad08e232221c0c33306a906b601d83c908061e443c78ddd1c7e1f8a08ac0650f4d044e28586ee81d302bc1bd83a9001e01246a340bb815e0dec00780710fd60fda057c00f00e2002c05d8475073a02bc08a84711906035405a40bb801603a400781ad00e211c47378ee7010e00b402483a90b063c9c0dc811303ea02ec0578115190e34640458d7700c21d6c3b840bb83ea39bc70f84350bfa25ac05d8919023210147578380886b10d464483c90a0510d605e8f3a835b03a400581ad1ade35b47368d44835b003c038800b035a02bc08a85930f9e37746bb84348a07363420187910f1e37743ed836d0a1614242f4447f9a2632040308e44835b003c0388583073203a477381ad0efd110e0e58532835b003c03881b9001e01c477381f5001611c473781ad0bfa24b20d6c071010e0054221800902be04b423f8d5b1c4206b4201447f8282051c66f44438dbe3aa20dec3471c11044e0de8400817b37542c940bb88f625aa004c0bd001202ea074c00f00e203a41a9808700920ea479387ab055a100477840e9801e01c400580e901aa044c21ac471190d044e00580e901aa044c007800b01aa01c42388c75028231fa089c00f00e23b9c11987730a32320c6448c730abe162c28140e9801e11fc0898061086a03a46b6443582260184004847f001e01c43f5800b0bd6348468d8d1f0b02110c0dc4113801e002c21a80af022a044c6b644358f621f8400780710fd60fdc00780710fd608cc00585830a0606e42388d47008a3cec3ba8707086a110c646447f801e01c43f58233001616fc23f800900c217ac1fb8d1b1a3e160c28181b903ea06b420183c908e231d22f5c00f00e2002c3b98dc9002a0124022812d0752057c2c181b903ea02ec3858ddd0f5916fe1198071015e04546b685bf0a7615842c181b90b1207d43e687db0bd511fe3d8800f00e21fac1fb847f0fc33cf46ab447f801e351c022807108e2160c0dc83990466002c2b0850308fe14ec6eb47b1801e01c40058dc900920ea42c181b90f6202bc08981148f6301c46e48015025a057c0fa80bd0e16377402280490ee61eb623f877f9a76355a23fcf3b08fd1bbe0fe85e88b7f35243f58d868b2310dc1bc451980e21fac2388c8c8a07003c03885830732002c6a181b908fe03542388c8088ff01c43f58d67088707d40d68f44880313e40ba41ad8abe1e3c3c987db0fa206b2047c08f039906b62f4850b0b11045608a8d6f074e35b208ac39d073e360a089c071073a11c405a8c8681d336247968d18816b35dc1e4820e801f002c0748cb5022632f42b7800f19820e9c1d18cc319763cc471c400f81d2003c65b800b022a)))) (q (q (ReplayFast.packedGroup 6 0x16c6998083193636dc0018db50abe00dc63385eb00ae017402c805f1b2633746d78db10ffe36ac1ca8db302d200dc63381450292342c6d182b11be117ae01b8c670106326c01785ea80b700dc6338083193600bc02d85690bd7021406f8db08ad336dc0018db50abe3c5a089c285034102de75680848107000c6da81131b2214f46db855f01063ab405b4083806e319c02b805b00ba01640418d331b26337400181691ce6084c37640b78ad200dc6338085000636d40898d910a7a02dc6d78db70abe00dc6338db101b2163466e87cd00f21db40aa8d0b026e050c39a8d331b4639cc79385ea822715a401b8c670e16337402c81130ef702142f4c0d91b61044e3858cdd1b6e000c6da855f0df60b142f487db0fa6367c089858c8e6b00dc63381370e691c2e02680b71b5e0d840c38079011a00ac0aa8d0b006e319c613870b1b3e078473884d707de03d42df470b800636c401b8c6704661bfe07186ec8bd3013416287d30bd1080e1018de08ad300dc2b48c668ddb186c496417f8292368a05bc03718ce017c6db80031b6a157c0bf804f016e36aa2f5c1f51bc2364a2f4cdb7000636d42af81e1033e14d42c7417f806e319c0bf856980621c2a0bfcdb1006e319c02f8db7000636d42af80b91cce14d429e80e31b2200f46cf40b98abe3af2001c03718ce000c6cf80b901c636c205ccdb70ad236bc0018d9f017204546c940b98bd236ac6db85691b5e159c01b8c670172309c03b817f1b2200cc733417f80aa05fa2f4cdb70ad236bc2b3803718ce00d47334569806e319c2b4805b00ba34cc2f58d928ad31bb401b8c670bd200d42b445e99b6200dc63380850dfe1e4c2f486df82aa326a2f4c403079215a61cb8daa87df0fb41f7426f8ad23ae205cc0031b3e36dc01b8c6719ba01640fe80d70ef61b7c05c808b1936055466e85e91b4600dc6338db70006367c3bd876d04de364c15586ee8ef717a46d18773006e319c0018d9f01ae016437d80848ee700dc633802d006600c46c88d0b0eb71534398c283034117a601b8c670e6200d46d583a10bd109be2b487b6844709bc11147318006367c6db81fd006e319c06b80590e5e1bfc11fc749047d1cbe01b808518cd198e0a18da28447150c0c940039b62198c6d5803718ce000c64d80df0445198e0018c9b1b6e00dc6338db1072e36bc288c567005e037c733437d877216ba108c259058106ae2a0842506f9000e6d8803718ce08446d180031b2606ac66e80d90bd200dc63381ab19ba01646db83a11b5600d404286fb1c7e1444331470d8286342a001cdb7006e319c02e85690e5e337406c820303521cc438680b900061c22397c03718ce368c046872f1b5e0e6c2f4473582d234ca397cdb70ad200dc633805d1cbe3b743c18d330e6a05a403a81a903ea033a108c211006e319c0a2870b82aa342a376c6ed1a151c262b4805d01b2080c383c0851cb206a2377c1d31a650fae01b83eb18cd1bb601b8c67028a0e6c6d946639b5e00dc63385eb1a6604f409f82111b4517ae01b8c6705560e6c6d185e9829236ca2dfc1371a6515b676c8db88a4b01ec0bf43eb828a084215ac03718ce04f409b8da30506342a156c5830371084634c8db2835b06b40f0819f1d1e148c2928277056a084400d81b7039a0ab417d41d3826e342a0d6c27f035900de01b81d3073a36ba0e9c03703a6158c1f541d3806e074c1f5c3a71b69074e1f58037074636c46d5858d03a61f3428ccf2b1b25074e3ff8c9b0086351a01cc03903a606421f5c0370a760faa285c7990f5d14262ab81a08a0708f423fce510b2510d6251846c86d70c446e742818a9a067a136c7d30b2507a62068f1a83bf09b46d140719e62163201bcdb3006e367c038802d0092011c02280431b5636446858c9b084206ee0e9828080e3372403841ad83d2066a038c0711b5e01cc0dd81ac80e30dac0dd8c9b008636cc1bd846f1a66112466e8061006e367c0388db50ac60e143c1873503be3b946c941df9b6201c4699844919ba00dc6cf80db12d6186c2fe870880e334cc224837b19ba018401b8d9f1b62036c1bf877d0f060fdc38687350ae210d46c9807106f60fdc0dc8ee703ea077a21ac061006e367c0fc856f0fb90dae0dd83e719350a062a281911bb63b120ddc09703760a046d783991b5636c4111c15904450a066d98d3303760dec224846f125106ee01b8d9f01c236c20bfc5770a9a3bbc0dc81a11afa067a074c559034102ee17881f0806f00dc6c980e91d7602ec1fb40eb8ab2067a05dc0371b263aec6db80bb1a160e641ce839f1b5636cc6da855f0b1500de0dd8db30176342c01b8db5074a36ac01f8421073e36c46d786d70ef63774762836b0a6a15141e48d911936011c01ec1e1033d00de2b281bb1b6603a466e80630176342c01e8d91008e05fc6d1858b1b5615640cf81e11936022c01b8dc91a6603ac397417f81d2337405d8d0b037600f46c885871c4e1a6a01ec56500c600f429e82811c7605fc6d181cf0b1e1f343b681a903ea10161a9824a850315943f241bb8176342c1d1839d074e36ac6d78db11b6a00fc36b877b1bba37fc71e8d770782326c09981cf03c205fc6c840bb837636bc05d839d1b6506ee05d8db3074636ac1d38db501d2337403286f28177011405d8dc91a6502ee0228d471b2602ec6d780730732) (q (ReplayFast.packedGroup 6 0x137c57045438b2e0e341d4453d814a0572292c0ad07f90f6627883d907f91466269864b092d127626186390d7a3904202449786361b0a202c40b08f210aa110c4d904410efe17f8235077d08be33a84f30d8908ae11782f104550fae33a86da878719d41a843bf838207621c1c5fb068637e20dbc581036d0ad61878dde855f01dc0da42a18f560fda14ec3bf01290a262a9819e805318b401442878c9a0a3a13fc6770d8909de391874484e7095c16582750e961d4410b878d093a10aa112c5b7098a1af2110c31b1bbd086639c874d0431074617181d104e508660ec82e304e9077e32686c283a7125c21541bb835e3a020d5c5d10b8a14ca0cec3c3084d064e3ab82a883231d5438f417f8afa06da0b9c40d08d505c62ea8dde826b0bc40f7404180a2066a01bc54d033900ce04c80b1046e059c71a87110e4100b620587b4805303bc1324003805a000c1f8803718ce00a46c88033000600b46d78135008205c439381910326073c6d880df01c6326c6cf81550432342c20281de82e305c46d74041808236ba09ac003005a00dc63380291b22151429e8dab1b6a0e846d88db30082038c6cf82190c2605fc128404180523644001802d0016364c2b7803718ce00cc02e8e468053000c016802907e236ba014c1bb000600b40058d93006e319c61380411b6a15341108d0b00620a1c01481d31a66089413b828504fe36e40d5819f026a088c6d5835f038a0bec0b982af025504d601b8c670ade017401687710eda38fc39683850532111439a8134835700dc633803100aa06ac6d54225850e00dc63382211a1600c40208db50a9a000c016800b1b26068402a8dab0d2a06ac6dc41d3806e319c11081d280530a1c01b8c670442342c0208db50a9a000c2b8802d0376061c6138015034209dc142827f0b7e00a401180f50c6214cc2d682fb044a05cc0674287806e319c11086631a15088e2128f00844301046da8003037600b40058d9300a21d6c11080ed0ade00dc633805d005a05a413c8df1088a0a647634171800600b400585188083000c016800b1b2615bc01b8c6700ba010415a8d3302e21cb40d4829903ea1f1a0b8c003005a002c0b88d92808300b41118d33050e342c39a8d33000600b40058d930ade00dc633805d008206841508e9c808300dc63380310e8e0102143c1bb006e319c001802d0016364c02e805101da068429a8382844700dc6338003005a002c6c9805d026e342c0288222837700dc6338003005a002c6c9805d002201e403a8daf1a6606ec6da82b50447068429a87788443000c016800b1b2634cc76e8da2837700b403a8d330022153415a81a0801701dc005408b8aca38e2016c03718ce337402c802d1b5600d411080850dfa1c140dd81551936022c04e83c91b6105fe1a9817e8443337401b85e918cd016e10b873703b100b60168c9b02aa06ea01cc5650b1d00b60168d93006e319c1108db50aca337402d86fb0eda01643bb82c50fa6088c01c8da2844700b46c985650376014c14e8d330b1e03b429e85391b2236e41458e10807300b46c9803718ce33741108db50aca016c16287d30071088666e803718ce0344017802d1b260e5c7848dae837700dc6338d0b0376198a10ec04d033d06ee685803718ce33742f483eb1b6a00b46c98565006e319c0188cdd00b2021416287d31c7236ac01cc58d0a6a14f429c8d911b720154089402d806e319c0168db50376368c1558d3303a600b46da81bb1b4606b401c8d90835b01443ad4039805a36d40dd8da30ee600dc6338cdd035a367c06b80590e5200b46da81bb1b461a546dc8543035a367c01c86de837700dc63381ad1b3e06ec6c88033005a36d466e805901ae1cbc37e8dff0292050c6d98d0b074236ac0aa85450072326a0ddc03718ce00b46da8c2703761494028870c837700dc2b48c6682af18a4132404b89ee1b12020c5350ab2155c2b68daa805b00dc63380030afa00b468580410d96198a020c03718ce1bbc016c03718ce06b46cf8cdd01ae000c2be8059184e00b403d80ed03723bbc110821d05620adc17d8da302ae3644019853d0096021437e8ddd1bfe010411181931b5636e41338e1282af01441448317033500b601b8c6719ba06b46cf80d700b234cc0ab81bb050e00b401980351b2203a46d54287806e319c66e8059035a367c06b80850dfa37fc1438d910e161b7a143c03718ce337402c81ad1b3e035c04286fd1bba34cc0ab81bb1b7214e4001857d00a2066c0d085591b563b1420d810f062e00740dc81551b9d06ee6dc853904ce17ac37e8dff050e064c0dd4287806e0a1c63345eb806e319c0428287806606ee15a8d9082af34cc01b8c6702ae0a1c2f5415799ba06b46cf877b1b22012c0ab81ba809700dc633804b19361c2c39582c500b506ee01b8c670066043c20d843702aa36ac0dd8c9a8ef701442ab828b0341055e001857d184e007407781b9044208740ab82fa8e1714f401c46ed8ab201541bc437f839a0bea10ac5ad039906b60018cdd042a36d4768807f00f634cc0d686fb1c7e36bc01b8c6719ba01641bf84491b661a642f5c13d1b45085666e8083035b00dc633805900b6326c0d68d9100661dea0d6c003042a15f401b8c67184e01340dc81ad00f6368c2b4c13d1a6509b619f86c481070b14136405b805e016479940038ad2) (ReplayFast.packedGroup 6 0xe241fb406f9aae27ac669834d19a60ccc037817f036e0abc0da807b06660cdc4ef8d3f12ee285408b8cb30d9e32c2037ccd3066601bc4ef428b882619bc3228cfa840306ac0caccf50a6501be66983371b220ccc18e82f105de284c4e58d3f12ee285466284e70e3a1c8c4008117032a08046668cab025e01bc61d8149090e333a100c20103f61b5414f8caf00de30fc0718cd884033344656829f025e01bc66b8c3d08ba052466a419592ee045c273815313961f1c0ca82011a4631240718d24840308046938c4d01c634ba100c6a906220a6c14f86d503f6080462586e902861ae46708d2d051636226c8c34f19a5363e2058b1c9b1b01ec0ba419580da06526c5c2590579334e6ab89eb05ae334a6c4c15503d9334e6ab8cd313d5355667e840099a73554188835498d730f463580df19a5361e25184a707f930c661e8c3101aa31526c2c3871b0713c41f9419586223b9c2388087032a0a3417a81ec9a9313c46a4409585f612d404a4d818b0201dc0dc4d7d80da021c00980ce9aeb0d9425b427b84f60bea6aacd7504922842037c31100de021c0ca8d549af30c440ca8109051935d66ab89ea9ae7179c6fc4d7180ea38da6b7c1b1045135b664b8c5701a233526abc3471aad1c4e3a987128c030d0c3004d6b8cee24d26abcd57142135a674e8dc89acf09140e18d4e990b17446424d6582fa353e1a08d4e9aaf355c50942a788f2372a103c7410ea6081c36782a69ac7045c1544cb589a632d26abc6e31aad35862738e3087b301ec1ec4d5d8152135c3814d5b89ea167c243838707620ea4024808700de03246acccbf08d5355e0be891514293556022828c9aa70b344ef4d518e7a1c826a7c5fd1bd935362ea8926831f063c0eb4cf38b3e0ec2300c6070c0233ca6a5c64d092d2bf604b809902ba135c57e4d4999da11aa39acc730e6a0efa6a2c5d50441350e1c383aa86c70d8c7144d418ba61b2269fc9cb016225da69ec38707ed34ee27c85fd019a37ba69cc24503860d0c2fd87e519d616046e94d378d66071c17d4d358622065c328828e998b139c6624d338cee012a340c0a90d0134860cb86510525347e27b8df88def1bdc3904cfd819233f2687cd0f0695347619681669a37032c7974d1984b6371a060c0c7018114f6084853c831f063c1464c9f81620cb464f4d158bae185a689c3110ba2065c0f94d1189ee17e46fc4d0f9b860582685c3131ce933fe2128e0e99fb030c0154c83890e320a55fc2f505d6110a060c0c10055262e55f8119131533ee12e86308de31bc41114cf9851e0a44028819e99ef09743228e2483d70c4408684d302ba07ac14946278cea189a67ac3bd0b5d33ce1888dc71ba20974299468189ae057233fc6810cfd33c611d89ba99df32a45084ced89620fca675c229199608b21dcc3b907760732221cdd108860bea66fc1c9015533760268280999701dc7774cc98b3e187a663c25d05f5331605881669987370c1a54cc1809e0de265ec023026132ee11c89ca997302440e64c8f899e323a65ac10d02b919fe33f8532995324540be4c898b6e322264fc4e502cd326e18b80a903e11fd605887f4807b013401e4c91823a13940b24c8f86220434054815c887f122c0868371087d32362998c8b03620afa31ac6350d81322e338867b0a65322604c81d88bdf17bc2fa8532990f13c41fc4c85862209140cb81c303dd320e1c3846e8be317c42fb853280670cb4019496b866a25aa640c0db1b0131fe2b28ec083a30c0c0e84c67876e319a4b4c4dd12d131f62af8ec098f714e4642472784721c9a24ec3050939195e272865684f301d413c420380ba080a493c315124d206627b8818844700fc1114225860e08920bac4f902e91ede13e87b68b2315542c840eb80aa03aa24bc4d9092d068e02a81a28217042c0ae4c758ce219ec2f5426d89da09b2639c2ff04760d2a0bac341019a05d2634cd9b027e34a2633cea507c9314608b8dbc984f17ec0794b5996b212da5cec1271ded2c7658e816496cb139408c816485b70b6c1a5496b848e37341aa496988ee372a49ac4fb068a1b12493c64d0d0524562fc80f29033181433986c68feb045c0b047f38cea1b1a3f8c4850a0d01e603c83f88bbf177c36447e989fa05f203cce7300f20fca3f2c3430bf61b623f1c6731e0d1f861a28ea08fbb0c7c11a81c106960b943edc29b04091ede07781568f6b01746f0459180a616423d8c4cf076e07a23d6c06f1c1502e603580b883533b340d447a78a761c023c8c06d07e91e3e0108e628f1b035c042478380ba1c0205bc539016d1cce2b2805d0e651dfe04180848ef301343bc477d80aa1d6a378c6f11af11de62a981eb033d1dce30a85470bc51d6e0f182888eaf0174042411382260684141843c8ea3139c0b3474b9d2627aa156c07f05591d1e24685068e6b1cf43b443df85ae0d52137c1fb07be09ba24ec10109391cbe32086308e57190436147299272255c393c2351269159e2b38e668e1b017c1c2470b810e0eb237dc64b0d851bbe33580848dbf1d241a4824083fb07f4069823c8cc7396404246578232058a314c4d1062a195a2f5c5c30b9e14ca2f4c5510a9e10e22e2c31b09b2125c6ef86410ad116fe1c380cd1dd916b63aa87668b571acc2d584b68b1f062c0c482268adb072411645698b9a1704299454589ba))) (q (ReplayFast.packedGroup 6 0x15fc3154d2582021012685c71f0eaa342a561c32906622b0a68dc1c106061ba264dc5d71935342e12b82cb1ac533e633e84830d3d095638e87210dd21d0c12a8d9104091cae18c872a99870b2466145ad859216b2677c5530bc10b8e012801f019d0af61718255057a081266cc2c906950aa616582a88c5f18bc20a826499a3105c31846d589c61b52667c3870761177e18c85de998f18dc3604cab85aa0d5237dc4d10df53266291860c9357174c4d54c938ba61062648c31f064a2b0a62cc7e3189313542ec8c318c92106205ac4d50d921b0c2e385d9016915d62ba853295ff192c20c48fd867e34ca10fc62d11f9024610f809095fb07b4560c55315812bbe15b822695cb190c36e420b8416019a560c0470341293e08484b11c6516b62d6876e935717f430e49a58aee332a2d6c5ad0695241e32786a481ef03dc1324901865232420c8c34115dd03a602a80e8823b047427282a90322059247ec01504c923461238c48919b193c299450983e207bc02685088ea319e41c8858481a3326462c80d119b11d2e6498cab19a101be6a5806e87fb169c1fe421d82aa087230cc01b002202aa2c7c4e7066205922b6c0ad0535149e19887508557165c1c483ac8543354c4f541598bfa37ba04ac31f069501be0ac82a102fa01bc04a8253184e1d2a150c159012a091c50841c9870e063e2788d58812b05646f18095031e05f4037815915c634ec6a780cd02ea17f40e5822b05561b2c30c85230bc906fe08d8117134906ee150822a831f0b5c04a410986e2379204ac15900de0c4c4d5818f04b20cec57f810911fa24040be8c31012904264d5818f02b201bc0df817d012a378c2c740958ada09640dd833b06260a44084810302aa02542938cf8812b00ac06081c90129163e2b6890704b20c4c19d8aff186115b619d81890b1e05a46c541bf935627aa0ddc1250375063e0c789ab19de2b8a0c7c18f05ea26ac6b28158831f331c4d5831302b201bc2b688fd1202293c5608ae5063e0bfc11d817d059a2ecc63982fb0eca06fc39c818f19262bf408481030182334406a8d948adb15b46f181588adb331c4d5815902fa23342fe88d106260a3c0c38291020604240ac80c10ada08ac6c6802a919b26ac0ac86510c8a333c46688d10be1233646686e31205333e4d581590626331c57f8ccf11a32344483c6e3120d333e64a86450ca214cc2ca861e998f26ac3cb8158992b062c0c482289343346c4d04c8d877a07a2635c28d0e82067a36ac65f0da930c612c86510c8a323257fc6b31ca5182630186090a65047e092811f00552bbe0668175108201ec11349ab82b226a61848c48934308ac2b681af005526663588cc6908308b4113857d1ddd085618a81de8123024410a43639ba20d8a3fecc3118d6034406c8c9486c7136411083630b4a03ca0accd4b02b114f626b83130a7905660ac817719de05640bb874a8ff73b9c238815c82b3056416b817c8feb105425b42bd834a0af23c7c71f0e2e05323b0c6531a15127e32984d3093d08763a0821d051905660ac8a1084ff0cfc13f4741851a155c148415982b232a46a58a150e821b8c509474182b227aa098c07d0261063e189809702aa063a39fc2e5198905666a581588caf370432b473d89ca11e46c7449f821a35ca0acca111a460562172c72305c905660ac849e844b179c30f4159862605dc112874102b2054c03785c304aa09644e581c113561cfc509871d0d520c1c37445c3851e154c67c415982b2127e0bb897682b3272c0bb89ab0e8208940378ccf093e1c7439c81c102a60c4c0378a130d520c1c64486e913ee0954147829101d605540ac449f998a28520a5c71f0e2e052a112cd23093e16c44e58633062605dc3a082370382170c4d4883d10820c1c112899909ae1d843fd87fd0f321cf40ec8097076e32d40ae89a101f6130c20289a51aae36123b0c6330d7a130c32989a08b870c4c0bb86331396127c2d887410ec2025c65a80990162070411b89ab0a9e1fd412c833306aa184469287210e3e1d0c37a8205034a0afc6c5865b0c4a044433e867b15de135c2e1815d0f1e39fa577caff15de2bdc27382a69a4b02c46628c9f02c22bfc5898111076e349464347f593561cfc509871d060e1fdc35e84c314011d8605881c1046e26ac509830703b21cdc39e8dc10ffa059c24786bc87730ee417d473f998a1fd4561449f9c5e08cc4e581771a4601bc4d589bb03821cfc41e8841093d1cfe058873f0e421d0c69f473f998a240c483849f9aae34ba02dc1d900b61cfc24f876107a936460d282be9b1301d40954d7389063712267c4cf07c5355e32886450bdd089618382251d16322269fc2090bce34be2cf86169a5b13e46f7474180de26ea26dc32d1b821d040b3820909b635ca3edc71d0e421ba43a187da9a4b09646c58d81058126ae196832f1355348e19c8d1099f717cc36c4cf5896612a421d4cd781be30fa667c9cb046e26ea037c06f199e125a669c1110299333e326806e999b16c411045258f0e1c441ea80e5076a149265dc3d51967126c2154cb188162c762728b1c86c71ab449a80f309f615e41b14cab81a2314a626ccbb13d5312619a8354826b175409a8354987b0cd41218354987713dc6fc86c50bfe19fa037ccd300de0cd43cb406f99a601bc19c834502f91ae62cf86a48537) (q (ReplayFast.packedGroup 6 0xf8c35789fd0d5a27ec24686e113ed1d06205850b080915be1bd8dc283430f8c42d837b0d661ac40c383a90a9a0f92045c3e306f62e0c2b781a1011627cc3a08b850756107c7138b8c8e831ab44fd86af0d2e2e3431c89d3091a0b5c4f841a1970612a4259841b088233d434981a1170d15be1e383c906932e243bc8b448343158c0d087ff1689068629d877917120f1c77d8ec081170f8c5c1856f01162e145bd82ed05e606843498b87001e2d143bc803d16f20d54310834913d906865c1837b0d661ac417682f7030e0a440d08019008e01342998b27075a2d142888571171515be17684a90d5a0bdc25985530aae1d045c48b8d08820f1c4f989fb0c72274a045c37b030e11d4045854d0751022e23a837b0d661ac425784b3011611a45c7844710be112664085328117022c2248b9316ea15bc2308b76811711d467a837b0d661ac425784b3173611ac2308b77177637945c387810fa6022a5ddc6b30d6215cc299885d0d12107c5c64b9b90be14cc2b983a897271ac4357844508922dd42308b7700d6397c6bf878105321f4c343808b0ae62e1a5c8c28519ea19624f8ce9313e227ac37089ee96cf2eac32d82f305ee2f4415f829f13c11cc602887309387389c35143e58b3214ca1f1c4b509520f943bc83e283370be4176819b0342154c0f847ef83f627323dac575030e156421b8bab1c4a03aa3cec4b509521df46f683e88e1b2cfc59482f905e608a43868b2a8aeb061c2a685748e1b07ec4e144598d621abc2bf84588c6b375411144678b1a1f3c6ee845d16fe04dc5ca445b97a22f245eb8cff16f503b61b084a9096603b4015879d05f212d422d8e7f01863cd222ec035099110de35986b106c2310a15dcbd3000630942c987cf1bba3bf409e8c1701362e6a044cbc917ca2f6c2b08bef027a2e54233808883471f5c31a85b881371174044c6b10d5e160415d868680fb01f41ca8ba880fb038c5d8857b175e388c3e78705027e05145c88b7701da01f41418e070346055404481cf168e00bc04d42979baa00e2101c203176e3c4c5e185590d621ab41428659086e10cc5bc81451775080e5d8805d0f9a38fc1018bc10af61fbc5db420384062d9c3e68e3f0ab20d7c2b2805d0eee0a643da81f50d6612d425784a9030e1f1c5c9829702362f14386862b176d38ae2c68e7b0ead38960e78bb100ba2ef42bd8c1d180e038c13745758d661ac41b085749c4301340f08e709c3f00bc0188b449c272eb46e580029c233b3478a4e0d879e0db2705c13d1735116622c86869abf2e9c0358bf097631acc358818706be156429941f986c21acc358818703f214cc2ae857b1c72388c5f441f98aa6155c0d485651abe2ec20d4cec11e163092031c06303f206a2226c2d711a10e1629d8e8880d301a42268384835315940d4416186460bf412b834b02c21d8a577c2f515dd1806357860083bf0c5426581de9c0b0ce43624e01822e38c4165878e9bff0edc7024ded83c203aa6f2c56f1cb936463708b0e9b0312ec26e8ef3080917a62f485e10d663c12668c30f1a811b661a186d8990316641d446558b8e0df22ecc5d90caa118a0dccd81037110fe329843e80cb019464047dd86323642131c26319a11d163a287dc84330c0c10c4a638656298a533c32506420c7c5334de189be138426e89a69bb715541bc4d9b89be138448e4d6d86462d9268ec07b1cfd30d60588d1c81a71ff406b80d301b630d2660c4af096a0fe2638c4f108d530b607180e11859310e2c18532832b06340ca4c37986e366a200cd6d0802310c06e8c7087c30f84660419585ea09740ca4dd788c211a26e6c4bd097627ca4d9c9b3186e038c6214cdb8ca2065c2ad42018a66071c1004c379366336a200c0d301ae30da0dcc4611dee06da092c17f03720cf409284009b9701743ea4dc7804600540554dc589160ec26e1c4af096a0fca6dec4bf097a27ea65ac3131969041e20881069b730e242c24db7897a12ec5654db58aa617926d9c47d12a933b667684729b6312fc25d8ad89b5f11f423d8ad49b5724dc49d823512b5368e1968a669aeb11f4503425b84b60bdc12e8d748caf195c3dd410784b6041a6cbc0130022033a660c5511981362e0228294936b1c6c0b2492580ea01dc6c5491f923e24924d9c0d701b6318a492c9c5124a26d248fc9b3123d34ae2eb8d5c924b08dc492452f8a5e0732491c2cd1245340e6298c570286341a490cd2b18ae04dc683491f923e24824d9c23b047226ca65ecc6918a9314e6cb8c53028a340a227c4dd089d006e00d8cbc923f08d448f48cd894a18c20b0c32d02a60582321c64311992bfe2688afe98b3206427b8c590b8e38aa62cc0b518b20b9c3624217865a2d920ffc54f0bc505866e08753042e05840ff82a49317095c68d41bf837e262a685c3291a15012e19c804a9b3f36546c44363868a1abc18d83628b5b0c7c2d6421f9a6e087c0d04d95804600740674d9387e20ea26c8c5db1b1f19243414d8d953611e454f462d8c5a09926b2c257023b0ca408e4681862e1a02085c4d3062e028c08546d586561b52662c32f1989358e7738045003a043a0a5c14b02c935661878cab866632aa6abc30f0df5354e17e82749a9f02b46434a2785fa0bfc5134d3f824e05d2697c2fd04ae0d2c69787649a6719bc20984689a5f1d3408082748c57) (ReplayFast.packedGroup 6 0x10e475b841f000a0da450289d50b66331a030cbcd180e30345ef853b06ae1ab4607862300c21eac5d3818108ca0a7c3758dd90b66278a030c2f305ee0afc160807f01d900b60078bf10aea301c0d48c0d033e073c5ef853b16421a9c1448ba70f5601fc793829905662e6460786230ac200b460587eb00162ee45b680610b121f343e987e7058a19a42258c05073a2cdc01a878c805b1584311853b06ae168c63e86650f9e1f3436986d10fae377436087e71e5216ec0c18005030a19a41e283cd0d7600b47624289801e2fc40d48c0d17be0a242ba8c070a762d1401c42898aea301c29d8b83052e088a0d4c00f17e215d4603836117be1acc25a86b1095e12a435681870aae1dec21b862b0a662e0c2ae81a90d2e2e420d4cc0f174e14ec5e68e110b162cdc1ce8c04833f2f7c0078bf10aea301c29d83e3030e067c5aa81a1181200ec6ee87cf035230342ab843718fe2e9a0d4c1a917bd068635986ad1b69067e0078bf10aea301c5ef804d1d1e067c1338557181a0a2414181a117050a260078bf1009a067c2ab8c0d0ef230245ef8b2107c61a9c35686af179a0a2423a86b7143627ec1ce848d09160f141e68487166e284c5028a0d09be04f420e87a508a10e161c289b7109e16cc37543858b6a16dc42c86ea851330345ef84a90d5a12cc6028439083e27cc4dc85b71409078e17686ad0d5e11646558566834314ec11186f11bba1454346419b8d661ab467740b98d661ab42a981e30bc9003e00780b916fe066c0aa8b4e8337003c05c8b7f0ef62fb40288bdf07c61ab40cd8bb50eb62f9c1e581a08337025c02b800f01722dfc3bd805117be08cc070819b05060e140e781d505122f9a1c2cbc917da2f942b18f0b041b1b7c3e840b9801e2f7c1f186b30d5a02e45f387790aa617942f08b4f039e078c5da859f17ca03843568385041a24ba1c2c0e10d5e24c2106c6e308fe090205cc00f00ae2f9429b85630b1a1f343b6837b0d621abc1d483ad0172148c2ab838517de08345d1872d090e1fe2106c0fb041a026c22d813917290e16007805717ca14dc2b1858d0f9a0f8c1bd84b5095e1ab435783850ade2e8c00583f48173015c1bd83ad001e2f9429b85630b1a1f342d883e30d661ac435686af01722fbc2b7838517463aec72d862110d10e1671f876d06b206043968de50cba197c3758a1b0b6627f205cc00f00ae2f9429b86b30d62061c1c285330b0215e45d180b917d10e1602b800f17be16c41f1885b10d20f2c2248b4e835b15c46e140578a9a1acc3588187007f167c43483e4801f0f8c35986b1030e003c01f854d00ae0f1c4374057807e153402b8187035a1a4c34a8c05028e2f320d6c0fb0d661ac425484b308823034212885d0a66165c501403f801e015c01f80fb07c612a425981ad0aae11041e78563070a33fc6064385870a13221e7cc07183e0f1c21289f2835b003c1f183cf035a183c60341ad879e003c1f181ad0c1f0f1c4fc41ad801e14fc0d6803d16aa00ec1c2cddd0f9e0e120d6c56300ae0dec17682f30d5a1abc70783a9084a06b2210c35513e10f3e00785b100ae00fc21083cf089300f43104421801e14fc02b803f07c60dec3588187180e0f1c42d836d075a1dd402387d9033e073c79485ef18390f3e29f85630b1a1f3c6ee84c900762d52007c05707c61acc17682f30d5a1abc0078c090aa617942f081e30b3e301c2b18e0f0842109460281ad981a1a5c307400f80ae03ec1f1837b0d661ac40c381ad19ea0f3c2ab800f0c6a108442e84488c6b1acc3568c171826167c2f0400f896a12bc25484b30ac6162c0078541982e1de45ac43cf835a0dec1e7858707510f3e02b80fb035a33d41f1837b0dde0e9c212885d07560ea43798808835b015c1f1848b079e18d437783a70a82109442e86f318362d74404804d03591bce35986b10d5a061c3bc855316b614cc2cb85e08ddf03ec17684a9012e057231ac05707c60f3c00783850c6a0e9a1e7c2ed05e61ab435785570d2e1a4c377800f079e2d7401e860e879f1acc17682f30d5a1abc1e746ef8d660bb417986ad0d5e306c1e7c5e503c6183a045ce5b1b85015e045877b096612a402b848b08710e9e612877916c106b62a686f30ef200f459e8bbf00be00d478880e30ddd06a635683cf03431adc4fd405781160f8c1bd805703520e9c5aa83ad00a21acc35881870a9a06b40d08c09079e21ba0d0c75b034121be42d83e4874f1dec60686b305f21ac417986ad030e1de460483a717722c9c2a686b710de14cc2bb8571174e08a460581fb139d2c9e1bd83ac874f0dec01e854d075906a602b808b0ef630341bd81a9180a107c1d4859f140506a6593877b03520e9c60341a9981230342a0856303522d163e78ddd007605545aa403b80763832593c0510aa61d6c39881a08c1f0d542b3c48d13e1068617684af05e612a435686af06aa1d1c4f8405781161dec1f1837b0d661ab40d083c70792015c2a68567101217843078dc29013153435986b1030e30945ae803d177e202429985770ae22eb44e9c1151845202642e83a7083e305a2b3c0510a9a1acc35881870de61de401e8b3d177e00d40718567184615c440485328de7153435986ad16462d7401a875b0bc22d2430780e30ace2d7a02bc37b075a0f24028808700ae05543798b5a90bf11c45ae41a18342))))) (q (q (q (ReplayFast.packedGroup 6 0x41d08395001e1e746e286ec801f00045d8802d0afa0e542ae800f0a6e16343e68e3f006a038c5db86d7173d00d601a892c801f000401a8bb1005a15e42be83950742003c3578bf91756308450c8a0b0cbe35fa01ac0010b62122c376879d1c5d00b600083951b85003e000800f01d612d425485b101520fa2007c4810dd9000601b8061055a01fc0cc8187006e018421b853500b215d4000802d001e2f945de8035078e0db4071820e801f0164000802d013600b40c3803700c210dc29a82ad03ea15d4000800f176a038c0208bc90112163411f87d0808300b40008bb501c601640c3803700c210dc29a82ad03ea1eac79382b317de15842818467039e0102030c059006e15d4000802d016e018429b80b9176a2e8c031805d16d21c041f88be8817300b402c8001006e15d405b806108ba37743e781f880c32f945de8bab006a14fc1e380e300c20db205bc059006e15d4000802d016e2f9401a853f078e0db43ba8793080600dc2ba8001005a0f8c06c80df16de38845ad40b780b2000401683e30d5a02dc5d1856500ba31fc3e6876d0eee02e41e58b4f007a38842ab8b6917da036435b892e81730a6401b8575000202041f186af13fa0ecc22c8bef0cbe121c4fa40b780020164016809b817a117202cc0370aea0d84000802d07c61acc3588187013602e45f38c1b006a0f2429d8b5d0302308c2bd85330aae309402c8bad0aca01740c18bbf1c422dc406c80b6830715940718e2a80b302e40c386b10d6600dc1b08181184615ec2998557184a00045f380350aea306c016807f0fd6002c5df8b7101c6016404286fd058a37743e98efd18f6305c00186910575060605c80370aea000401685e703021bfc5df4181817200dc0c08bad055a179c0c14181817200b404d8be707922d7401b8575183614ec000803507c60174384870116e238845df40b9813600dc2ba8361000200b41f186b1030e1de42a980b9033606840d584370af606041e48b5b16be2d245a3853b0f0506060c380370aa610dc1f180b90aea00045f281a9176a1ccc5d1409b806e0f8c17c82f3030e026c5f381a90aa602e42f38437176a08a40cf8ba2813700dc2ba836100020f8c3588187006a026c60d85530172066c0d081ab0de610dc5de855d0af62eac60e816d83f600ea04dc001006a020401b8575076614ec71e8ddd0f9e026c78c81d4813714ec04d80391759026e01b8001030e10dc2ab8c2518f6000c348809b1c162f4a01bc00101020eb4000800f17b600d401683e3030e15340b68bfd0a7e0f1c1b687750fb200dc0e78f2903462ffa01bc00f17b600b40b68bfd078e000401a853f06da1dc43b6854d06ae1acc3588187006e0a0400c85330ae615dc0c08c03174a300478a82851795000601683e3001e061c000854d0aea2f6c0b68bfd078e370c0d1c6b30d6215c4299859f11bd05b61f1859f033500060078001166a00160238087096a12bc3c84001805a00140d18001167a2cc43bc81d51646157c3ff400180e600040d481d510be00040d4839d03aa305c0c386b10d660d84611857b0a66155c612841f034e14ec01683e3079235dc6ee87cf0b1215940b68bac83ab0d8401686b30d62061c3bc85530a6615742bd87ff16bd06a61b086b30d62061c5f38be90aa615ec2994001805a0f8c0c3800117ce1de42a980b903422d3c21b8bb5039e2e8c07081fb0a0500062af802d0a760e742c487cf1bba35dc0d483dd00020e9c3bd8348835312d425784a909661502000c55f005a14ec2c487cf1bba35dc03983e3030e3adc000885f0ef2154c05c843716921e9c5a341a7895212cc67a877b0871068e0028361005a0f8c35982f90d620bcc0c38c1b17ca1de42a980b916b610dc2998bbd07922eac2bd8c1d0452067e0fd89c6800b061400241998fd6060e1098cc082db0ab42fe8af0800b060c2d88361005a0f8c35986b1030e2cec59f8b310a6e15ec1ab83c70a66155c5a081991646067c76087cf0f9a1f446ee8e690f2613241b480050346146c0d38b2902da2cac0f08e8f04ce0e1431e416d82da0fc459241a780fe1fac0058b2b164a036c201419f96761594594807f0fd618844fc4199878e14dc6bb87751bba1f643e785890a2615942de8b2903aa01fc3f58b2a830700b40c28b3b1662157c0cc8b2b033e2c8c0c18d76833f179c1f18e2119810666016818516620f1c2f385b107c608cc30d89f8830b011c6bd41839bba1f3c76041818aba15c42b9857717fe300c5d285a30c460604375413d940a1b84503404185060102076c1f503f60ab459440618cd61d5a01dc0dd00ba1c1a016c00f0d660be425a86b1095e0bcc25486ad0d5e061c1f18bf117be0d842ba8c07033e00b460485530bc202e40d584370c562ee42ae857b174e08a46078c0b03f63c744e887cd071a1db44e4865f034d00b60cf81cf17be003c5f88575180e14ec1ab83610d6612d425784a9030e16c40d48c0d005a302c2d1855f18fa1f3c3e687d71bba16ec01d8b5503c2186c43286eb0c4618dc60789d9032e18aa016c19f030e1ac4359800f17e20d842bd85330332065c2ba8c07005a2f340d48c0d17be14ec2c987cf0f9a377401d822316aa2e0c0f080610aca15845d38c0f00fe11845cc813d1dce2cda030cc0d17be37741118b83180e14ec1ab84a90d5a12cc03081e3180a) (q (ReplayFast.packedGroup 6 0x52459b4037974e2fc46af85a10f96303c2bc8c0a806b000c0178bcd005a30140008bb1095e0bcc17b84b3006a301c2ba85730aee11a415f8141028e2e640a48b830f5a2cda01ac003005e2f340168c05006a1dec0a38b82806b000c0008bb10aba3034785800300022ec40748267005a3014606853905da00bc17b82910b0e2f343e787cd1cd238fc31f8623181e15fc2c08bf1174e357c0a08e4d1bca2e6414c84450f5a0ec2017c02d0006301400080e904ce2ec42ac80eb095212cc1428731181a10f45c186ed08461e7402b8c070a7200bc05786ad0d5e0b5c5878b0d0dc62b5a017c57b0afa15e45f88d5f005e303a018c67908d100b60188003005a301a018c3a1000100b6001802d181a14e4018402d805a000417682f30d5a1abc21986ed091a1e742104031800600045d8855d072a2fc41d18b3700be3af2016c003000203a41428c0d005a2ec40188581181e14e431186b306be1ac42ac8e5b181615dc2ae826701d61abc36785890f9e39a431f841b0dda345450c402d80022ec40188577005900c600180310d32301a018c003000203a41428c0d174e14e401c87cd072a3cac5f8402d8006301a007ca19000b1b8450b40038002000c1d18001176200142bf85791b8500160168005001e161c0008e1901d100b600280030002156425484b31c4e00b2002c003000215641af86b30d620e64045800100060e646e180010dda000c1d18399001e00145d880e901d612bc35784b30af211a40188bf5182e2ea460c85d700d6282c3ea8a190cbe2f3c16989e0806312bc000855900060e641d184b3176215e423486ed001e161c00280eb006e00d4018877b0e621a8201bc0010ab20d7c35881870bde280a01ac4af0002000c1cc83a3096611a4376800f0b0e00140758423138600d2018cb81171200c45c740359802309461580318bae0162017c6231da639ac31f400f800600140008bb10ab203ac1af84af095212cc0c283a50746306c5fc8c130ef21df45ad8bbd01c2003c7138731183e10f45c386ed0846175c01780310af23084234844712bd00c65d58bbd05f20bcc1148c1d03f629ca017c6b30d62022a007c00300020e940028c1b0efa2ef41d18c13030a2fe45d8855906be1acc3588bd1001e022c5d5400f8b42045461085791839000e00280010ab2003c0178731006e000c01885750f6a1df460d403180022ec42ae8bfd17f22e043bc877d0ae215dc0188b53176e2ffc0b68ba4800700dc0008559005e1cc40748285001e00145d8855d01d6073c1af86b30d62000c5fe8c0117021de43be853900622d4c0318bb7030616345d287d11cb61d245ff823d03fa04dc0fa8b6b172e0ac41574003805e0004001879d072a00d43764003830e00042ac8437006e00bc001807d173d000e0008037030e156421b8063095e0d7c25486b3096a18ac002805d00061dfa01bc001001e001407581cf17622cf459a87790efa15d42bd8b2316562cec59f80e101da140a017c00f00022ec42ac835f0d6612d425782f309520bdc0c3803f005e2cd459684370c5615ec59482bf16860a7c386402f807e003c00080eb039e2ec42ac835f0d661ac4031802f0aee160c72d8bf9176e2f2c5ff820d1c4500be01f8063001e000407581cf176200bc3da8bf9176e2e942b8805d04de2ffa017c03f00c6003c0028001176215740208779006e2d4c5db8bcb174a00bc01d805d0faa07ec601857917fd00de2c3806300022ec42ae80eb039e15641af86b3096a12bc17984a905ee061c315857b057e015401b806117662f540b68ba080c301845cf85930fa21d24491824080c301743ea8bc504de30a2020c00101d6073c5d88bfd177e2eb42bd805d04de308a01fc00f000a00042ac835f0d6612d425784a9030e1df45fe8b3d17a615d421b862b1c26306a007c00500022ec41bd800f1bda1e743be86ed167a2d7401f8511184500fe2b88dc4801f0dec359800106be1ac42ac808b000a00045d8800f00c200fc5df8bbd0ef215c45a48511178100fe0008bb1001e018403180050aba00fc2b8857918361de401b8e66807f010400085590d661ac40c38115007e3072030c37b035a2cea007c00f00c22cac5948115167d0186002805f0082020c0318085005e01843bc89d3177d018e00280e301be2efc3bc8b4880c32d2408a8b5e808300145d68baf0ef214445a3400f8b0e00140008bb10af2003c02f8041175a2e7c3bc80e3006e1dfa020c00100be2ec42bc837b000a000c0208bbf178a1de43ea8b491766037c33182028083017c071850d0ead000e2c380010ab200c401b877900062e243ea873117a500de0008559005e387c3988054801f00045d8857901d22ca45a1806b0faa2cb41428b411e6231ea002c001176215742ac84b5095e061c2d8800f006e015c0028b3b0a6e010459a83f30afa01c4594404196560be417984370af62ca430d8b3f04521fba002c185000900de00080e91bda1e7465a86ec801f00045d88081001e01042cb803680ab2d6c5a38b631b962d2a020c00f010200045d8804100aa1ed40d683b080b3111c5054055801e00043ce86ed006a01045d8855906be061c02a85750359015604086b3096a12bc25483b1086e18ac5b38c208083003c04080011762161c01bc389076100d6000855900aa12a42598112805b1cc421e400f8102) (ReplayFast.packedGroup 6 0xce2708032817302e4142c16102fa0f2c1a2886110ae1b9443941df870e0a120b0c1df02c10b060c58187061e07b405c42a98d5a0aa2147c35f01621bda146c18d030e0c4414642878cea0b4211ac4e11c61074611a834a817b1354649405d89b2017205cc0b905820cd44288853046e201a05cc2c1066e0ccc05c82e7031a061c16b828f051a074432680bd066a0ce418e8851104e21cc429886b0382054c27386ab060e045c71888071a4e02c43ed41d1803e37c205ec2c101720ccc19c88c104ce0b9c16b8287117a1b840bd88b681730f341608337104e02f41608339066a21fc19988c1066e007c013812b022e225c00f8025019e02e441140bd85c60b0419a81d1004e0b04199801f066e04ac19a8025019e0f7442880bd100d0f761608335003e009419b80cf0666005c013818710ee22f444d880f038208dc6ab8303016202dc65b810f04d632820e8c87506660cd444188810d56054c19b801f004e04ac08b81d10e3a163a0e8c333066a220c165825706060c743a686e903a20d3469342e385820cd41998339066e0c741e483cd10fa24444558847117a0b8c44943cd879a0b0419a833306720c7435483dd02a613841ef88ad10fe230444b83050382095c374871d1c610f7e37083cc87bb0f341608339066e1b8442543cd82c20b0419a833306720cdc18e8879120620f445b888b05c6228a1e4c633092d0b8e12b81530d56346c38e8d6085830b0417181610d5a1abc43583c790e61b8443042e385820bb41ef42c1861a3742154c337061e3742152c81d0162223a08ec65f023905860bd816085471224136c4c71dc505860bc8dfd07ca058211fc10902aa38ca0b0c179079e21ac0b0880d079222720b0c4cd047e058446384891dc507de32f82a882c30f3c0bc886b060a1aa411f82a309da09b40fb826d09da0b3c152883911e222d41c1811702c22222152c4ed099a0a941f18834854b0b3c1918b651b821d8c1a582391bc613b426683e3110d07de16783050d522054401880f02a60c8c5b2811904ae1c7438f8dc10dd220743aa876307060a941a581f710150a8e1e783c6847f0f7400b80270836043c2948531079e19642668179079a215c00f8027059e0a8c423881f047e2444136812b117a045c5b981611bc6224a0b0c23902c108fe19182cf09ce242417188bd047e0b0408c88f507cb13a43f8423f88f223d433e823e85c7045c6b0871f0eaa0aa432d823e854718e417182a30dc6212a151c1891a02007c013826d025620b4674811b054620e433a8d0c85c718e42618323053e0b8c1f288f109da1fc21f2c6e312190b8e3718873003e009c276826d070604ac1718ce9194e045c40780b111050f360bc83cf07990f761e7810102f20f36406889d11560f261ee889d079e22ac180882909da09b444d8117079a0f241c188a6879320a41918881079208e468743e38912141a1eec6e311590f1e1e3886a879f123401f43cd85960b3444e4287831a061c143889a87971ab418d8dd0879320a40588880878f1b8c43942a984ae0aa21e2c2c91ac90e9e2e083a71bf2128c2568ddf05d616ba1d3c2e705e2377c25385ae81a71ff40698c2d1882037463740c1845a3254060438589e20e1c74643818d52130c3ae437b839619521b5c6ad0f610da633986070db10d862438e9883330664362435f89c230d214fc405053e2d921a4c38718e10bde33a8641052e0b1214ec1c3013e031414e42d1881a3a62162c4f30d8d07fe26c8221092e09bc0ff42c186460aee3c781648567046439e429f8f321c7a14bc6050bfe0612144c6c309461b146e881d4850b32fc74c428394220a064f686e7142d09be18c872b0fba377c2e48184833315e46ef85a5033109b633b826c848316942bd8184847f12342cf869a840313844da8504809f013c1f083790aaa118a00cc0190401065600c8194847b006462c42238032190a08fc019023d02d600c80b4842700644d0421180321822107c0190bdd083600c8d548407006461d41fd803233f2060c019018107ee00c860083f3006422141f580322afa0f1c0190cfd075600c87e2839f006463a41ab803206aa0e2c0190be106b600c8c8a835300642e241a7803215a20d1c0190bd5068600c8de8833f00640e2419b8032191a0ccc0191c51061600c853280570064015418389e61fca0c0c181140211ec4ff418188fa11e45044171802a3a6a0b6c7990f11059e32d8968822b0ccc08a414185a2385a08ac2d10421044e1988b6481d7167c35140b782a61aac198873e80430be405b401990d20d84010801906be03aa076c10f02b90166184805881d7167c38540bd822e02e60588237195902de00081ee815f1bdc0b3403b848600ea04dc30907bd022e282878b0f8102261a2822e810b040470040838e36141203ec5d3044101c610c876480d70c642ea868280d30c640b84063822e0b2c65740618baa0ad202fc339045d017618d815c80b30b441c040418612010202bc4d50429015618a8290808309641688290807f132c771403b866a390a01cc56b00d100de122836a806b0c24226402f8a4614ac2f1402d87c216440ae40038b4a32642f04001896612bc35886b300020d7c07585591762000c0168c05005e2f3401a841b0dda1e745dc8057180e00dc2c18e5b0b022fc40578c0f08d2016201bc0370732))) (q (ReplayFast.packedGroup 6 0x143c28e85890f9e1f5c3828007085a0f845fd86e10b71001e006800701be027209cc13917e60e8c5994139872a0e6459c40558976138c355851f06ae0d7428b850f06b20f8c1c087950852109c0808139026e1b8431e8e690f9e01542c4839f072a0e641cb8c64873f0e7c62f83a118c10e7e1d183a51b5901561ab85170a1e0d642c480551b4a316c1cf8da880ab0d5c1ac80551b421a646d34055873a0e6c62e404183d21b9425d84e306ae0d741ac85050f761ef43d0816b089e10a4213865f0c66010408080fb115e227c21282d300a9022e25d81e909c60d5c1ad841f0862022c1e8443187fe07a417b84230dca204220fc41f03d110b61ab835916a22d5c1ca8b4c884705dc402441f883e0ffc2d88422884b1b8446a44238dc208844104421844221240bb88d4883f12ec271835706b6107c04b808b07a5107e02084bb09c60d5c1ae85050f7a05ac21480fb00ba1b8420ec6e511a901060bb84bb09c60bdc1ab835d06b214143dd87bd0f4205ac2278429084e197c07d81010c6601021fecd23108907a617b802703d221b420e8905109a1b9c1fe441d883a009c41f86e7108a348c418441d88061b9c48a817711a5100e013891511f50fb645283e5804e01bc40d41e986ae0d741f284dd097607a41f683c9084d0fb60b587bd0a0a0fb4471807d121d0ff60bb88d687db0ffc41241e9897613741ab835d06b2125c11083630c66153c21387950f42114408d81e9105d0f96013890506c620fa17bc02706ba0d6c0a983cb09ca046417682f70f521bd4392816505c21ebc25d84c1119e23fc46e830d1a822842020c82f008220aa1f1c35d06b61aac271875e87bf0fac469438186ba0d641c043dd89ce1d7a1e6c50b08510f2e27282ed163635b2146c11b05190e0614b87a308a10bde272815306ba0d6c23c838105ed009e2468026878f0d741ac865f08a90d460a9835d06b6128439281648603163c0b2832311ad0bde3d182ec85e70bb43d4872502250bb61ae835902321142174c42d092210c2026c1c305d2097c0f782e3009a00aa02ac25900a90ac60e182450a110a5e1ad835d0eb90a162cf83b284df28843728a1c831b0ce418784d5031909b62d283fc816b153c2d38184803f007c05a4241803e0d420c6c01f031908f600f8284830f007c0c3411f803e047a115c01f048108a600f82968447007c13741ff803e07fa109c01f05ed006600f80188423007c11e420f803e088a106c01f042107f600f820e83eb007c10641e9803e07d20eac01f03f9073e00f81d4838b007c0e741ab803e06aa0d6c01f038906a600f81ac834f007c0d441a3803e069a0d0c01f0345066e00f81a08313007c0cd4185803e0612015c01f005504d61b1817c804f1334771402582760514625401f804a21ac00f885710ce1b9c371886110e613b41c1827f100e214c11c8026803f007c4354125891a0bb2062c48d1dc5019e07d843c804f201c435885310aa1b9c180832110c205e441380b1022e0b34687401f82f60f1c1868134802f005c12385bf090609b40be40178bfa00c42788017003e1034241822b004e1eac1bd8172804f08ac241867d06763acc11686cb024a0bac17c80268063103424184f1072200c2013c1cb15ca07e4111859b0d41007e00b840d090613c400f867d1d6611a41c880670562009c359822319f1019e241840d003e19f4278846907da0cec2df85fd04520be403384b705aa37f200fc5fd09e2007c01382f305f208a2013c017018a032c206848309e2134c1e581a103d20fbc21d83bd08d200c43d9401f881a120c3d580311995005e2df85fd081a120c2788027003e005c0c48c95042608ac179833502563acc23583ed1bfa117a1e5c4d3034235ca1e2c6e512e50dee3d58dd6816b0c3c05a42b98c3e169431042b785720adc17d435189a2192c57f85cd0b821b0c34d82e90b2a1b740c2434d881e37fa19fc59d120d0bb66fe8ee285c709146e742d186361a0a08fc11f02e90b061c38ede84270cec109412585de2bba005c00b02490af61858c3c82830ccc0a042a989aa17620f1c2f103c500861768020840f0cac10342a58ed61d12147c2dd05790876189821c8427325410941258afa049200cc20f00310a3617e85ac84070c1c64441f5867e080a0f1c2f903e9012e0f1804b02be1fa466884bb1aae280a142c30f067206320f1c04b06361bec6e64199881a12041a4418d833238b20c3c3510c160dec0f14161882210ea025c4bf09fa012c4f781610505012e27f8501097612fc5028dbd092a1244249848f061a24bc0258a1b142e05dc4bd818713b6113465a8c8f139e025c4df818b846e0a3a0c3c18b141a120c206818713c6380407d8108830f0cc41998cab05aa19f41198249048e26fc4e78303030e33120c5c33102322d9458e865b0cbe278c1998cab05aa08cc1248247137e273c1818187838202c412a404b809605dc4bd404b867208bc5068119009623f44f1404b867208bc5068329163a196c025416189fa3a4c1a38ca8826b062c0c686af06720bea05cc65b0789018e16482571aa500961e580b90632061c14282a9069a0d3c19a8333026a0b040128155051a009c00f812b13c2210c0b08063114d033e11c828e804b007c012816f019d0586152884281731ab405c8161061e0d3c6e841618172092c0b087970795) (q (ReplayFast.packedGroup 6 0x4645b2800d0e3e22e437a82d508aa196c0758a10837b009c0de40b982aa02e20c3cd23142102e601381590172233c28c88ff021a0c3440d8177107e01541db8e3280ab054c354802706ba0d6c0c38211111a0154691890509ce3aac6624211804e229450880271a46005c123890511de32ac00688b881730564013851911fe02e447786e302cb23ec1f589048173009c0ac810d114a146447f86e3120a23f447d88b9122a1b6c05c883e82b3001c0b2815909fe11f411f84df0d5611d4372821102ee20dc19883510222045c16088b2847f11f423d88e4842311f4464415982ca001c0ac847d11d9063603e859f00820ea20acc00702b2059400a818c83d30284052802a81e315242a382d0802b13dc26c86ad0422125c11088190446190432480b5042612dc1b28023002a03c4055805c831b244c4758477060105960ac800702ca1464489847508f60a1c47b416582b2001c28c8165109205dc20e416582ca11ec47b41658662137c355847509fe0d440888117058222fa0acc6e1000e11d40ac847d08f605944268837050e20ea0b2c1770dc20bcc003847508fa11ec48a88e9050e23ca0acc4e10d5212fc0a982970e3a057c0ac802702fa209423d805f102d0566270815f004e0d7c0be830d05da348c6f18890809f34cc1d4837303f9001e0f483810dc207a41c08007009e23dc0ac883b0552063437288ca82b3001c027838103d21b940bb88ca809f07a41c0839502b205dc02781651aae20da0b2c34709be0d5c1ae84bb092e18cc213816b0f7a14140b283ff0845013e11f836b19a2054c26f86ab11d2352c0278101115108fe0c6815309be1aac6ab8d4b11b22284080804e831b054c26f86ab06ae0d741ad84bd0ebe1e543dd84970a0a18cc1ff84271aae204a0acc39503d20e040bb8849072e238441083b709e2054c26f86cd0d560d741ad890b02b21c743ae84bb031a1034241823e82b3149c66280ad02b222521cbc1e902a60e0426f86ab06ba0d6c25e875f0f7614141ff8820872b07a41c0841d03d20e04372838106ae0d741ad8395118a12f424b82210c6616c428c88c9084e1e6c3c583d107fe20421cac07d11a5062634281888703009c43142f787de11ca170c4d91ae5050e26c814283d3001c0f482e105ee0e044658d2311e50e0602f83de85ef0bdc180c8f707d6242a17bc02705ee1b9c47742f7804e1b9c1f588fa85c3001c0f48913104a009c48282e105e71b9c46b42e1861a0b840138905097e1aa41ae835b02a61384250872506be0bb6718890f1132230c16a88d085d3105409081031da90b860bb884c83d307a411082e111c6174c48742e183d208f4154c8f300fa236a11ec497047a08820f4c1e90442125c48788f3047b153c10941e9878214640d3804103d2206447c41e9890e150a0c9c6e31209061e01384bf098a2372045c0270116239c26088dc811712ec25e88d8809f0d5c1ae835b09760f32003c007009e022c0c9811b03d2061c457823d11aa1b846b588d6847b146446441878232046c0c382a90dce0b8428c8d6b04790b8645888bb00fa22fa154c8d90dce23a403e88ea830f12f426e835706ba0d641ad818707fe14143dd87bd0f421e1c22783d10cb616c449a8221047a108437088d6847b1b9c372891283d3001c027808b0326009c0be41938232064a0c6c8eb0dc223b2045c04f000e022c0c6819382ee20dc6ab88490dc20ff4426418d800e013c013817d031a1b9c372819306360d8c37d88ec8327242c48a8912831b232428c88d50dc2235c48a88d2830f061c18d88110dca063437d8836831b0d8c412418790421b9c4084165906620c4668884481170d641ae84dd08a21ea439281530796059448082e1070212e425e84bf0b1e022c46488ed11b223ac27b818c81170594196858f02c6022c1808d571225022e056808b0286225447084f71be9050e27b823c811723544578885118a0c6c1548186809f001c01388e7009e2414013808b080620fa045c02709ca0bb43d487251036327c6f1888c809f009c271804f05e620fa027c0270a32022a006c4e30656197c08d83c70596095c0c94007804e0bdc0f4800d107e001c027808b91fe009c0bb86e3119d013e20d8041004e0d5c0bb83e5119e206c4528325059e0404027876502d60f24174404f804e31cc2ef887a80830c6c26c804f00ba014c2c883790aa20b42003c027001a07a400380410116130426188dd11fe009c09cc07d1421027634b86c28117009c1ab835d07c61e54214810107d901061ab835917c22f641ce8b2e800f00340f480410982001a02ac0271421010601383570082206c03788a502022df40aa8bdd01be10b2020c4e30d560d5c1ae83e307021e5404e4007801a009c46e88fb03d2138c35580071036009c1ad806f114a0404020822111fe130c31c87408083009c2d885d3093a23fa003c02706ae145c287835917ba2f845ec839b17c616243e787d10e0a1e4c0038407085a01bc0aa88a502022df2006c1e90a3e0d5c28b850f06b2022c0208055001a2f845ec839d07362cbc5f185890dc21f3c3828e69000e10b40aa8b7d0202050c31e8bc70d2e2faa006c1e901160154020841b0a2e143c28e8359027200341ca839718221b842c487cf0fae1c142dc8007182a0f84216409d826e10a2006c35917e60e845fb81390a2e) (ReplayFast.packedGroup 6 0x5963ee81650379014602887e883bb03f46f18819045e060c4f0831d0bfe07fc53d8aa7135a08e41af82fd1985014637386e501122aa45878b1f0d5a13641e887dd092e088439585c908fa0f7c53e8051068205d4106821303ba048413243df82020b3c17e823906420d2c3b38c830e2e334a18cc3a900920ec2162c61f0c3a16540d541e589e20a2c33a82c50d8a0bc41778311103208a41e38197078a07946df421b870e3522095c239139901ee32d893480d713c4066806906321f7403584a50c8207f400c86790b2a0e442c28d8708e601ec10d8d95056e04aa027c487009d0f766b384f100d21f7403584a50c8200640fe86790b2a0e442c2847300f6049c0da404f89e20e1c2cf804f00190eae1d883ab0a960de20b6c3871b0a350c0b683b0868701d46f841e58d5e07941a1825087af02240be412987fe0f5a015c129024600aa1ebc6e716010f4e1ff8ace87a3136433c82228147028c6e443cd88fa259a1e5c47d12c90f262528434878f17742e5818487770eec0cd427b800209ea1e2c2f1032e344c12881ec873b1834001839c877f0cbc53140ed894a105407640459c2a01141d743a78b3216740c243a5872219e423743a3882611b21d0c2cd059e2a12051c0a3073f011402e439d838e07ca1cdc4130c610e5625d8394872f12ec25e8996872b12f457a4381932a1b844c9437f8bf6189a1b5c9af0dc226b215ac689075d07364b886e112dd04ce2438c7081df03bc37383c481df256c370895880270bcc50580af061e004c123806191a2007624b81a70d2a17dc30f401385e6282c05784d900c233441b580130c32371c099812d09b20ad404785c10b9a125c18786ad1aae352c0d383e10b2a00741a9834f05f603bc0ab401385e6017450581a70026165400ec5f50c3d004600e8011021d004e17986ad015e0c3c50584d9056a1704030834f004633443b98353092e16442e6836b1aae352c0878d63002605c40e682fb0f6e03be0d482c3055a0eb2011c02301de0dfa1b5c177015d0d9e26587468563040403140af815e0f3c179401586361bec00a40af815e0d9c1b540cd86321754158806a815f02bc56d836b02fa0bcc1c080cd0bfa0a6c0d3438185e60d8c589832515ee24a40378a9f14ee0e045258099059e0e2e63987650e7233341df43819a8a0bca057c36b015e0d9e03e82f2864717e468886db10320e9c173866d039e068c6c740af86d60bcc49484d90442125c03485b10c660e04372838b09b201a41b385fd1bc62bec5268de10646269c1ff823b0132069c2b680ae86cf136403481a710320d9a1c5c2f312520d8c57d83ff0a32069c6a5804116122a8c179836315f624a4526809904760b3c08082190e1e039c04082aa87030bcc26c806912522b3451d83ff01320e2c4c784e1092e18cc11085b107010e2e566892905e613640348a3b01320ffc24b8633044216c41b18545070314646a58a8b15aa12f46d781010a0a1ef43c3816b197508c60e786d8823f12ec25e8aec821713640de410588220412078c1010299014618c834103860d74356829d019a05d408f82b70216028c118804100ba083402880f10c92176c2ad436b94220dac1b9cadd0dca2c5a1b5c17d06c60bca1b3c9a714f22bec0198a4c86bb1ac470d4323864a0c8c4d34007800e1482179c28705e605e41a3812486b7091c1acc5fd19910d5e30f859519d50d4624686b8830f0c2c0c34203813203060e0823703b1029e11b81c1040500de1a085d70622070c1228c85006e266401080a7035a346406042f3850e05ec4f442ed8dee149a154c5970366161214bc38b1d190a161b8848b05090a1e14b8b11050e0aa45088adb0dc62454589429785e60a1c1548297122a0bb2179c2a9050e0bcc58a4301812e0d9c1e942f395be1b9448a8b1885db1b9c56e421184860842168c24d01350b06124809a85530a1c0be42978dc21b9c5704287850e282a144c30d19550a1e1438d23141d0a1e50486e11419045608a8d1d028109fe0d5804c84831364030423f9a1638c2109c3411bcd084616b89a8837b206411141938db617e4336881903560064084c59b0c2d04160828108830f0924655416d8a9608a20b2c213119a08a20acc67704fe12ac0ac8e911c3a17cc2f681a3186206120acc2610e5d04e63568215124e0c5432684a5094617342e08289039e0bbc31886c70be6068a05ccaff090609042e685c1011719e4337818480ab0c6437d40278bda0e9a006c387076e360a003c02702b2001c00688e700aa11e4477405582b2009c04588ff00aa20fc00688e707da130c013835706ba040431c842f0f2a05b40b2408b82b2009c09c800d0116056401388dd00aa20fc47380b902da0054482416d82a60d741ad86ab07b902e611085b1092e18cc1ab835d06b61e143ca83d7085e025c07d805c80ab009c0ac800d11ce05dc1f288cf10362294080805511fe02e41108a110baa174c43d809911b902e6013815911ce0d5c1ae835b092e088447d86330b62174c46e808b07ae05b42174055804e056402a400d82b2009c28c88ff001a20fc0bb88cf00ab23ec02a80f30325015601385f90325003605c8159004e146447f84d3037a233c186881b00de015400688ef1ae600c43d886b3041d00360ac8027037a233c40d806f030e241419884e7114a001c23a835d06b2)))) (q (q (ReplayFast.packedGroup 6 0x141403587c480e312f438787110f0e1f041ea84990a09016e001891f00e2016c088819f09be1b840de809901ce12f427881a70a3208842fa83910b6207842828475031907863de85250f81039e04c84bd09e229b4019899301ce1c443e0850508ea11f456c83870b3e066469983a9063204841ba81d503fa34f20dec05b00e204440cf8a69155a07041f581e509be069c28c8d4b0cf217d41c885950b0a36dc5658a87034a11f412b82cb0a0a081c3dd419f87d629bc56981c10132039c3878739014e2bac6a58221152216c418181d882230fac0018a2d146e290425e86e1147e069c28c8d4b092e19e451c8a230c6611f408082cb033e05340888c8280e3016c00183eb14ce1b9437381bd00e208ec11c826e80e3299c0f081e70132299c28c8d4b0442125c0f88a75074216c43198a6118e6040403841f19a9608841d085b10e69079e5338a35059a14646a58497149228ac3198d2e83c3291455c82ff059a0d2c3b2874d0a32352c24b8af5153218cc15841bd87d62c1452a8ac904760bfc04c82cd06961da438880e7837a039a02dc00303c2076c27e83d703ce2b3c25e8ae90d560efc51e8a6b155e02640e08221092e16c43268a8d04ae0c0c02d41e789fa0f5c02a41e1800613f41eb8a6700aa1b945298b0314fa2b1c04c82cd0715076e53582371479071e393823b143d008e26c831b09e2010c75181d500ba1fd41de80228087010c1cf41b7802e06da09bc1c3026d06d60da8930836f366c0db81b90dc2246c4a28965010a253a0dcc91d12ce251c0428950836f0f2c37083cc836b1b8449741af871a16640c7419f8e2a1c5c0b587bf03a614120cac6b31919063e33c858482ff0e1c2788d3d017e32fc0cf417399aa036462b415b98da037461f414789e206e41568cec826f06bc17d8261036209fa091c4bd009625d2076c1770426017205fc3870fbd02a623e8a0280930ea41d880491bb5028e6c88b0c8107340c6298149028e3112001c0510006355c2ef849709b2010411083d10c82088c2e48487074e0e341d780a308dd01fe4be86e112f501de37089ce800701440018249007713c4243859f070e187c3108d330bea06aa018c0bf055e05fc0da81b707b100a6270808306bd000e014800300a20b5c145848707bd000e01480510422017c18584f10076026c02c82f1090e0e1c018815503e201fc00187c7043500c6028805f0052084424f82d702ee00ec02c809b05e20e1c24382ef1af234d41bc830b052201dc0188e7307ca01b415a4077870e13c40ae807f094a1f1c1a4403b80a200a416b81770516084402f830b069e00ec243807702aa0f1413e86790d4a0e9c0e383bd04f60e746c24077890e365c24f8d2106f201dc03a87c71ce619f4091815c80ef34842438c8306920e9404584a51a6e05740f081e7052606543448d928077014402f802902ee0844018c387090e13c403b402980a200a4054868100620c2c1b0403180a20c2c01480a900621a040bb82b701d900c63d88031007503b61c2802880771ac417c8001078e07ca014c051061600a46558177090e0e1c01d81c3066a0af41288e9906921a3c74e8dc9076100ee2788487070e00ec028802902ee0c2c65587c71b2e0d240b980ed1ce601b41d541339a12318c09b8d3080ff09940f8826d0bc100ee2438051005205dc278805f00760e1c03bc1df07920fdc65f8679033d00ee1858cab09e2070c19a803b04a221041bd807f031d00a601481db00a2090c1858177069e0d4c0ad8e73072601dc03a863b04a204ca0adc4870052056c028834f03b6090c278805f0616077c33e867904a234f40cfc5ab0c1900a610f805104860c2c0bb834f06a6121c0cf840d09a63a640ae867d00520cfc1ee419f9b2e365415b80ed02ba12a474c867d0c5a367c17d8c710726067a10fc48700a20d3c121805f0616077c33e8679043e34f21f2ce7300ea0e4c23743c9894a0e1c1a48e990fbe19f46cf412389520f240918d9e87c7022c35143df89ae02a46ae8c670b96022c1d386a28247385c492812284fb194413e83dd9a6e022a1e2c4f105161a7c351865104fa3a6469b84b1030a0e442b883f286c3070c12182bd03da099439842b79b2a365c087426583e2154c0f6421f873a39f410f860c84a312cc31782fa8247048c0cf82b6845318bc234846d072637ca0b2c3eb01dd01ae37c834a80a301440b28d4d0d5a0f74035420d95221b84547416582ca07720f2cad10dc22b4a0eec4fd13e106f60408387090e33ca0b2c3eb00a3014409489570dca25c411782ef030619d40b2412992ae1b9c4b74055841a1b943738b1e80a301442ef84fd00aa0f5c106405580a2177c37286e7163e03f404483c3045e2b144d68a7b063a08e41af81e51b822a9c3b182fd19b101460948051081a120c02a820d09e60f0c33a822f030611a417782e705e215ec57281bd030a134c2d541bd8c9e1a6c2a3854d04a207ba094c6e70dca014402a8b1f011204a404481dc80a306f402882291a960832114c4fd07ad084e0088df0841b2ba43708ae6837b1fa402883d31b6e06f437084df15ce2a3456b83d1092e18cc080847d0a0a1ef40b5842b08120d820dec08915d1014637286e700a20834094c6e70dca06f414583110dce378c6a5822f030629ec4d681290452033c04b83c4841b02240decd4b163d) (q (ReplayFast.packedGroup 6 0x772010c33d062e070c01040199a8a001425e84fd00320a1c23d809d00b62bac08c833100e102760c3809d08f612f44d88ac912e6046419483ff040102760c3824912f611ec25e81190662044c100872307fe2004093859f044a1b52031c72310021b5200cc0051bc212f427e86e1050e11ec00c805b013a0c741968a6f038609142fe895b00c608b204ec11908f612f4038c20107fe03ba00cc24906b20062033c07f0f76370471889e4803300140c3824908f6378425e807107fe049c48e859f0236240415c861f0c421c7c2fa85d10dea006403382d70c8a07ac34e816712cd019e48e894703723804269848b041e103c0334071830e11ec28287bb1b8201fc7188da316c9018e05683ff0cae1412026c16d0e5100be2fd8e1d1a71008e269815d06021102010c02106ba17440d581ad1add008612281c3067a0c5c1718021013e04dc17d8227018e013200bc1010185001601180050786005c37286e7160a2c0c26c831b019a125c37d8215148a18cc57a8a99059e0404038802f1572018c3a6876518e62572038c1a70bee06c40d74017802e008c4f3402f864a0c7c55c4017802e008c4fc401782ee00bc186800506fe091c011899f006a32ac00b8a98805f05dc0174017957200c400b8af4805f1b84002824700460c3414488d1003a00d44ce8ab7152e00c400b8af2804701c40028023068213f404e800301121ab40ba8d3f0242125c110831b0c921934320802f02ae07e2044c089022102760bb802280e3008c2df800480c30b2c0784023800a0f0c27e817d004625e400283350046000c1238035051201fc3568d57061e234426c81a7013a19e42788229074a0bec0768e9d19bd008e0028de309fa05f40a380610312355c03883ff09c212f401180a90a0901c60028189061e355c0308335028e0ffc001867d05aa3564105823306ba088424b85b1005e02e405a85a5137a02640c78a0708fa01c46a780e4831f02641ff8d4f05d90626030800e82bf37ac5294061800a091c0308005048e0a240a383ff097a057c4f281170652080400b8d7482bf0ffc25e86e10662005c4f18117040211f4502414789fa05f44968005066a091c04d8289028e01861878060828f06dc002412792a21b844a74001800204da091c9910dca26ba02dc3810dca1b9c4d8403189c200c2011c7bb1b8238c44f040058046017c00289c7000a008c02d812314fa355c25e84df14e611f40018939143e0ffc28280990f7a088424b8d4b0f0e05ac2d8863314ba0f540808cb2824700e402dc005024e29f43708a7a800b0014011817702450016011805f000a051c0c48023000a049c0af803300b50626002812712e1057e00189c0828f2c0c093c1470045016e0bb89ae8017121c02d400580461b84002800b1602049c0bb899a824f355c578847d0006137c0c48ab5049a3562005c005065e1aac011818f1aae0144005812702be07040bb8497132e260c4c4863308fa06520afc003136d049e001832f09be057c0e0812708fa069c2ca819b046e331405887210e86081474281a50bce1d420cdc93f010a252a0afca2f14862894018c47d0109002e01180050062002c4ba4031831e057c01881a6831f001437089fa828306940a041899aae2bc40428d4b1529049e0a98a4315622a4c6b080eb0e3900160118177000901ae1ff892c800b049c01180050d9a355c243806b070e365c6be83aa824f049c0d3802302ee00c62fa8030828f121c02d8d5b0311049e00186e10d9a008c0bb89bf036a1b34019807e8017049c16a863b0016051a028c64d0516249c16b80510346185433c869c83130e1c2438cf31ad235f40e440eb865e1aac4c54093812236ec65c405b8cfa016a003ce03000d016e16a80ea80a30c3c32689271a9a026c16b82ef0b8500c62ca84f10722063c01881b30125008e011805100b61b943738b0107d62c1202dc0510046016c1f586e513f905fe1c782a880470f04011416d838e076a0b2c6b1069902fe19580be8223015457140cd9a9a0332073c0030025032617f82a4818711ec6c040bf823607da05cc1a703fd016e01180510dca08f4581402380460ffc02d803902c9016e028802300b61b94024c3ff12e100e624383870b3e0ea401c831906f215440248cf308321ee405f406b9a7a05fc2bc81de80a313f4028817c80b713c41c384871a6619d464187c903be36140b680750bfe0e9c6fb40518046356c1e989568073103427883870b3e3a6469983a906ea022c0fe8dba80471fa40118089007203ba011c0510112008c372893b0073016c09381108047022402886ad09ea0c84372800300d60a6419e8127173a19f401184d90442125c17b854f0c8212c401c81fd03460e446c1406b8006016c4a889371b5625744b882cd05fe12f405c834b079a259c3b28d4b092e05ac4a3806b0c6604040e94039888a1c9c1278d2918aa367433387ed0f0200e463484571b3101464e286ad09ea01441b1831b044206242e0819b067a049c5ce80c30192008c65c80e706ba010415581a28337125c31984d900b625244a9893312b60c9c25e81c10d56146410a89551b6624f40cac101060609ca0c4c221092e153c18d84d900a21ab427a85e3042a0ef42d285a9190e12dc0b4816f04a2044633e8c8281cf1364356840d0336065417b818905c101ae4a383cd059e) (ReplayFast.packedGroup 6 0x1b9c4d6404988fa2c32013c0cd004e012452f86e10111012602480cd004e334452e4049804e0d1c066801b002e2962013c0cd14ae1b943738a5d14c2297c0138048819b024c06686e1139a348c4e840cd9a96273a049c01b0fd101c66a68070811329746918a608037006c076808902ee245454640898036041c044811f0bbe008a044c10701da006c0448337019a1ab41878023003e135429684f9076e0e2425b8e8d0126093417d8d5901ed047e55486e1154d041e076801b0112033407cccd10045033600d809193ba1b844ed408f890e0f8a044ca8d004601f4106401b82ee023c48a84fb068a13f41b18089019a006c04880428037010c21f801a812314f4340810303aa07d40988e8c803713ec1db86af09ae12dc189834504b60bec00d87e1012203ca00dc0f5003614bc1b240e580aa1354090408f82ee008c047831509aa3504090408f804603bc02a853d01ca13e407c8023076e13e429e84d7011e17d4083811f03421ac425b841703aa0a5c0f4411f9a56092c717410789f214f426b831302ba1c0c6fd81030c220754746839901a503e608f8d2d025205a408340e58a7a039402a408f89ae14f418984f9076e04a4696825b0206167c0ae816f02d203e425982fb011e185a094c1d51a59039614582e909ea0392091c4b50771048610a8054823f17d41db816503fa06841bb84ce823b0d8c011411b80fa008a089c6e5128d044637286e7155503c63738aa681db03b41a384fd01e203343728d6b1552042e02b802281e3012403e8d6b1d2903b637380ed01e225bc6a5894281e3044c49740ed8dce0d1c27e80ed01e22a9c3728135155103c66a5834709fa010c5628a7b063e08e40888089126a1abc27d82870cb6137423d80f10812102c6ff8b0c81db1b9408580ed022701f4024410b8092015c48a8e9481e30b3408d84530f521be43ac82da81cb07540728def1d1a173c11540ed922a2aaa072c4d709ea0edc0ea870307ea0e4c0f440cd9ad60442012c921004a338409f8c44818715e40c2406789c6019a013c4d50ba610643208d4105ce312401381cf19f60612030c0bf023611e403040b993ae095c4ef40b584ee3a12031c063120102b62cd85d10c41029e0fe82c4813f095c08e406d998a3544053404380860126011891500921fa2035ca970dce2a1a024cd230047008c021c01913f1008e00c8023008612fc58285190729008e0118043009214640bb86e51b6d012601180430976124400c80050a32047c020839708f604641988b1d0cbe2ac4372809f1b6d010e00c89fd0046352c3728019008605dc4f340438046136418d86c30c661b9400c8005008611ec28c80410092027c543898d15960cc405a40498092260c4cb89891a4a02fc3ac879e80930464089833100922a4c0368a7e80931c7c3aa871d02d6349405f8ab08087001400940238dc227ec00cc005097a00641a386e70086012405c893506c6196c58a8d6b09ba11ec4f082cd023601ac28287bb0f7a1efc3a987a10f0e1c5c3b782a708a605345538b0d0936102407d8313004501ae1b1806a80931b941a384fd06e6044426c831b092e085437d863315522c3c08080490185010e00c834709fa010c09a80ac818f0b3c17e834a815b010c00c86e5068e12f400280b909b2088424b80690c66069c6a58519008213e4057847b015a0ffc0638967128e03b415581010f3e020438c8150815b11ec26e85f50b6212f428287bd0f821e1c0b58711019a03b411d809901ca0f5405683b507f103b64b38d25128d03365158d251491031e16789468087010c48a80b980320d1c3f440a985fe0c840e840439d2a00660028019002e010c05c836309b20c6c24b8373042a1bec3198a8d15ae040405480c281730064021828081530ffc4ab404382ee005e00c80170086050c4c88019002e010c0a18221092e153c26c80050152178c2d385a50d5e2b7423d811909ee347c36384b7063a196c2048b1c8153005c08580438032010c00b406b87fe04a2021c979097a001427e828700d6046423d8201065223f44f040178032005c5748049000a003c00984970c66010c6f084bd0a0a1ef40b58d4b1aae12f45038d2513b9005e0028019001e004c24b86330636136425e80170246044c37d80b8802f00140078013092e18cc0218de1097a005c1ff8d5712321aac0a981130e3a05ac4b1840b033a1d7200bc4970c6602a46a58d57002d02e610a871d15ae2a340b58d24816b040414f4017930a005c4d140a982320cc4100406d8cbe32c2021c47b08fa0dcc6ab8b068033006448a84fd02fa348c00c40238ca6008a00cc01902ee010c0ee40678236197c153404389b2146418d8221092e00b40d3859500860e24345818c808717d415583890b0a010c6a3401980321fa40338d57008213640d3830d0bea0aac14d806d0ff5027e0d38595044213641868d5905aa0ccc33d861102fe1fec04ec3ad0b060b0c15f825f0259019e00280131bc2027c054809d08f612f4033850481530c3416a88d1013a11ec25e85050f76370405480b5013201fc0c589d0816b247410b893a815325fc49b8c9f1441027e0098de10dc2027c23d84bd0a0a1eec6e0811300fd027e1ff892e813b0ffc0da4071862a193449382d304b2170a030c71300c100666a2801880b718e46924021848a008200cc01902ee))) (q (q (ReplayFast.packedGroup 6 0x26ea027c003142501360018a148093000c5004043800627da01bc003125500d6001896c80671ac4359818480630b9c05d402f800633c2014c00312ed009e0018a268047000c4f5401f800601a4508401b800601ba00ac00313bd003e0018a10800f0c0c1014001862e0a742fe824503860cec1ae8095036200040d581ee8007003c0038003011e006a001c003000e005200dc007003e27b2003c0030136001c011811d001e026c00d8007800e007c00789870dca2602011c00f003e026c0174007803e003c003802300aa009c6a58d16804f003c0038023003e2a346a580548047000c0038015803e003c00a8088800f000c00380230062010c003800f004e008c0188007003e003c2ef802914561b945114029805200c411b80768063001c00f81dc805f000c02d4029800e007c077810b003e003c089893c800f000c191804f003e003c00382f301ce0dfc0c180270bce00dc51486e71445001e027800707fe00a400f800f00d500a62fc86db1032167c336804c800f003c018804f000e064c00780290dce033c5148099152d00a600f800f150e00cc5114007888a013c0078029005e009c03c80350dce2a740248006806b007c0078db101262a22014c00f0052009c3f285fb07060da433684ad0342042401a4029809e007c007805f005211dc03c8a9d0dce2a2202fc04f06be1c8c0588153003e003c24984bf151e28a401b80c90bce3874541404f8006007c007893d0dce0c8c4a24037846e028a00fc003003e003c4ec40319bc6009a00fcd2301f2000c6918091001f00dc02f800f13da1b9450c400f82ee00dc4bc800f00be008c24b86331aae00dc0548a19020200c419889e1009e0b5400f8012801f00dc02f800e8153280c01bc03700be046a021c5fd008500de02f84fd13e20d6c01b409388ee00a203fc2c9012500de02f811b00be00dc0ee40798b3e0a141b8848b020a0ea403981e91c660eec5274077817a19046a082eb1892174c05185e70caa06142ca8616806f017c0118d2b00ee05dc668805f006e0bcc03c89c10dc226fa03cc0a919a2135c02f8303046e070405a86ab0dc20cbc03f815306be02c405180b70bce095c03c89e30cde0ccc16a8254816b070405482370606334402f897d1436054c196835f01621aa438e8d1b04ae279419982d50cfa095201bccd1019a1b844df832f0dc21aac66880a9060608dc0e0897b02a6327c05880370146278c2f3833305aa02d412a40cd80be270402f8cd114360c1435481c1019a25f44f2832d006d03360e080a9046e017c6688a1b060a1aa419982d512fa054c64f832d0162028c12a85e7016b19c433d859f009901de668807700be2742054c05f004601f40da805f802a13f404d828302ee017c009809b11fa278426e84f71c0a196c11f897881470d7c058832d016900de0a980368137348c48a87e8812b09146e9409385fa025201ac369006a08c2047c0031a2d02260788a8c80b70444106404f89760a7a01cc04f00710166261805a80af0c3c468404b804e296a022c045021d007e187801f18921b242e38599011d012655084771539011e0d88db8808713542e98d410832185c62489ab05d61904044403784ae0b94480401b9a76006a01ac1e30b5d001630c805c800700dc133800509fa000c01a817c806f352c13380051bc6003a001c267000a011c0018c27006e008a001c04704ce00140218003191e0d040e183111332084407286af09f603cc0fd8d190bba065c2ce836519b60f6c0f940478086011c133800502ee34ec12940478086015c13380050682011c613805701360772023c34101360a0201ec9b302e630da00cc23b1379005e0238d8a800f12ec014400581260014013801b000e0164119830911fa09641998d4b008611140248123002e0dac0e6832d16ca02c40af80a30e42070432d87430282081200bc0490a7a135c184825905ae08746358115038a0fa2003c0931a96010c00d8027000a02a4066832d16ca1c843a184450032005c1e082d7007a001c09380b113ca1b8455e8a3305661b3c0064007865a2d9438f86f50e3a1fdc0b5847b009604f415980670cb6198432e89c110e2286c2cf869d0c66001a066cd4b002e01fa054cd4b002e003a051c32d056610fc05140179a460ce404d8043002e323c126401789ae0ce467b8445002e0ce4168404984b20b5c69a833306121a0469b81a9022900f632982d7061232d4086876105260bbc12e8355007a337429186870d39006612482c105e2326a00bc68102060d9435784f707f5001e183840b080a109c35e80ff0a7e0db42da8006800b00146a582f2800b006400b80270092001203cc3b709e20dbc03c839103421c0a006c2371d09001602f8003000a0cb427080a9039a30d4058815f0e42070411b87430412179c00640a980ae0012044c5950c2618541be81848033005c00d80190093013c0024019800a015c02f836a802f022400c801b009202240548017019a1b9c57c40cd82721b9457d4017802e2b32054c005011302bc0278048809b068430b4049804e006c0248add0dce352c58a4049800a039402b86af01fa08bc18e87b1011201343738ac509c20124166811718a20aec6e080fb0ec61a040548a50809b015c04480e5045e060c07e8aaf0bce0c7411a87210e86000c4ab804d147a02c474240899322) (ReplayFast.packedGroup 6 0x9c435e84c50085004600984e5001e002c001800102ee03b409780170b62001c185801b00620d541638d2301ca2d940a5871f01f61c5c0ae814f09a611e40738011013e026a00cce5507ce07b200bc59f0c3e312c00e8c4f005e0fc40708dc507c230ba008c06f093a024a005c01102f900060bd801902f600ac00580f3004a05dc0b88001004204bc040801702aa0b54041402180be06040248e770202341a00bc02b02ee009409784d3004100060158177004a04bc00b82f302f600a4272804f01e6017c01680d702c61c740b580590092134c000802185aa0082000c17b0056005c17980f300be013c0bb8029005a139406b81630e3a05ac02c80490016008c269815502ee00ac0128171025e05ec079800b002e0c3404687c304f2097c082816101ea02ac0748d71007200040f784af0bd10096016800b02f600940aa8027010232f406e8c788043002c015830d02ee008403a815c805b05ec015801705e605dc077400b88ea05ec015801705e60c340bb848b01e600a402f804909ca021400a800b001d00ae243817b00320a24015402181020082015c17b003200ac011402188020524010402b82f613c40408177005600946c48d9f082a018474c402580320092015c17b070e006c0bb83430692066420a802b0089009e06f80e3192e04fc63b4025810200b4071802480470204028803d02aa051401180d701b23412011cca501c63282010c0810e96035c0ad401782f6005a00ec035189500460238179001e05e402580111ad61ad40bc817713e100460bb8179006e0044011805f002a01fc3b187530206004c05f828d00f60132005c00b19550066013800e802f0014007401182f2004400c80170042003a00cc1790191005e119801700ba08cc00b83590032070c0c88124802f08cc0648057123e13ac246859f00820a8c0598e2f014e0b64322831104ba014c1d98017003901863378387199e0e9c3018dba8083167c66483510d4602b415c804080bb00440e1819102f900d601a8c4e80af04ac4f64019803227b2028c0d3006d011e0bc80f28057167c0074027801605ec01b400b82f6000e07b8177049203f4013802900a20c1402384d700160d3c186815d014202941a9824700aa070408480b104ce08cc66280b70e42000c134826b0e860a3c651802b0f85009e119824901ee03f40288305008e135c005834f061a057404b805501f2070405881d70e6e370426d85270099002e0bb80fd04ce091c02b82b71ac603ec0058353004d002e0bb80fd00a203dc16580290092005419684c30c720a7c0058012804f0554013405780f2011a028c0ff008d012e002804e808f09240bd8055008e05ec07b80f9000a348c026806d009d011e0bd804280831894061403185e22bf4018403f8cde0e8a01cc1c306160cd417d403581b630e2017c0b90759009e068802719ae31b2016c133005a04ec0a28c4e805b3424672813f188d009e06c80d51865001635a8005000e123435a8005007e001a002c02709963b8c11085d30baa00d42e685c10352009c03881a70b2a00bc02e8dc7000a125c0bd802d090a1a5c0968038805f01c411085d50b9a170401381a70b2a00140bd802d035200d401786a3090a39fc01cc61f058606c4125402f804e125c26586971dc500b601384ef06cd009e01381770442009c16a85cd0b8206a46ac86150d3a19040d186bf00e217541a78d57061e174c01680050ff6002c04e4027806e08842ea80550442175403885b10ba6069c28c84970c66008c01385cd0b8206a40ac8035008608ec04c802f05be0b7419281d900de024c39d82cf02021d3c6a9402f8476165404c802f00821d9401c834a8083026439c80c1008e012a017c23b018e1d9411d82cf005e086201ac0350b2a069a01ac035044100e601182cf00bd00d628c86b5079e001c2ea85d300e2010426c831b000a069c2bd87fb0759007e6708ce519ce338c0328c9c803b021c03983a8800f001c00e804f003e02441b18035017a352c28c8103011e028c03080ae805f0404024401f809e003c6a2804f003a05f41b1810300220334057801b0046033c013834b0ec61d4c00a805f017e0132008c02f0045001618d86fb00fa0044002401d81f2001e0078e09009e0424668801d00a2001c2738e310e3e1bd46ab801f0112019c01c8076803f0904273801f1aae03c404a401f89ce0b2c12b8e310e3a1d346ab815301d6007c0344007817a02a405d80b5198a1c7439c8d45044201ac2d8800680a3042427386290036028c05e8e310e3e1bd403380511251007602b824700390426691804c80eb01d473f4033806607e2083c39b04c604b2081cd5b001d03fe668804e81fb03cc02f40a7815a029a029c6ed052a154402940f781ee016a07cc177005103de123800e81e7006c01b40f184ae0b2c718871d0e9a007e08084d9061a007c361863304ea0c0c02a40ef823200a2029c05306f102e61f8861e8007000c05c40ed800606fa073c0031b1903960018ac2819f000c64840cd80060a82064c003189901960018064817b000c4a640bb8006299205ac003150102a60018ab28147000c4b0409b80062aea04ac00314e1024e0018b0a8123000c48b408f80062502044c003153501de0018a9e80df000c552406b800628c2034c003148d017e00189d680b7000c4e540558006)) (q (ReplayFast.packedGroup 3 0x142788103001e002c0018001066a17f40dd80cb06ae187c30e89a505ea0bac0e585470b2a25ac019808b0d321a54083803e8003003c00580031992179c005800f1a460004002810300520394026801500b6358405887210e86003402a4005801605dc007800505e6002c69180070012179c014801500c60132004c00f0016000c6644007801e002c001828880030004007818700150006007800b000600ec005800f000638bc00581770052003c005817701da04bc00d80030002005c560830b003200242cf861f0bce175c2d88013002211c40aa8073003e348c0728b650e3a1fdc003806f00c602d2003c007060a) (ReplayFast.packedGroup 0 0xc266800080070314000c037000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24662 : (runProg 6 (evenMask 217) (s24662,get4 s24662 0) p24662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h78 h80 h84 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1161,(R (R Z5398 u20 20) u84 84),Z1161,Z1161⟩,⟨(R (R Z2052 u36 36) u39 39),Z6592,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,Z2828⟩,⟨⟨Z141,Z4370,Z141,Z141⟩,⟨Z1345,Z5593,Z1345,Z1345⟩,⟨(R u100 Z2270 100),Z6949,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3043⟩,⟨⟨(R u12 Z475 12),Z4704,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1504 29),(R Z5812 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u64 Z2449 64),Z7224,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5236,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6200,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2616 113),(R Z7544 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4043 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1192,Z5430,Z1192,Z1192⟩,⟨Z2151,Z6668,Z2151,Z2151⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R u78 Z282 78),Z4435,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1370,Z5641,Z1370,Z1370⟩,⟨(R u45 Z2312 45),Z7041,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3102 124)⟩,⟨⟨Z551,(R (R (R Z4785 u20 20) u72 72) u84 84),Z551,Z551⟩,⟨(R u29 Z1555 29),(R Z5922 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z7318,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨(R Z933 u84 84),Z5293,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1858 100),Z6408,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2681,Z7688,Z2681,Z2681⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5463,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2187,(R Z6740 u104 104),Z2187,Z2187⟩,(R u124 Z2973 124)⟩,⟨⟨Z340,Z4510,Z340,Z340⟩,⟨Z1409,Z5700,Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z7088,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3202⟩,⟨⟨(R u12 Z575 12),(R Z4833 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1593 93),Z6020,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z7496,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩,⟨⟨(R u29 Z1044 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6480,Z1924,Z1924⟩,Z2762,Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4294 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),Z5520,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2230,Z6850,Z2230,Z2230⟩,Z3019⟩,⟨⟨Z369,Z4615,Z369,Z369⟩,⟨(R u29 Z1476 29),Z5742,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z7176,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z745 u16 16),(R Z4884 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6092,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7524,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩,⟨⟨Z1133,(R (R (R Z5359 u20 20) u56 56) u84 84),Z1133,Z1133⟩,⟨Z1969,Z6541,Z1969,Z1969⟩,Z2781,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3988 u20 20) u72 72) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1172,(R (R Z5403 u20 20) u84 84),Z1172,Z1172⟩,⟨Z2083,(R Z6612 u104 104),Z2083,Z2083⟩,(R u103 Z2832 103)⟩,⟨⟨Z194,Z4398,Z194,Z194⟩,⟨Z1350,Z5601,Z1350,Z1350⟩,⟨(R u124 Z2280 124),Z6953,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u78 Z502 78),(R Z4714 u56 56),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1527 93),Z5842,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R Z7265 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5249,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6216,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7550,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4202,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1196,Z5441,Z1196,Z1196⟩,⟨Z2158,Z6696,Z2158,Z2158⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z293 78),(R Z4455 u56 56),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1383,(R Z5649 u56 56),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z7054,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z558,(R (R (R Z4793 u20 20) u72 72) u84 84),Z558,Z558⟩,⟨(R u29 Z1565 29),Z5980,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z7335 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R Z959 u20 20),Z5305,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6424,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2714 113),Z7748,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4247,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1242,Z5493,Z1242,Z1242⟩,⟨Z2198,Z6766,Z2198,Z2198⟩,(R u124 Z2983 124)⟩,⟨⟨(R u103 Z344 103),Z4527,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1414,Z5707,Z1414,Z1414⟩,⟨(R u109 Z2357 109),Z7092,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u12 Z585 12),(R Z4838 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u64 Z1624 64),Z6056,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),Z7505,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩,⟨⟨(R u93 Z1082 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6496,Z1937,Z1937⟩,Z2769,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4300 u20 20) u56 56) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1309,Z5533,Z1309,Z1309⟩,⟨Z2236,Z6887,Z2236,Z2236⟩,(R Z3023 u60 60)⟩,⟨⟨Z406,(R Z4659 u56 56),Z406,Z406⟩,⟨(R u93 Z1485 93),(R Z5749 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z7185,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3317⟩,⟨⟨(R u80 Z755 80),(R Z4889 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1733 u36 36),Z6132,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2588 49),Z7529,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3617⟩,⟨⟨Z1138,(R (R Z5367 u20 20) u84 84),Z1138,Z1138⟩,⟨(R Z1974 u104 104),Z6556,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2810 u39 39) u56 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4007 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1179,(R (R (R Z5408 u20 20) u56 56) u84 84),Z1179,Z1179⟩,⟨(R u109 Z2116 109),Z6629,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2870⟩,⟨⟨(R u65 Z232 65),(R Z4407 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,Z5607,Z1356,Z1356⟩,⟨(R u45 Z2298 45),Z6957,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3088 124)⟩,⟨⟨Z512,Z4730,Z512,Z512⟩,⟨(R u93 Z1531 93),Z5855,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z7308,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3395⟩,⟨⟨(R Z906 u20 20),(R Z5264 u56 56),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1808 103),Z6244,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z7559,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,Z5449,Z1200,Z1200⟩,⟨Z2162,Z6719,Z2162,Z2162⟩,Z2942⟩,⟨⟨Z308,Z4479,Z308,Z308⟩,⟨Z1394,Z5673,Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z7064,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4798 u20 20) u72 72) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1569 29),Z5992,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),(R Z7370 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3501⟩,⟨⟨Z980,Z5312,Z980,Z980⟩,⟨(R (R u100 Z1869 100) u104 104),Z6440,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2734,(R Z7810 u104 104),Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4254 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5504 u56 56),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2211,(R Z6798 u104 104),Z2211,Z2211⟩,(R u124 Z2987 124)⟩,⟨⟨Z354,Z4536,Z354,Z354⟩,⟨Z1440,Z5723,Z1440,Z1440⟩,⟨(R u109 Z2361 109),Z7107,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3228⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4848 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u80 Z1646 80),Z6065,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2554 113),Z7513,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3569⟩,⟨⟨Z1096,(R (R Z5339 u20 20) u84 84),Z1096,Z1096⟩,⟨Z1945,Z6512,Z1945,Z1945⟩,Z2773,Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4309 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z5567,Z1327,Z1327⟩,⟨Z2240,Z6894,Z2240,Z2240⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z441 65),(R Z4678 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),(R Z5798 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7205,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3326⟩,⟨⟨(R u80 Z759 80),(R (R Z4900 u56 56) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u100 Z1749 100),Z6152,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2602 113),Z7534,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩,⟨⟨Z1145,(R (R Z5372 u20 20) u84 84),Z1145,Z1145⟩,⟨(R u103 Z2022 103),(R Z6572 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2817,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1184,(R (R (R Z5414 u20 20) u56 56) u84 84),Z1184,Z1184⟩,⟨Z2133,Z6648,Z2133,Z2133⟩,(R Z2888 u128 128)⟩,⟨⟨Z263,Z4419,Z263,Z263⟩,⟨Z1360,Z5624,Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R Z6984 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u12 Z519 12),(R (R Z4780 u56 56) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1535 93),Z5862,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z7313,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3439⟩,⟨⟨Z928,Z5280,Z928,Z928⟩,⟨(R u100 Z1848 100),(R Z6264 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),(R Z7652 u104 104),(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4230,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1209,Z5457,Z1209,Z1209⟩,⟨Z2183,Z6732,Z2183,Z2183⟩,Z2965⟩,⟨⟨(R Z323 u39 39),Z4495,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1403,Z5679,Z1403,Z1403⟩,⟨Z2329,Z7084,Z2329,Z2329⟩,(R u64 Z3171 64)⟩,⟨⟨(R u12 Z568 12),(R (R Z4822 u56 56) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1583 93),Z6001,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z7492,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩,⟨⟨(R Z985 u84 84),(R (R Z5320 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1905 109),(R Z6464 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2755 u56 56),Z7846,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4277 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1281 93),Z5512,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R Z6831 u104 104),Z2223,Z2223⟩,Z2997⟩,⟨⟨Z360,Z4595,Z360,Z360⟩,⟨(R (R Z1460 u76 76) u84 84),Z5736,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7120 u104 104),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4857 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6076,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z7517,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3579⟩,⟨⟨Z1119,(R (R (R Z5348 u20 20) u56 56) u84 84),Z1119,Z1119⟩,⟨Z1956,Z6533,Z1956,Z1956⟩,Z2777,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4350,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1336,Z5576,Z1336,Z1336⟩,⟨(R u12 Z2246 12),(R Z6924 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z455 u77 77),Z4691,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1497 93),Z5805,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7209,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3339⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z5204 u20 20) u56 56) u84 84),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1763,Z6188,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R Z7540 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3642⟩,⟨⟨Z1154,(R (R (R Z5386 u20 20) u56 56) u84 84),Z1154,Z1154⟩,⟨(R (R u103 Z2027 103) u104 104),Z6580,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2821 103),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,(R (R (R Z5399 u20 20) u56 56) u84 84),Z1167,Z1167⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z6596,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u12 Z146 12),Z4374,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1347,Z5596,Z1347,Z1347⟩,⟨(R u124 Z2271 124),Z6950,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3044⟩,⟨⟨(R u78 Z491 78),Z4706,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1505 29),(R Z5813 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2452 64),Z7227,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5238,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1789 u36 36),(R Z6204 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2617 113),Z7546,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4046 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,Z5432,Z1193,Z1193⟩,⟨Z2152,Z6676,Z2152,Z2152⟩,(R u49 Z2895 49)⟩,⟨⟨(R u78 Z290 78),Z4450,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1380,Z5642,Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z7042,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z554,(R (R (R Z4787 u20 20) u72 72) u84 84),Z554,Z554⟩,⟨(R u29 Z1556 29),Z5956,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z7320,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z934,(R Z5294 u56 56),Z934,Z934⟩,⟨(R u100 Z1859 100),Z6412,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2682 49),Z7725,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4238 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1229,Z5474,Z1229,Z1229⟩,⟨Z2188,Z6741,Z2188,Z2188⟩,(R u124 Z2975 124)⟩,⟨⟨(R u103 Z341 103),Z4511,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1410,Z5701,Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z7089,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u12 Z579 12),(R (R Z4834 u56 56) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1594 93),Z6024,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z7502,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩,⟨⟨(R u93 Z1070 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,Z6484,Z1925,Z1925⟩,Z2763,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4295 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1299 93),Z5521,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2232,(R Z6856 u104 104),Z2232,Z2232⟩,(R Z3020 u60 60)⟩,⟨⟨Z372,Z4619,Z372,Z372⟩,⟨(R u29 Z1477 29),(R Z5743 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z7179,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4885 u56 56) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6096,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7525,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3614⟩,⟨⟨Z1134,(R (R Z5361 u20 20) u84 84),Z1134,Z1134⟩,⟨(R Z1971 u104 104),Z6545,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2783,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3994 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1175,(R (R (R Z5404 u20 20) u56 56) u84 84),Z1175,Z1175⟩,⟨(R u45 Z2084 45),(R Z6616 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u1 Z195 1),Z4402,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,Z5602,Z1353,Z1353⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6954,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,(R u124 Z3081 124)⟩,⟨⟨(R u78 Z503 78),(R Z4715 u56 56),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1528 93),Z5846,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z7285,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5253,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6220,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7552,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4203,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,Z5442,Z1197,Z1197⟩,⟨Z2159,Z6704,Z2159,Z2159⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z296 u72 72),Z4462,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,Z5652,Z1388,Z1388⟩,⟨(R u109 Z2318 109),Z7055,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4794 u20 20) u72 72) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),Z5984,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z7336,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨(R Z960 u20 20),Z5306,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6428,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2719 113),Z7761,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4250,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5494,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2199,Z6767,Z2199,Z2199⟩,(R u124 Z2984 124)⟩,⟨⟨(R u103 Z345 103),Z4531,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1416 12),Z5718,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2358 109),Z7093,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4840 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1627 u16 16),Z6060,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z7506,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3563⟩,⟨⟨(R u93 Z1083 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z6500,Z1940,Z1940⟩,Z2770,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4306 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1315,(R Z5538 u56 56),Z1315,Z1315⟩,⟨Z2237,Z6889,Z2237,Z2237⟩,(R Z3024 u60 60)⟩,⟨⟨(R u1 Z408 1),Z4667,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5752,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7202,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3318⟩,⟨⟨(R u80 Z756 80),(R (R Z4890 u56 56) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1734 u36 36),Z6136,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2589 49),(R Z7531 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3618⟩,⟨⟨Z1140,(R (R Z5368 u20 20) u84 84),Z1140,Z1140⟩,⟨(R Z1976 u104 104),Z6557,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2812 u39 39) u56 56),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4023 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1180,(R (R Z5410 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u109 Z2121 109),Z6632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2873⟩,⟨⟨(R u65 Z233 65),Z4414,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,Z5618,Z1357,Z1357⟩,⟨(R u45 Z2300 45),Z6971,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u12 Z513 12),Z4731,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5856,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2495 49),Z7310,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3432⟩,⟨⟨(R Z907 u20 20),Z5266,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1809 103),Z6248,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z7625,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4219,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,Z5452,Z1201,Z1201⟩,⟨Z2176,Z6720,Z2176,Z2176⟩,Z2946⟩,⟨⟨Z314,Z4487,Z314,Z314⟩,⟨Z1395,Z5675,Z1395,Z1395⟩,⟨(R u109 Z2323 109),Z7066,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z563 u76 76),(R Z4802 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),Z5993,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z7390,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩,⟨⟨Z982,(R (R Z5313 u20 20) u84 84),Z982,Z982⟩,⟨(R (R u100 Z1870 100) u104 104),Z6452,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2742,Z7825,Z2742,Z2742⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4258 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5505 u56 56),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2212,Z6818,Z2212,Z2212⟩,(R u124 Z2988 124)⟩,⟨⟨Z356,(R Z4539 u56 56),Z356,Z356⟩,⟨(R u124 Z1443 124),Z5724,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7110 u104 104),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3229⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4850 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1649 80),Z6068,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2555 113),(R Z7514 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩,⟨⟨Z1107,(R (R Z5343 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1946,Z6516,Z1946,Z1946⟩,Z2774,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4310 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,(R Z5568 u56 56),Z1329,Z1329⟩,⟨Z2241,Z6903,Z2241,Z2241⟩,(R u124 Z3030 124)⟩,⟨⟨(R u65 Z446 65),(R Z4679 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),Z5800,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z7206,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3327⟩,⟨⟨Z767,(R Z4903 u72 72),Z767,Z767⟩,⟨(R u100 Z1750 100),Z6171,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2603 113),Z7536,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨Z1146,(R (R Z5383 u20 20) u84 84),Z1146,Z1146⟩,⟨(R (R u103 Z2024 103) u104 104),Z6573,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2818,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4031 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R (R Z5417 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2136,Z6656,Z2136,Z2136⟩,(R Z2889 u104 104)⟩,⟨⟨(R Z268 u14 14),Z4422,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1362,Z5633,Z1362,Z1362⟩,⟨(R u45 Z2306 45),Z7029,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u12 Z522 12),(R Z4782 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5864 u56 56),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2499 49),Z7314,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3460⟩,⟨⟨(R Z930 u84 84),(R Z5281 u56 56),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1852 100),Z6276,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u124 Z2665 124),(R Z7660 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1215,Z5458,Z1215,Z1215⟩,⟨Z2184,Z6735,Z2184,Z2184⟩,(R Z2967 u60 60)⟩,⟨⟨(R Z324 u39 39),(R Z4499 u56 56),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1406,Z5688,Z1406,Z1406⟩,⟨(R u45 Z2330 45),Z7085,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3176⟩,⟨⟨(R u12 Z569 12),(R Z4825 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R Z7493 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3530⟩,⟨⟨(R Z986 u84 84),(R (R Z5322 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1906 109),Z6468,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2756 u56 56),Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4280 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),Z5516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z6841,Z2224,Z2224⟩,Z2999⟩,⟨⟨Z363,Z4599,Z363,Z363⟩,⟨(R u29 Z1469 29),Z5738,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z7145 u104 104),Z2382,Z2382⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4858 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z7518,Z2574,Z2574⟩,Z3589⟩,⟨⟨Z1124,(R (R Z5350 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1957,Z6536,Z1957,Z1957⟩,Z2778,Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4351,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R Z5582 u56 56),Z1341,Z1341⟩,⟨(R u12 Z2249 12),Z6946,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u124 Z3034 124)⟩,⟨⟨Z459,(R Z4695 u56 56),Z459,Z459⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5806,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2424 109),Z7210,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5206 u20 20) u84 84),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1765,Z6192,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z7541 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3644⟩,⟨⟨Z1155,(R (R Z5388 u20 20) u84 84),Z1155,Z1155⟩,⟨(R (R u103 Z2028 103) u104 104),Z6581,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2822,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3983 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1169,(R (R Z5401 u20 20) u84 84),Z1169,Z1169⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),(R Z6604 u104 104),(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,(R u103 Z2830 103)⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4379,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1348,Z5597,Z1348,Z1348⟩,⟨(R u124 Z2274 124),(R Z6951 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3045⟩,⟨⟨(R u78 Z492 78),Z4707,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1507 29),Z5816,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),(R Z7230 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5243 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1791 u39 39),Z6208,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,Z7547,Z2626,Z2626⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4047 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,Z5434,Z1194,Z1194⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z291 78),Z4451,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1381,Z5646,Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R Z7045 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z555,(R (R (R Z4788 u20 20) u72 72) u84 84),Z555,Z555⟩,⟨(R u29 Z1557 29),Z5960,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z7324 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨Z936,Z5298,Z936,Z936⟩,⟨(R u100 Z1860 100),Z6416,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2708 113),Z7734,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4239 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1231,Z5480,Z1231,Z1231⟩,⟨Z2189,Z6752,Z2189,Z2189⟩,(R u124 Z2976 124)⟩,⟨⟨(R u103 Z342 103),Z4519,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1411,(R Z5703 u56 56),Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z7090,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u12 Z580 12),(R Z4836 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1595 93),Z6036,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z7503,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3542⟩,⟨⟨(R u93 Z1076 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,Z6488,Z1930,Z1930⟩,Z2764,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4297 u20 20) u56 56) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,Z5527,Z1304,Z1304⟩,⟨Z2233,Z6863,Z2233,Z2233⟩,(R Z3021 u60 60)⟩,⟨⟨(R Z377 u16 16),Z4651,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1483 29),Z5745,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z7180 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z747 u16 16),(R Z4887 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z7526,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩,⟨⟨Z1135,(R (R Z5362 u20 20) u84 84),Z1135,Z1135⟩,⟨(R Z1972 u104 104),Z6548,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2785,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3998 u72 72),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1177,(R (R Z5406 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u109 Z2110 109),(R Z6620 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2835⟩,⟨⟨(R u65 Z221 65),Z4403,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R Z5604 u56 56),Z1354,Z1354⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6955,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u78 Z504 78),(R Z4718 u56 56),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5848 u56 56),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2492 49),Z7290,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5259,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1799 100),Z6224,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z7553,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,Z3677⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨Z1198,Z5443,Z1198,Z1198⟩,⟨Z2160,Z6713,Z2160,Z2160⟩,(R u113 Z2934 113)⟩,⟨⟨Z300,Z4466,Z300,Z300⟩,⟨Z1391,Z5654,Z1391,Z1391⟩,⟨(R u109 Z2319 109),Z7056,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z560 u76 76),(R (R (R (R Z4795 u20 20) u56 56) u72 72) u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),Z5988,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z7340,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨Z962,(R Z5308 u56 56),Z962,Z962⟩,⟨(R (R u100 Z1867 100) u104 104),Z6432,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2720 113),Z7776,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4251,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5498,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2209,Z6768,Z2209,Z2209⟩,(R u124 Z2985 124)⟩,⟨⟨(R u103 Z346 103),Z4534,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u12 Z1419 12),Z5719,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7096,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3211⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4844 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u80 Z1638 80),Z6061,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),Z7507,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3564⟩,⟨⟨Z1091,(R (R (R Z5336 u20 20) u56 56) u84 84),Z1091,Z1091⟩,⟨Z1941,(R Z6504 u104 104),Z1941,Z1941⟩,Z2771,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4307 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,Z5540,Z1321,Z1321⟩,⟨Z2238,Z6890,Z2238,Z2238⟩,(R u124 Z3026 124)⟩,⟨⟨(R u65 Z434 65),Z4671,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5796,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z7203,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3319⟩,⟨⟨(R u80 Z757 80),(R Z4897 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1735 u36 36),(R Z6140 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2590 49),Z7532,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩,⟨⟨Z1142,(R (R (R Z5369 u20 20) u56 56) u84 84),Z1142,Z1142⟩,⟨(R u103 Z2016 103),Z6560,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2815,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R (R Z5411 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u109 Z2122 109),Z6633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2879⟩,⟨⟨(R Z244 u77 77),Z4415,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1358,(R Z5621 u56 56),Z1358,Z1358⟩,⟨(R u45 Z2301 45),(R Z6974 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u12 Z516 12),(R Z4778 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1533 93),(R Z5858 u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z7311,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3433⟩,⟨⟨Z926,Z5267,Z926,Z926⟩,⟨(R u100 Z1846 100),Z6256,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u124 Z2659 124),(R Z7635 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4226,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,Z5453,Z1203,Z1203⟩,⟨Z2178,(R Z6723 u104 104),Z2178,Z2178⟩,Z2952⟩,⟨⟨Z321,Z4490,Z321,Z321⟩,⟨Z1396,(R Z5676 u56 56),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z7082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨Z564,(R (R Z4809 u56 56) u72 72),Z564,Z564⟩,⟨(R u93 Z1581 93),Z5996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z7489,Z2522,Z2522⟩,Z3506⟩,⟨⟨(R Z983 u84 84),(R (R Z5316 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1871,Z6456,Z1871,Z1871⟩,⟨Z2743,Z7835,Z2743,Z2743⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4266 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5508,Z1254,Z1254⟩,⟨Z2215,(R Z6821 u104 104),Z2215,Z2215⟩,Z2989⟩,⟨⟨Z357,Z4547,Z357,Z357⟩,⟨(R u124 Z1446 124),Z5732,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2363 109),Z7111,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3237⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4852 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1654 u128 128),(R Z6072 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2556 113),Z7515,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩,⟨⟨Z1111,(R (R Z5345 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1948,Z6520,Z1948,Z1948⟩,Z2775,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z5571,Z1330,Z1330⟩,⟨Z2242,Z6918,Z2242,Z2242⟩,(R u124 Z3031 124)⟩,⟨⟨(R u65 Z447 65),Z4686,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z5801,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R Z7207 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3333⟩,⟨⟨(R Z776 u77 77),(R (R Z5199 u20 20) u84 84),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u100 Z1752 100),Z6172,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2604 113),Z7537,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩,⟨⟨Z1148,(R (R Z5384 u20 20) u84 84),Z1148,Z1148⟩,⟨(R (R u103 Z2025 103) u104 104),Z6576,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u103 Z2819 103),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4034 u56 56) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨Z2144,Z6660,Z2144,Z2144⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨(R Z269 u14 14),Z4426,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1368,Z5636,Z1368,Z1368⟩,⟨(R u45 Z2308 45),Z7037,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z531,(R Z4783 u72 72),Z531,Z531⟩,⟨Z1553,(R Z5865 u56 56),Z1553,Z1553⟩,⟨(R u49 Z2500 49),Z7315,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3462⟩,⟨⟨(R Z931 u84 84),Z5283,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1853 100),(R Z6372 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z7665 u104 104),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4234,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5460 u56 56),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2185,Z6736,Z2185,Z2185⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z325 u39 39),Z4506,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1407,Z5691,Z1407,Z1407⟩,⟨(R u45 Z2331 45),Z7086,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨(R u12 Z573 12),(R Z4827 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1591 93),Z6012,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z7494,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩,⟨⟨Z988,(R (R (R Z5323 u20 20) u56 56) u84 84),Z988,Z988⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6472,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2757 u56 56),Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4288 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),(R Z5517 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6842,Z2225,Z2225⟩,Z3015⟩,⟨⟨Z365,Z4603,Z365,Z365⟩,⟨(R u29 Z1473 29),(R Z5739 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z7165,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4875 u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6084,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z7522,Z2575,Z2575⟩,Z3591⟩,⟨⟨Z1125,(R (R Z5351 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1967,(R Z6537 u104 104),Z1967,Z1967⟩,Z2779,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4362,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R Z5583 u56 56),Z1343,Z1343⟩,⟨(R u12 Z2255 12),Z6947,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u12 Z463 12),Z4702,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1501 29),Z5809,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z7212,Z2435,Z2435⟩,Z3352⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5207 u20 20) u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6193,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2614 113),(R Z7542 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3645⟩,⟨⟨Z1158,(R (R Z5389 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u103 Z2029 103),Z6584,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2823 103),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3986 u20 20) u72 72) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1170,(R (R Z5402 u20 20) u84 84),Z1170,Z1170⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6608 u104 104),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z2831⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4394,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1349,Z5599,Z1349,Z1349⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6952,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3051⟩,⟨⟨Z495,Z4708,Z495,Z495⟩,⟨(R u29 Z1509 29),(R Z5839 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7231,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5246,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6212,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2628,Z7548,Z2628,Z2628⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4190 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,Z5438,Z1195,Z1195⟩,⟨Z2157,Z6684,Z2157,Z2157⟩,(R u113 Z2927 113)⟩,⟨⟨Z292,(R Z4454 u56 56),Z292,Z292⟩,⟨Z1382,(R Z5648 u56 56),Z1382,Z1382⟩,⟨(R u109 Z2315 109),Z7050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨Z557,(R (R (R Z4790 u20 20) u72 72) u84 84),Z557,Z557⟩,⟨(R u29 Z1564 29),Z5964,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z7332,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R Z958 u20 20),Z5302,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1864 100),(R Z6420 u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2713 113),Z7735,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1236,Z5489,Z1236,Z1236⟩,⟨Z2197,(R Z6756 u104 104),Z2197,Z2197⟩,Z2978⟩,⟨⟨Z343,Z4526,Z343,Z343⟩,⟨Z1413,(R Z5704 u56 56),Z1413,Z1413⟩,⟨(R u109 Z2356 109),Z7091,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u12 Z581 12),(R Z4837 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z7504 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩,⟨⟨(R u93 Z1077 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6493,Z1936,Z1936⟩,Z2768,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4298 u20 20) u56 56) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨Z2235,Z6876,Z2235,Z2235⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z379 u16 16),Z4655,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5748 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z7182,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z748 u16 16),(R Z4888 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z6124,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z7527,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3616⟩,⟨⟨Z1137,(R (R Z5364 u20 20) u84 84),Z1137,Z1137⟩,⟨(R Z1973 u104 104),Z6552,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2787,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1178,(R (R Z5407 u20 20) u84 84),Z1178,Z1178⟩,⟨(R u109 Z2115 109),(R Z6624 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2867⟩,⟨⟨(R u65 Z226 65),(R Z4406 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z6956,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z509 u76 76),(R Z4719 u56 56),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1530 93),(R Z5849 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),Z7307,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3393⟩,⟨⟨Z883,Z5262,Z883,Z883⟩,⟨(R u100 Z1801 100),Z6228,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7554,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4207,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,Z5445,Z1199,Z1199⟩,⟨Z2161,Z6715,Z2161,Z2161⟩,(R u113 Z2939 113)⟩,⟨⟨Z303,Z4471,Z303,Z303⟩,⟨Z1392,(R Z5659 u56 56),Z1392,Z1392⟩,⟨(R u109 Z2320 109),Z7057,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4797 u20 20) u72 72) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1568 29),Z5989,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),(R Z7345 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩,⟨⟨Z979,(R Z5309 u56 56),Z979,Z979⟩,⟨(R u100 Z1868 100),Z6436,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2731,Z7789,Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4253 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1251 u72 72),Z5501,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2210,(R Z6771 u104 104),Z2210,Z2210⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z347 u72 72),Z4535,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u12 Z1425 12),(R Z5721 u56 56),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2360 109),Z7100,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4847 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u80 Z1640 80),Z6064,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z7512,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3566⟩,⟨⟨Z1095,(R (R Z5338 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1943,Z6508,Z1943,Z1943⟩,Z2772,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4308 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,Z5541,Z1322,Z1322⟩,⟨Z2239,(R Z6893 u104 104),Z2239,Z2239⟩,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z440 65),Z4675,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5797,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z7204,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3320⟩,⟨⟨(R u80 Z758 80),(R (R Z4899 u56 56) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1736 u36 36),Z6148,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2591 49),Z7533,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨Z1143,(R (R Z5371 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u103 Z2021 103),Z6564,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u103 Z2816 103),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1183,(R (R (R Z5413 u20 20) u56 56) u84 84),Z1183,Z1183⟩,⟨(R u109 Z2128 109),Z6636,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z247,Z4418,Z247,Z247⟩,⟨Z1359,Z5623,Z1359,Z1359⟩,⟨(R u45 Z2302 45),Z6975,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u12 Z518 12),(R Z4779 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5859 u56 56),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2497 49),(R Z7312 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3434⟩,⟨⟨Z927,Z5278,Z927,Z927⟩,⟨(R u100 Z1847 100),Z6260,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2660 100),Z7636,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4227,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1204,Z5455,Z1204,Z1204⟩,⟨Z2182,Z6724,Z2182,Z2182⟩,Z2953⟩,⟨⟨(R Z322 u39 39),Z4494,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1400,Z5678,Z1400,Z1400⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7083,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u12 Z567 12),(R Z4812 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1582 93),(R Z6000 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z7491,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3527⟩,⟨⟨(R Z984 u84 84),(R (R Z5318 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6460,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,Z7844,Z2754,Z2754⟩,Z3741⟩⟩,⟨⟨⟨Z88,(R (R Z4270 u20 20) u84 84),Z88,Z88⟩,⟨(R u29 Z1255 29),Z5510,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,Z6822,Z2217,Z2217⟩,Z2991⟩,⟨⟨Z359,Z4551,Z359,Z359⟩,⟨(R u124 Z1452 124),(R Z5734 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7116,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4855 u56 56) u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6073,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z7516,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩,⟨⟨Z1116,(R (R Z5347 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1949,Z6524,Z1949,Z1949⟩,Z2776,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,Z5572,Z1335,Z1335⟩,⟨Z2243,Z6920,Z2243,Z2243⟩,(R u124 Z3032 124)⟩,⟨⟨(R u65 Z452 65),Z4687,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1495 93),Z5802,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7208,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3335⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5203 u20 20) u84 84),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1755,Z6184,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z7539 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩,⟨⟨Z1149,(R (R Z5385 u20 20) u84 84),Z1149,Z1149⟩,⟨(R (R u103 Z2026 103) u104 104),Z6577,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2820,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4042 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,(R Z5427 u56 56),Z1190,Z1190⟩,⟨Z2150,Z6664,Z2150,Z2150⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨(R u78 Z281 78),Z4427,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1369,Z5638,Z1369,Z1369⟩,⟨(R u45 Z2310 45),Z7039,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z550,(R (R (R Z4784 u20 20) u72 72) u84 84),Z550,Z550⟩,⟨(R u29 Z1554 29),(R Z5871 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z7316,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3463⟩,⟨⟨(R Z932 u84 84),Z5284,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1854 100),Z6404,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z7680,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4235,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5462,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2186,Z6737,Z2186,Z2186⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z326 u39 39),Z4507,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1408,Z5693,Z1408,Z1408⟩,⟨(R u45 Z2332 45),(R Z7087 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3201⟩,⟨⟨(R u12 Z574 12),(R Z4829 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1592 93),Z6016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z7495,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3533⟩,⟨⟨Z1042,(R (R Z5325 u20 20) u84 84),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6476,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2760 u56 56),Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4292 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),Z5519,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,Z6849,Z2229,Z2229⟩,Z3018⟩,⟨⟨Z366,(R Z4608 u56 56),Z366,Z366⟩,⟨(R u29 Z1474 29),Z5741,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z7174,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3263⟩,⟨⟨Z724,(R Z4883 u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7523 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3595⟩,⟨⟨Z1131,(R (R Z5358 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1968,(R Z6540 u104 104),Z1968,Z1968⟩,Z2780,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4366,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,Z5589,Z1344,Z1344⟩,⟨(R (R Z2263 u36 36) u60 60),Z6948,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,Z3038⟩,⟨⟨(R u12 Z474 12),Z4703,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1502 29),Z5810,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 Z2447 64),Z7213,(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5221,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6196,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2615 113),(R Z7543 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3647⟩,⟨⟨Z1160,(R (R Z5397 u20 20) u84 84),Z1160,Z1160⟩,⟨Z2045,Z6588,Z2045,Z2045⟩,(R u103 Z2827 103),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24662 ok24662)
