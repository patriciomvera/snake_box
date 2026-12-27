import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s25654 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 7896125283639350624284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 747682759690207244) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 7231862344203410636812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624270987) (lf 11544059948) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 14362001480) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 1130534358420930582) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 6493929535256949604372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670533) (lf 864791194952532022) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 7822338316140471222316) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 138001863508036) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 127554489745446) (lf 1007723) (lf 1007723))) (node (node (lf 12148121765) (lf 95662343831568) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047669808) (lf 9372026953419035902006) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 9002686722688942260232) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 134153707094086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 91277957880799342247591950) (lf 138550008840236) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 990906280989769868) (lf 675618011243266062) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144045712696983726) (lf 7674674273965792755724) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 14228414548) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 15033172046) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 16845668388) (lf 7986667591) (lf 7986667591)) (node (lf 69826975162423) (lf 8560226080294565445652) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963870385950048390) (lf 136350381572168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 8855256906177794457646) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 13288128539) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 9002902917461288992816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503581351) (lf 1116992771199516688) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 1135024762163740744) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 9002839845076273135624) (lf 7449927719) (lf 7449927719)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688749) (lf 112162266251316) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 1130534357884059662) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506789224625) (lf 6789068429939049660430) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11678113926) (lf 783720904101576748) (lf 11678113926) (lf 11678113926)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (node (lf 712789) (lf 1130504673351368752) (lf 712789) (lf 712789)) (node (lf 140204310323383) (lf 101165136543766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 221203) (lf 954848888546885648) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 9371954891426951331886) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 138004682096748) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 891813888537444408) (lf 3482023) (lf 3482023))) (node (node (lf 15637815461) (lf 131948912164880) (lf 15637815461) (lf 15637815461)) (node (lf 98531217785703672605851654) (lf 9150666041026793046100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 114358336749576) (lf 66528037642343) (lf 66528037642343)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 4832387088) (lf 13355786375) (lf 13355786375)) (node (lf 12953460909) (lf 131953610063926) (lf 12953460909) (lf 12953460909)) (node (lf 15034097868) (lf 1071941933398343700) (lf 15034097868) (lf 15034097868)) (node (lf 66528306159669) (lf 7305739393590442262542) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10035389090457605734408) (lf 107214061240366) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3825655861) (lf 9371729710346070769708) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1130511270958104632) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 107763145932836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1573020) (lf 17046683664) (lf 1573020) (lf 1573020)) (node (lf 4362592303) (lf 8265105214304626065460) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 8781280757807751200776) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 1044942872938086468) (lf 3522833) (lf 3522833))) (node (node (lf 3154468875) (lf 116558702215196) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 747682759421771784) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465828) (lf 639588120148426764) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 9298113862040845713436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 1130511268005314572) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 90169349013516) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 24740152582149) (lf 12080930868) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325255864341) (lf 16912449608) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 16845553686) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 9002758786880050085908) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954848892909928580) (lf 1116992774085738550) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120780468) (lf 8855392013067104190508) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1663131) (lf 1130538759554515012) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 7231952435987167510576) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 1116988373152940048) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559217) (lf 9150666030031676768320) (lf 12953559217) (lf 12953559217)) (node (lf 15638241445) (lf 738665112927502344) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 13959528528) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 11677532206) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 747682759824424974) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946225) (lf 8560172032700990390284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 15033172003) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 17046683726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 882796796832153638) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538391) (lf 127553281785876) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3825393685) (lf 139648916504654) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 918829986596061230) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 1130534362313244752) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388959) (lf 8781587024572645507120) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8486322024707295297670) (lf 1080969471201902608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 9298113888429124780108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605713) (lf 123157382692916) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434513) (lf 10403037198) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367650955440) (lf 7674521152677973508110) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 44531361898509) (lf 94562832187427) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669463) (lf 136355548954736) (lf 135802102669463) (lf 135802102669463)) (node (lf 991319) (lf 1130517867491098672) (lf 991319) (lf 991319)) (node (lf 9372063017957968363702) (lf 9076734915458884042774) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1286173) (lf 12080021520) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 9372062977818008420398) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1130537662861443182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 127555697705016) (lf 3178761) (lf 3178761))) (node (node (lf 12416589961) (lf 1117009263874179088) (lf 12416589961) (lf 12416589961)) (node (lf 117661100425350) (lf 9298240000213807661152) (lf 117661100425350) (lf 117661100425350)) (node (lf 13282196226605860044900) (lf 9127690248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 123156241842192) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564880044) (lf 112163071557696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430988) (lf 10403086356) (lf 131956429430988) (lf 131956429430988)) (node (lf 66528306044981) (lf 8560172033800502018062) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 7896017206044386557996) (lf 8120639543) (lf 8120639543)) (node (lf 778267) (lf 138001058201656) (lf 778267) (lf 778267)) (node (lf 136905775554745) (lf 127554355527716) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 303139) (lf 864785690750451728) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 7896071254737473241142) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 6789041405042750504968) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 130855037943876) (lf 3440925) (lf 3440925))) (node (node (lf 15772000427) (lf 139648446742556) (lf 15772000427) (lf 15772000427)) (node (lf 7047028805) (lf 936833943771676680) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 6493920523659648335884) (lf 16040943787) (lf 16040943787)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 11543314476) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1044920335097200652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 91268860657676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217707533) (lf 12885450816) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 117661435084876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 1130504672546062372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 8781442893991406600212) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1237015) (lf 963875884313002048) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 9150666019036560490540) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1130517868967493702) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 7305793455477668479024) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 30239724199943) (lf 98960878764048) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 112155421147208) (lf 581699) (lf 581699)) (node (lf 1099005867796758692) (lf 91268592222216) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506477) (lf 1099005860212736104) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 117659421818926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 882790748645785614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 8560181039900245147660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43431850270731) (lf 16107462768) (lf 43431850270731) (lf 43431850270731)) (node (lf 31339772698647) (lf 136353669906516) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1130531060959739942) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672183) (lf 6789194535126662774806) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 466967) (lf 1117024659922944112) (lf 466967) (lf 466967)) (node (lf 2056347) (lf 1144009971320029230) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 16846028880) (lf 16980353181) (lf 16980353181)) (node (lf 1148555359906676926) (lf 130853695766576) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416589991) (lf 116553870278672) (lf 12416589991) (lf 12416589991)) (node (lf 1026937276964839618) (lf 1080981565829988430) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577847527) (lf 7674737322161552801800) (lf 16577847527) (lf 16577847527)) (lf 3440955))) (node (node (node (lf 2617368583) (lf 548880) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161333678124) (lf 139650057355316) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192781) (lf 1130493676355878932) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 91268994875406) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 94568939372588) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968320663) (lf 139654620758136) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120868937) (lf 1071953478740197424) (lf 8120868937) (lf 8120868937)) (node (lf 9372058511608756486326) (lf 134150485868566) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606860) (lf 13690830864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 9150404814656219037748) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 16846340214) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 828759099600830600) (lf 1135043453861691408) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4899528773) (lf 698134917183275016) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860028488) (lf 5534662810227242549260) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342661))) (node (node (node (lf 1140924421) (lf 139648916504592) (lf 1140924421) (lf 1140924421)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1130494776001740822) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028083) (lf 108861181181966) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946329107) (lf 1144009973803499566) (lf 1946329107) (lf 1946329107)) (node (lf 8120705081) (lf 864785691287486508) (lf 8120705081) (lf 8120705081)) (node (lf 1810643) (lf 12348489755) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933496) (lf 7305703377987562766374) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 954857684640038928) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 963870381587365942) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 8559928836122088685576) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 9002947965552190685254) (lf 3178789) (lf 3178789))) (node (node (lf 1417261) (lf 8855220867485170778140) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 1071941932593037320) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930605) (lf 7674512144379207122956) (lf 68727060930605) (lf 68727060930605)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 117659287601196) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510062301381) (lf 1130534357749841932) (lf 121510062301381) (lf 121510062301381)) (node (lf 9372026984762366017710) (lf 792710507479302156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81000834017453136196747268) (lf 13691543628) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103916265447573) (lf 138552156323916) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1044925283906158628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511255) (lf 8560117993903508357140) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145159) (lf 1135012670153392192) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 8264952088618760306734) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 138001997725766) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 7674737344151785357360) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10847144907794593103878) (lf 1135006070465789968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 123151745400904) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 7674638242969750470664) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 15972810860) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 1044920335231418382) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 114358605185036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95667109314694) (lf 16912769148) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 131955757547606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 1130537658029604902) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421719) (lf 7231952421693516349462) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 466953) (lf 1144052854756982908) (lf 466953) (lf 466953)) (node (lf 4362575901) (lf 8855401021365870575662) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 1130538761970434152) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 882806689282687032) (lf 3293443) (lf 3293443))) (node (node (lf 15637880999) (lf 138546787188752) (lf 15637880999) (lf 15637880999)) (node (lf 8412670172895966150788) (lf 1135039055815114830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 98966985670672) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849709) (lf 12214452278) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 882790749048438804) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 7674638246268285353998) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035244958226898321416) (lf 1135001675037114412) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653869361651826838) (lf 7527055302971760164908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794697) (lf 11811553307) (lf 794697) (lf 794697)) (node (lf 8121147497) (lf 9002803831672416895012) (lf 8121147497) (lf 8121147497))) (node (node (lf 12684861581) (lf 15033171984) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 963869282075738164) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 108864805060676) (lf 3375377) (lf 3375377))) (node (node (lf 1044936280432230536) (lf 95667980976156) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874311) (lf 1130481580922486792) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 7231763265011608305676) (lf 136905372803301) (lf 136905372803301)) (lf 3342663))) (node (node (node (lf 9195012228) (lf 878296495806578716) (lf 9195012228) (lf 9195012228)) (node (lf 16308953267) (lf 139650862661696) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1130511268676403222) (lf 16309182611) (lf 16309182611)) (node (lf 134706483601589) (lf 127552879132686) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801187861) (lf 954862087988478004) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 918828887084433452) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 1130512371275055172) (lf 1827027) (lf 1827027)) (node (lf 136905574121656) (lf 107763280150566) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10773348927599370608674) (lf 1144008871808172048) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 9150548930943806783542) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 666607518889443336) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 127556637229126) (lf 3309861) (lf 3309861))) (node (node (lf 26941055082509) (lf 9297969746852769595420) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 698136016963354636) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 7305586270103599759372) (lf 1957999) (lf 1957999)) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 1080949679992717340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 792718755963994124) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 7305649320498383061004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7453250302387237781643) (lf 13087637548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 15033172040) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704818709) (lf 1130537656955863062) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205941) (lf 6789077440436839301140) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136348821) (lf 100066497462326) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184565) (lf 7896125292435443646508) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 1071964473856475204) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 11140956198) (lf 2072827) (lf 2072827))) (node (node (lf 11611185285) (lf 95662746484752) (lf 11611185285) (lf 11611185285)) (node (lf 1441187618913452080) (lf 1080969471201968192) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 82472499068936) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 135253218738246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169870) (lf 139649520484396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990904631520952460) (lf 698140415144149006) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 101164465455116) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 16107044942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 792724804284579878) (lf 5839052823) (lf 5839052823)) (node (lf 69826975031351) (lf 9002947938064399990804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117659959222406) (lf 139648916504648) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564843) (lf 864786790799114286) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 13288824902) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 108863462883376) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282290311) (lf 1135007169977434128) (lf 12282290311) (lf 12282290311)) (node (lf 55531042086981) (lf 1144031961552699464) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 101164197019656) (lf 7986798663) (lf 7986798663)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622097) (lf 12080234548) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523123217) (lf 1130537656418992142) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507124957392) (lf 6493929531958414721038) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 95667109314694) (lf 878297596391964716) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505339063) (lf 136354475212896) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510272585) (lf 882802294390292528) (lf 6510272585) (lf 6510272585)) (node (lf 140204310192311) (lf 107762206408726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286299) (lf 1134992876326060048) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 9150666020136072118318) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 138005084799084) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 9076689898154307928120) (lf 3514795) (lf 3514795))) (node (node (lf 12416491657) (lf 136347495546896) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 9298276022413756923988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 1044909887589253128) (lf 62129454243913) (lf 62129454243913)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 13086818320) (lf 10134610055) (lf 10134610055)) (node (lf 16174686381) (lf 136351656640566) (lf 16174686381) (lf 16174686381)) (node (lf 16107839692) (lf 1130534358286712852) (lf 16107839692) (lf 16107839692)) (node (lf 68727329415253) (lf 9076626824669780443150) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659219) (lf 918841538044854318) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 7084360466799689891884) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 891813891691561016) (lf 1007709) (lf 1007709)) (node (lf 8121131065) (lf 891802893421166628) (lf 8121131065) (lf 8121131065))) (node (node (lf 1835164) (lf 783720896249823248) (lf 1835164) (lf 1835164)) (node (lf 8523358271) (lf 9150593965840568942644) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 76974940848136) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 127556503011396) (lf 3424537) (lf 3424537))) (node (node (lf 90068884478223274941366282) (lf 117658213859356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416069) (lf 792718755695558664) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 8781289767206029213708) (lf 7449976939) (lf 7449976939)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 846773498580123788) (lf 9298275991627431346204) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 7231871351402665394188) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42332338626565) (lf 12080144436) (lf 42332338626565) (lf 42332338626565)) (node (lf 64324987297813) (lf 17046683720) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 747687708499165220) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 6789194534027151147028) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087519248530) (lf 1135007172595253302) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516157) (lf 8855401020266358947884) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 13153894427) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 7305739412282139934768) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 1135002771930857488) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 9298239982621621616704) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 130855843250256) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3277175) (lf 4630618117) (lf 4630618117)) (node (lf 105015105872015) (lf 112161863598126) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 792718756098211854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 882782500026875916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828892453707914) (lf 15033720928) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 117661971955796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1130511269750145062) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538359) (lf 9076897043945958047764) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 188437) (lf 1117009266760155220) (lf 188437) (lf 188437)) (node (lf 2056371) (lf 95662746697774) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 1130537660848177232) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443678942) (lf 114361021104176) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416508069) (lf 1116998268757737488) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 8855446073854818779212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 882780301003620360) (lf 16577798375) (lf 16577798375)) (lf 3277113))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446957) (lf 131953475846196) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 16845488142) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506722107568) (lf 82472901722126) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 26939175854089) (lf 94568939323436) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 138554572243056) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256201) (lf 1130531061630828592) (lf 6510256201) (lf 6510256201)) (node (lf 9372063017957968232630) (lf 114359276273686) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10478020865789331144716) (lf 12214255632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 9372080992216517935150) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1130538762373087342) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 12348915768) (lf 3211529) (lf 3211529))) (node (node (lf 15637881009) (lf 1135023662652096528) (lf 15637881009) (lf 15637881009)) (node (lf 126457193447558) (lf 9372063014101892137072) (lf 126457193447558) (lf 126457193447558)) (node (lf 13282160193960349040712) (lf 130851011411976) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 131952334995472) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 12885540928) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 16845537300) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 107761669537806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 1116988376039227438) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 8855247897879028072492) (lf 4362543157) (lf 4362543157)) (node (lf 614427) (lf 1130534360702631992) (lf 614427) (lf 614427)) (node (lf 136905775456441) (lf 11006738468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 319523) (lf 94562832187408) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 9150449851752004452406) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 7231763262812585050120) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 134153572876356) (lf 3473693) (lf 3473693))) (node (node (lf 11745452171) (lf 774704902646890524) (lf 11745452171) (lf 11745452171)) (node (lf 4899512329) (lf 1044920334828765192) (lf 4899512329) (lf 4899512329)) (node (lf 1126030764498567338) (lf 6789068428839538032652) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 112161729380396) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 1130531059214909452) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 6789194529629104635916) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 1335368) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 882795697320525860) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 96766955749396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691175943) (lf 1008911880586788928) (lf 3691175943) (lf 3691175943)) (node (lf 417835) (lf 9298239971626505338924) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1044943975603830854) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 8560172052492199690288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 56628540203047) (lf 918833285130780688) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 954875276826345544) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 6789194527430081380360) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 15570141288) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 8781442908838841073806) (lf 123156980039726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 1130511268139532302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 891789699281633292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 25839664226311) (lf 16107044931) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424767508519) (lf 138552693194836) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 91269867864102) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440087) (lf 7305703369191469744150) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3825377289) (lf 1135039058432458864) (lf 3825377289) (lf 3825377289)) (node (lf 9224227824150015983770) (lf 963865983540903982) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 127553751580776) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 134152230699056) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11879637129) (lf 123151745351696) (lf 11879637129) (lf 11879637129)) (node (lf 954875284410613892) (lf 1144031961552699470) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047)) (lf 3473723))) (node (node (node (lf 4764852231) (lf 94568939094032) (lf 4764852231) (lf 4764852231)) (node (lf 11216124826914795126800) (lf 105565330604086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395921) (lf 747682760227078164) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 6789194530728616263694) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 94563235029036) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 139654889193596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696393) (lf 1130534360165761072) (lf 696393) (lf 696393)) (node (lf 2039929) (lf 135249997512726) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 638992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 9150449850652492824628) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 5239505895649074839560) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 8560181070686570725444) (lf 3195149) (lf 3195149))) (node (node (lf 1044936280432230564) (lf 1144050653250650128) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259987013) (lf 1130480481410842632) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 6051171644292049518604) (lf 136905372803303) (lf 136905372803303)) (lf 3162439))) (node (node (node (lf 40133315338245) (lf 10940022812) (lf 40133315338245) (lf 40133315338245)) (node (lf 12148170899) (lf 131954281152576) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 792718756635082774) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320661) (lf 8560226076996030562318) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3557007381) (lf 819754099167117364) (lf 3557007381) (lf 3557007381)) (node (lf 11511308769138242404404) (lf 8855301941074556616748) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810635) (lf 12349300792) (lf 1810635) (lf 1810635)) (node (lf 136905708437688) (lf 96768163708966) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400995) (lf 1080958476085461008) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 1144014369366540342) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 78074452492296) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 9076734941847163109446) (lf 3195173) (lf 3195173))) (node (node (lf 26941055131685) (lf 7527082315773431414812) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 9127026696) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 81373255860236) (lf 62129722466349) (lf 62129722466349)) (lf 3539291)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 123156845821996) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 10403020812) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 9002803818478277361676) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293049483) (lf 13690830915) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 139651667968076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653250196) (lf 90170356236324) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69827109511223) (lf 101165002326036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100065692762246) (lf 1144019869408149568) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548459) (lf 819750794525327406) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1130534361642156102) (lf 6241755165) (lf 6241755165)) (node (lf 139104999932092) (lf 8560181059691454447664) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10847144912192639614982) (lf 864791188308672528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 139646433083464) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 16375513196) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 139649654702126) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 1130531059349127182) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488242360368) (lf 127552744914956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9597698182) (lf 16912449603) (lf 9597698182) (lf 9597698182)) (node (lf 93696104730989123407855638) (lf 136353804124246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 1130538757541249062) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 7305739397988488773654) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261038683465875464) (lf 10469212176) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389140541) (lf 9371909855430677545006) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 15570526312) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 8781532985775163473976) (lf 3326211) (lf 3326211))) (node (node (lf 15637733513) (lf 954875276826345488) (lf 15637733513) (lf 15637733513)) (node (lf 1630279) (lf 1144050653250650190) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 100066497314832) (lf 9597689991) (lf 9597689991)) (node (lf 12953460911) (lf 116560447045686) (lf 12953460911) (lf 12953460911)) (node (lf 62127843385361) (lf 891797948303196180) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 8781442890692871716878) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 819750800632234030) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 7895990184446622285868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991329) (lf 11812429872) (lf 991329) (lf 991329)) (node (lf 66528440295481) (lf 96768029491236) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832345229) (lf 16107044880) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 1008905279020531764) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 7305541231908302716936) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 8560226106682844512324) (lf 3408145) (lf 3408145))) (node (node (lf 1044936280432214152) (lf 10469572636) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120453641) (lf 698139315229851656) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145189) (lf 7305550241306580729868) (lf 16175145189) (lf 16175145189)) (lf 3457353))) (node (node (node (lf 1006739467) (lf 878297595318222876) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 13690830920) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 891797948437413910) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 9530343438) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626131) (lf 1080962877555081268) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 94563235069996) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 936856485035114564) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 108862791794726) (lf 1024123) (lf 1024123))) (node (node (lf 10773348923200854310916) (lf 810743593928343568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568176) (lf 9150593966940080570422) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1098987168515063878) (lf 3326245) (lf 3326245))) (node (node (lf 59926672416805) (lf 8855301932278463594524) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 698139315498287116) (lf 7181279307) (lf 7181279307)) (node (lf 62129856897071) (lf 7674521151578461880332) (lf 62129856897071) (lf 62129856897071)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 8855392004271011168284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 828747552983023628) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291535) (lf 738667311950757900) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 16107044936) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1130538756467507222) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 9002686729286012026900) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283269) (lf 1008906383028650038) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 8265060173910305767468) (lf 16711622837) (lf 16711622837)) (node (lf 1728667) (lf 1130534361507938372) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 130853024677926) (lf 2089211) (lf 2089211))) (node (node (lf 15369347237) (lf 1008901980485435408) (lf 15369347237) (lf 15369347237)) (node (lf 12953575609) (lf 9150548936441364922432) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 7231862342004387381256) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 1044949470007853136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 990906280989720716) (lf 1130485979371716622) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856946281) (lf 7305793435686459179020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774704907278172292) (lf 14362632278) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 16643981390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 1130500274633703462) (lf 7986667543) (lf 7986667543)) (node (lf 113038991888536552793096246) (lf 114359142055956) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 963870385950048390) (lf 1117004868713644108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 8855301942174068244526) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 16845946950) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902398014) (lf 8560226095687728234544) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100617059360903) (lf 1144014369366392848) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 1080987063388209224) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 7305793433487435923464) (lf 7986798631) (lf 7986798631)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 116560312827956) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 1130538755930636302) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957360) (lf 6789077437138304417806) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 9346855575561) (lf 810742501865848876) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (node (lf 794711) (lf 891809493645049904) (lf 794711) (lf 794711)) (node (lf 135805189939383) (lf 7674737329858134196246) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 11543085072) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 9298239972726016966702) (lf 8389107757) (lf 8389107757)) (node (lf 139653010940118) (lf 1269868) (lf 139653010940118) (lf 139653010940118)) (node (lf 3547567) (lf 108863999754296) (lf 3547567) (lf 3547567))) (node (node (lf 15637880997) (lf 138546787237904) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821735768159698950) (lf 9150666042126304673878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 127552476479496) (lf 66528037642313) (lf 66528037642313)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 112163272884240) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607917) (lf 139650191573046) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430988) (lf 1130537656821645332) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727597867093) (lf 101164599672846) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 95662746656814) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 810742495758942252) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 1130512370469748792) (lf 761883) (lf 761883)) (node (lf 8121032761) (lf 108862657576996) (lf 8121032761) (lf 8121032761))) (node (node (lf 1835200) (lf 810742494416699408) (lf 1835200) (lf 1835200)) (node (lf 4228309039) (lf 9298167918430513791028) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 6051171642093026263048) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1098986069003436100) (lf 3375389) (lf 3375389))) (node (node (lf 11745468587) (lf 131951865233436) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 882790748243132424) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261412394) (lf 78074720927756) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539277)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 95669054717996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 1130512367516958732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735783) (lf 7305658327697637818380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 24740957921293) (lf 12215148598) (lf 24740957921293) (lf 24740957921293)) (node (lf 93089501971846011145191444) (lf 13690847308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 792723704772952100) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 8560081965106489327636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087049461892) (lf 1144014371850010678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499763) (lf 8855446056262632734764) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 13154607172) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347516) (lf 9076626843361478115376) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113556504708) (lf 1144009971319816208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 9372062987713613070400) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 747672312182259720) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 134154378182736) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3342711) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 11677581358) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1130500273023090702) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 107761535320076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424645268) (lf 123159530176596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672231) (lf 90170020102166) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3825393673) (lf 1135023665269669972) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 1080959575597318190) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 1130538760359821392) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678910) (lf 127555160834096) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11208532105) (lf 112155286896656) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 9298167931624653324364) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 9002893888271801679880) (lf 15638257863) (lf 15638257863)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672337) (lf 136351522422836) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 698140415546802196) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986913395) (lf 7231862345302922264590) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898505) (lf 918828892922937388) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 139654083887216) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120967253) (lf 96767426002992) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 1044917584170647574) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164980977407000588) (lf 12885426192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 7084369478396991160372) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 16846274670) (lf 15101305041) (lf 15101305041)) (node (lf 3227913) (lf 130854232637496) (lf 3227913) (lf 3227913))) (node (node (lf 15637815433) (lf 1144030862041055248) (lf 15637815433) (lf 15637815433)) (node (lf 1035945575395639430) (lf 9372081028500401651824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004680) (lf 134149546344456) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 136350381572112) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 7674737325460087685134) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 1135002774548742190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 9297969755648862617644) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 1130537659237564472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238713) (lf 130852890460196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 352291) (lf 918828887084204048) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 9371810780636921724982) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 7305550239107557474312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 135253084520516) (lf 3490077) (lf 3490077))) (node (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 85221278842888) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 7231790286609372577804) (lf 68727060930667) (lf 68727060930667)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 11543363628) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 85221547278348) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 7305703363693911605260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 80999653353768227677749252) (lf 589891) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 131955086458956) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 891802896575283236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 7231952420594004721684) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838921751) (lf 1080969474624847936) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 6715425586424339398702) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 1130531063107223622) (lf 8389369941) (lf 8389369941)) (node (lf 139105000128732) (lf 8781532981377116962864) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10846928735012479320070) (lf 954862082686615568) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 1080976068271767624) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 7231916385199915925512) (lf 7449944167) (lf 7449944167)) (node (lf 3408175) (lf 130857453863016) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 131953073193006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 891797947900542990) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 108861046964236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43431850270727) (lf 16644333688) (lf 43431850270727) (lf 43431850270727)) (node (lf 65424633258023) (lf 139652204838996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 137999850242086) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775440055) (lf 9076590800270807924758) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 172041) (lf 1144046257687216240) (lf 172041) (lf 172041)) (node (lf 4362575925) (lf 1008901980485697582) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 138004279427176) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 7305793459875714990136) (lf 3162371) (lf 3162371))) (node (node (lf 15637815463) (lf 131948912115728) (lf 15637815463) (lf 15637815463)) (node (lf 1026932878448541828) (lf 1080987063388209230) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 891787500258377736) (lf 16040911015) (lf 16040911015)) (lf 3506491))) (node (node (node (lf 2617434119) (lf 107213926793232) (lf 2617434119) (lf 2617434119)) (node (lf 11879702701) (lf 12214403126) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418129) (lf 1130500273425743892) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 7231916388498450808846) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398541) (lf 963864889196724268) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 7084333445201925619756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991317) (lf 1130537658700693552) (lf 991317) (lf 991317)) (node (lf 66528440393833) (lf 91270471270436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312397) (lf 14227767312) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 918833285130944564) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 5460866824533992112136) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 891820485607211076) (lf 3244301) (lf 3244301))) (node (node (lf 1044931881714614408) (lf 1144052852273938448) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 40136939708425) (lf 639585915689353224) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145191) (lf 6124958620587021942796) (lf 16175145191) (lf 16175145191)) (lf 3211591))) (node (node (node (lf 4899086345) (lf 10469531676) (lf 4899086345) (lf 4899086345)) (node (lf 16308936883) (lf 136352327729216) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130500273559961622) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 8781587005880947834894) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704491029) (lf 864790095440904244) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719541) (lf 9150449846254446313516) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 16845832248) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 7231952430489609371686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1466531) (lf 1116987273641295888) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1080963973643878454) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 5534689829625983565832) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 114362497499206) (lf 3227941) (lf 3227941))) (node (node (lf 24741897609229) (lf 7822230220953321111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 10402988040) (lf 7047028745) (lf 7047028745)) (node (lf 68726792233005) (lf 6493929530858903093260) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 131952938975276) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769924) (lf 16845471756) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1144046262788374702) (lf 9076590794773249785868) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 95118293049477) (lf 1335374) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 14227767374) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1130537657895387172) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 107762072190996) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117657878806662) (lf 5235081283) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548443) (lf 7896026214343152943150) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1130537660177088582) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054572732) (lf 891809490490933296) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12282355879) (lf 918834384642424848) (lf 12282355879) (lf 12282355879)) (node (lf 1728707) (lf 963886874261880904) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 96766150443016) (lf 7986864231) (lf 7986864231)) (node (lf 3211569) (lf 16509747308) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 105565196386356) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523155985) (lf 85221681496078) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074449) (lf 9396125708) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 11141341222) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805995245751) (lf 8560117995003019984918) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 810733698323546128) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8855446057362144362542) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 16846225512) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 107764488110136) (lf 3350935) (lf 3350935))) (node (node (lf 12416589989) (lf 1080976068271767568) (lf 12416589989) (lf 12416589989)) (node (lf 47834058006599) (lf 1144052852273938510) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 936823496532164616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 105564055535632) (lf 10134560903) (lf 10134560903)) (node (lf 16174686383) (lf 117659958689846) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192721) (lf 1130512368053829652) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 96766553096206) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750796) (lf 864786796906020910) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515577) (lf 8855220876281263800364) (lf 1515577) (lf 1515577)) (node (lf 991305) (lf 16845766704) (lf 991305) (lf 991305)) (node (lf 8121147449) (lf 101166076067876) (lf 8121147449) (lf 8121147449))) (node (node (lf 8117414155484147122316) (lf 16643981328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 7822338320538517733428) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 7674476113383164837896) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 9002947964452679057476) (lf 3457297) (lf 3457297))) (node (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 698140414741495816) (lf 7047028807) (lf 7047028807)) (node (lf 16712016101) (lf 7674485122781442850828) (lf 16712016101) (lf 16712016101)) (lf 3375437))) (node (node (node (lf 9597722763) (lf 864780749122306076) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 639048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 130851414065166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 1116991674574110772) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 1080958476085690412) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 1044942876092203076) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 114360350015526) (lf 1040507) (lf 1040507))) (node (node (lf 10773348927598900822020) (lf 819750793317302288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 9371954895824997842998) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 6789077433839769534472) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 13288439878) (lf 3162407) (lf 3162407))) (node (node (lf 59926672416781) (lf 918820090991411228) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 698140415009931276) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574799) (lf 82472767504396) (lf 69826572574799) (lf 69826572574799)) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 846773498580123812) (lf 9150539909450900865052) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 9002749775282748817420) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 24740152582155) (lf 11677491246) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325255864357) (lf 16643981384) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 10403102742) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 82473304375316) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810733704834072708) (lf 1080963977066709046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711688377) (lf 1080958476085739564) (lf 16711688377) (lf 16711688377)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 134151559610406) (lf 2056435) (lf 2056435))) (node (node (lf 12148056197) (lf 1080959575597105168) (lf 12148056197) (lf 12148056197)) (node (lf 12953575601) (lf 9371909865326282195008) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 7305649318299359805448) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 127557308317776) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221903) (lf 105564793733166) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 738675560569667598) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946257) (lf 7674728317161321299980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918820095354028164) (lf 14362001475) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759956) (lf 16912449614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1130504672680280102) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 1044916484659019796) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675913) (lf 1144026466477916236) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 9150449847353957941294) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 1044949473161969744) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 936845486764720176) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875364007) (lf 105557948629008) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 1008918473160114252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 62125695688721) (lf 117659824472116) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412305) (lf 9529679886) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124760752) (lf 7305586271203111387150) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 26939175854093) (lf 864785697394393132) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 712777) (lf 1130512369932877872) (lf 712777) (lf 712777)) (node (lf 9372063017957968363734) (lf 108861718052886) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269899) (lf 11677319184) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 9298276001523035996206) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 2056300) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 114361557975096) (lf 3383707) (lf 3383707))) (node (node (lf 15637717129) (lf 139646433083408) (lf 15637717129) (lf 15637717129)) (node (lf 126458200121538) (lf 9372026971011221946454) (lf 126458200121538) (lf 126458200121538)) (node (lf 108807751488355205487820872) (lf 1098953083654602760) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 5235040272) (lf 13355835527) (lf 13355835527)) (node (lf 16174817457) (lf 12885491776) (lf 16174817457) (lf 16174817457)) (node (lf 16107962577) (lf 1130538756333289492) (lf 16107962577) (lf 16107962577)) (node (lf 68727597867061) (lf 7305793436785970806798) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 963865988708352046) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 7527082324569524437036) (lf 66524816023607) (lf 66524816023607)) (node (lf 778315) (lf 1130531062167699512) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 114360215797796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15033958556) (lf 819749693805658128) (lf 15033958556) (lf 15033958556)) (node (lf 8523341879) (lf 9372080995515052818484) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 6493893499862860808200) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 13154222148) (lf 3391773) (lf 3391773))) (node (node (lf 11611234443) (lf 136349911810076) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 891797947497889800) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 105564659515436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344237589254090412032012) (lf 936833944040112140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192058031) (lf 747674511205515276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593337380) (lf 116561923440716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 828752501791981604) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 792714905525813268) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954862087519248516) (lf 954868685058244672) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516147) (lf 9298167914032467279916) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 16845930564) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 101166881374256) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 819754091852234768) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9372081002112122585152) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 9002758780282980319240) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 135253889826896) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 116559910174766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 1130504671069667342) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722695729) (lf 7674737324360576057356) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1130512369261789222) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 91269531746326) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 188425) (lf 1117010366271782998) (lf 188425) (lf 188425)) (node (lf 2056363) (lf 1135002771931070510) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 13959913552) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443547838) (lf 11812044848) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15637733541) (lf 5235081232) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 1080980466318344270) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 1335312) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446929) (lf 138550545711156) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388905489) (lf 738675560972320788) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 6789149494732342476814) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398543) (lf 918841537910636588) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802505322647) (lf 138555109113976) (lf 135802505322647) (lf 135802505322647)) (node (lf 794709) (lf 138000521330736) (lf 794709) (lf 794709)) (node (lf 9372063017957162926262) (lf 127553416003606) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020038606868) (lf 589840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095056) (lf 16846323828) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293449) (lf 134152767569976) (lf 3293449) (lf 3293449))) (node (node (lf 15637880969) (lf 1135039055815114768) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453701) (lf 10402881644) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044872) (lf 135249057988616) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293509))) (node (node (node (lf 1122313) (lf 138549404860432) (lf 1122313) (lf 1122313)) (node (lf 3691405331) (lf 117660629778496) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 747680004065943574) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 8560181040999756775438) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 819749695013699628) (lf 8120639541) (lf 8120639541)) (node (lf 1827037) (lf 1130538758749208632) (lf 1827037) (lf 1827037)) (node (lf 136905708437736) (lf 134151425392676) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1351843) (lf 94563234840592) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 100060793208886) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845))) (node (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047094345) (lf 137997836976136) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930637) (lf 7305577262904345001996) (lf 68727060930637) (lf 68727060930637)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3309933) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 116559775957036) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 7674638245168773726220) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81000834017446539126980612) (lf 1597512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 136353133035596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 1130512369127571492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 7674674278363839266836) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 1116998271643877440) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 810743595270570030) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 108862053908550) (lf 6241820701) (lf 6241820701)) (node (lf 139105000128700) (lf 107763951239216) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10847144912193109418018) (lf 1116991671687872528) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 116553870327880) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 7305703361494888349704) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 134155988795496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715618958) (lf 136351119769646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523156041) (lf 1130512367651176462) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510992432) (lf 9002947933666353479692) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43433863553039) (lf 16643981379) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 123159664394326) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1071947981182058534) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775308983) (lf 96767089967126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 466965) (lf 1135043456478969976) (lf 466965) (lf 466965)) (node (lf 4362575917) (lf 1116988373153202222) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1130534363923857512) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 7674728341350577111096) (lf 3187075) (lf 3187075))) (node (node (lf 12416508041) (lf 136347495497744) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276495052932) (lf 1117024657037197390) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 9002902895471056437256) (lf 16577781959) (lf 16577781959)) (lf 3522875))) (node (node (node (lf 4764917767) (lf 95668450738192) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783085) (lf 112162400469046) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 1130504671472320532) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 7305703364793423233038) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 1080958479508570156) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076626847213796245654) (lf 783720897994670124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967241) (lf 1130538758212337712) (lf 8120967241) (lf 8120967241)) (node (lf 8121147509) (lf 7305703376888051138596) (lf 8121147509) (lf 8121147509))) (node (node (lf 12684861589) (lf 14362001424) (lf 12684861589) (lf 12684861589)) (node (lf 12684992669) (lf 954862082686779444) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 6493884492663606050824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 9002902928456405270596) (lf 3293453) (lf 3293453))) (node (node (lf 1044936279761125512) (lf 94568469331996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436416071) (lf 698136016694919176) (lf 5436416071) (lf 5436416071)) (node (lf 16712016103) (lf 6493893502061884063756) (lf 16712016103) (lf 16712016103)) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 774708756574732316) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 138551351017536) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130504671606538262) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 114358739402766) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 918833290969448500) (lf 5704687637) (lf 5704687637)) (node (lf 12416639157) (lf 9298023798844391161900) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 891820488761327684) (lf 1810587) (lf 1810587)) (node (lf 136905708339384) (lf 101166210285606) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1351717) (lf 1135001672419213328) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 6493920521460625080328) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 1044943972449714246) (lf 3260709) (lf 3260709))) (node (node (lf 59926403964965) (lf 9150395794262824747036) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754491495030974873608) (lf 16845438984) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 110016382146554406048989228) (lf 7231799293808627335180) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 136350985551916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 936861435992506508) (lf 698139315632504846) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144046262788341934) (lf 96766418878476) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112710479093893) (lf 639043) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 14362001486) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151175) (lf 11007123492) (lf 5839151175) (lf 5839151175)) (node (lf 69826975260727) (lf 108861583835156) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117659959222418) (lf 117658683621448) (lf 117659959222418) (lf 117659959222418)) (node (lf 2056381) (lf 8264961095818015064110) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1130538759688732742) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 8781541988576371720240) (lf 2089087) (lf 2089087))) (node (node (lf 11745419399) (lf 100060793061392) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 1117010363385823304) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7305739390291907379208) (lf 7449927751) (lf 7449927751)) (node (lf 3244337) (lf 134156391448686) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365777) (lf 12080185396) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412361) (lf 1071941932995690510) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191877809) (lf 134149814779916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11678113930) (lf 17046683715) (lf 11678113930) (lf 11678113930)) (node (lf 135802102669491) (lf 139652339056726) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 16845684774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 9076626829067826954262) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 237595) (lf 85766739034128) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 9298167915131978907694) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 130852286480492) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 7674737348549831868472) (lf 3416479) (lf 3416479))) (node (node (lf 11879620745) (lf 1135019264605519888) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848834) (lf 9298167936022699835476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 10939334672) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607919) (lf 123157516910646) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 1044920335634071572) (lf 132506252353741) (lf 132506252353741)) (node (lf 66528306159701) (lf 7231952417295469838350) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035389090457605750792) (lf 95668450951214) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953558581) (lf 9150368781461153497132) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 882806692436803640) (lf 778333) (lf 778333)) (node (lf 8121131113) (lf 882795694166409252) (lf 8121131113) (lf 8121131113))) (node (node (lf 15101075613) (lf 16912449552) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 8265096207105371308084) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 8559919828922833928200) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 114362363281476) (lf 3490065) (lf 3490065))) (node (node (lf 3154485291) (lf 10469621788) (lf 3154485291) (lf 3154485291)) (node (lf 4899528713) (lf 738675560167014408) (lf 4899528713) (lf 4899528713)) (node (lf 16712081641) (lf 8559928838321111941132) (lf 16712081641) (lf 16712081641)) (lf 3391821))) (node (node (node (lf 13624254603) (lf 918841536836894748) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 14227767368) (lf 1482805) (lf 1482805)) (node (lf 6241820741) (lf 1130531059885998102) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028021) (lf 134149948997646) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626117) (lf 1135006073083625524) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622839) (lf 1135001672419442732) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 107762542280772) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 1044926380263669798) (lf 1007731) (lf 1007731))) (node (node (lf 88255274414894044026257412) (lf 864786790262095888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 9150666024534118629430) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 675614718144200712) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 130855172161606) (lf 3211559) (lf 3211559))) (node (node (lf 59926403915789) (lf 7822338307344378200092) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 738675560435449868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574767) (lf 6125057699778824273932) (lf 69826572574767) (lf 69826572574767)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p25654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43ce0aa8108a143169485050f1871e009c1d450ef893a0abc09044bd804e12f2876c16b0b4a0adc0cd50eb82d6169c0cd50e9842a0662873c211018543963eb90dd0331438e1c885a309420f0a870c7cb0fa9437e36586cd0b6241ca86ec7f50f09107627d841ca1b715c42e650d98b621b442b38620a1af173486ad0891011434e10b8198897b0e3c2bf8481075112ee25d84f9097940be036902ea1a311bc25c50cf8c9e162c2b650c989060ea27dfc3971f7d429e01d8155214d1d3e15b90c885b31fd43a742d785ae0c8416c507b82d241ea864c16b2191433600380030235432e001811ca193166c02a819aa18f193c37486cc878f0e641e343cb80ce0f2a156c6af0d62047a154c2ad06320aa2091c5870bc1047e091800f023d4316358848a940f038c08346958cda199c50346918d2a157434850c38df6146404890770bea080c41e878f90461e3a860c5990b9942fe2c7818ca17b122428550bb8892093439f50b98c9e1a3a85bc64f0b161a3a85ac2c3057e0cca859c37105a542c6071811c9ceb112405b86011ce92e9e224845d08aa2e9a7dec2230dfa3ef2857c7b9101d05ee0b4802903fe05ea367c103054d1b2e36585630d9d42b60b881a98b7206a2838c36d20e10ee61cb851f0a420ee23dbc3150f8e1eda855c2bb10921ea641787a8a1531b2436382d1096d429e03e80a6a14b01f405d50a382e6079c00e50a18566066a84fc2110c354276008856ca137169c1e0c391078142661c880590785425e3bb88279032209a84ac1710b6a15b24ccc31d0a1520a641489990cca2652414c6670cd6272a3b9c0770ee620cc3a5479f90521e7a849c5cb0332424630e88088f3720c43cd4ced83ca08ba632cced050a31927dbc6fb1f6d423e2b687070caa142a0bfc169202205fa846c33b0e190e9e1c783a6a11700a40188deca11320c43e9508782d205ea386c6fb0e19421602e8078a1071bec1a0870ca10316a42f046518e0e19421f2c38f0aea0f941d3507f8eaa1dd283ec61b03ca0cca328c6510a1541ee1428577005a05f238cc57507d21732344c6890e3102b60718108815702ac00280aca09b1c142a186c30e5d1a1e1b0904c8cef1a1c33b856ca0f31bf434c8720a0ef0d142fa8710a0eb15241bf87fb0ffa1f0a38dc705069e148c38d50738a8241aa838c1e504ae08d2837c7030a5219f438e506d8a3217bc7db506b8e0a0dbc398410f8a5a1c6a085c10b000e043a834c0430765419e00a800f017541962f383fe879b01ac1e650638e0a1a9c39784f90cb541862a487271f661fda3b1c82f0ec50f361cc84b30b6e0f3282fc3750e6541762c383b0a0b718b42ca85cea0b315dc0bd448b86e61cb2243c4870916142a82bc34d02c5154e35285530b99415608e80150175414e0b2852502c1414613c8332a09f09c416a504ba09602e2826c33b06fd412e00a811ca09320c44045035828640d2823c0e302411cce38287328f5720643d55045872e05bc022801ca08711bc2854c3f988230fc2855041a072202a81fc58f008a0ed23e7c7f50f9d40f608d903b802a02e281cc8330ee540de2d690328ef70394199473d8e7a1dea041c1470105020604080baa06b142c18f815c87930e641e4503387320f2a818c5b30b7608c2817c399205d212e05d801502351fae42587eaa05f16ec1e5502d82e206a2815c0e7023540a6071811aa04f079411a50258a4e124a811c3990799408680a8548a03f0e642dd83cca03b05c42dd81a88f9b1f343aac8290ea91f9e42287e6902b20a440a501b8c9e1a3280cc52306aa405e381871a8f9720cc3e5478d90721e3280acfb50ff1404e12d838ca0231f3c3fa8778a01f0d2c7f5500d8f4a20bc3b4472d8e0a1cb2805c7cb1066202a804c1470175401e12782451301401633383410e1d2086410863890771e94417883aa007079411850018b5617827ffc1e5030a081a7fec5590d913fee2b185670c2d3fe62ac855b0c2d3fde3b6883e9feb02147f54ff38b621b22421c63b1043210c422881a8e831d044104fc986863f227f8cfb310693fbe37e853d0bfa1c827f2c33f1fc93fb60b9817506653fae0f2820a9f571bf42fe8faa9f5f3ebc4da824915f93fa638183590e393f0637d8fc09fcf018c05d4fe58df61474333870e9fc71d1c1be4fe18f7a1d9e41c87669fbf1d1c1bd475f8f8603743a1c7430ebd3f761a88fdb83ca09547ecc181040d3f5e0c08fd586a208127e9c33b066e2bfa3d1c8390f453f461cd839d0a153f3e077865d09293f361cc85b300d60f2a7e5c5f104053f2628e85f10e213f1e1388fc583ca0d441994fc3827e14740a74faf8496093c4b548378df60bb4333837b0e1a1d1e7da87bc8e7f1bec1a285f10c72206c40e87470e7e1f9c41b871109be3eba7e0c51d0e1d3efe2c583b68c3f1dc430ec8310ef9030630e85610c3d02fe05f800d01811f16426837b0e8b1d143e247998e8a1e623ffc6fd0a7a1c9a39bc7370ffe155a7decfbd0e4d212e411884a9f7b212c3cbc8230f2d3eee2f886388f2721143c94fb988de12527dbc6390e2220747dac839106d3ece42288429f630c6416a4faf89c210c27d6c351040d3eae1b1853d0e4e3ea61bf8fa7908621143dd476d8e861db27d2c76710721d6a1c1c5350a910e061c1830b07013e8e12286010c753e86172835f0701) (q (ReplayFast.packedGroup 6 0x40ee032915c824b0abc1088063207604928cdc0630239466611680c2a32f088c3cb8788a32b1504397519380ce4122888c563222145ae01183eb22d546362c7918c884b160c21246538666194c13e51918aee45da8c7c07f0735203e2cc83e1004a15dc8c541ef8bd207ba024c0210092203a8c6c045076d462e8578076a313104c28551878b0e20ba88cc043223120be01f882ea30b16048bb50d38b42434a036c06d206d45fe143917ea30701ac81b51818b5a0f2a8bfc58102f917ae1fe85eaa2fb018c05c517b80c6429205ec0bd00f145e6028861f21d145de01481f9210d45d602a82b12209410601883d302fa4104860517389de12e28b8c559206545be1a88feaa2db40e440585caa2d7120c1d4516982aa058a8b3c05b220d459601b8078a2c7160c843901107514586191820a8fa7018481b44f3a07205f2212c031075205f423e87d2883f107c2798424a2bf169c02c861d21ce06628aec22d0b6a40b2895c6d108f2195c076405780ae44aa8adc36b071945660f6856ca2af129435250798b6241e28aac68509211f362bd807b005607f404b87cd074d454e2a38162a2a3148c23d514f8a8e05928a6c05d2161408e2d99022a1cb0154872514b8a3e124a370c5730dc217321f2c02b07c945261b5838d06320b4a8a3ca81022a295289fc115078544de01c912f8b0e0ed2894c039223f018403c50e1a1c20f0a2e8c24b1f55173e2e885510b9d171e40485c6a233123c7df511380c20f22887c06120b1325e64a8c970a1543be02e9085000e0472017d0930aea00bc40587cb0751433e2cc83c0a187014489450a98b360662849c5750b95101e86e90be87cb101c1f2506d8df2193c37b5069a0da41a2840c5730dc2174283ccffb0d8d41de7fc9080a0db1f643c38198a0b316b4811504b8b7242a281ec6fb20d9401601d913e9fff166c8494fcb8ae2447a7e4c59b226d20b62cf882c90970d14861484580c640f241cc063209520ce031884a90630d147e5482f872e451a415c06921dd208e1ee912e903318a488c4813809a43a2408c397219d201e02c910e900b05a482c48038df641da344c7030d111ff629d9078829f04fc0a747138df61c4a0bcc16902f105f60b4817c82a304fc0a84153827e054a0a5c13f0295053609f814c87570e3c1d5419582d606521e1c391078506660b58198832f05ac0cb47238dfa1c8a392c6fd0e491c8637e87208ff709547ff47f58df63f223e3c6fb20091c3e37d870e878b0e441e247118df61c42393c6fd0e4d1dbe3e3876e8ec31f1c3b047e38ffa1fea3dcc7fd0fc5078e3dc81e28e771ee439d47518f721d4239cc7f50e711f5e3fa87d68eaf1fd43ab47e190461f823edc8230fb51d76411875c8f4b20bc3d247f390721fca3d8c8390f611cd641c87348fbf20e43ef47b3908a1eca3d3c8450f4d200640c882a8ea720cc3a94001906200022f2c8130bc91fce40885e48aaf201c2ab47f1900a155a3f7c8030aad1ed6400855689db1fcc27647b38fde13b23d8c7f109d90c563da83148f5f1ec418a47898f660c5239ac7af0629078e3c481e280031cd400047398e72000239dc73b0001109e2d38059084e0f0287bc5b3078d43ae0299112a17f0164875509b87be43da1e5c3990795422e0b790be82f715f40bd506980b2426a832c02d21150e6e1cd9064821f1c0c087505d872e41a2398c39720b903b60a280ec8cb71c1c32d41ef82e607ba395c7050e551cbe382872e8e2f1c1439843ff87360ffa0aec14302b906360b7818c87670e5c1d945eb8e1217aa38ac7030e2d11ee381871484fb05d413e439d873a11ea38ec7030e393f061a38fc0876b0e5c1da43b1872e0ec2826c37320994076036901ca07f0e5c81f4fe98a5a3fa28a3c41b0769435e194832305a90efe2cc839121ae0efa8a2c46f096944d63118616a1930fa4864420f8c9e1b420cdc59b02d644d40cd420984120c6c10751438b6e40ca8a0c061206544fe0aa8107002a029289ec061209316cc81942cf859e046a3bec5990efa41248604fc786e23f1a877c0e322791f4e13f810c8f0f1ee43c3477d82d60e443be87d3033643bc1e1513d85a2048289dc035210944e602d8078817b001405e509382d6085c3169092a12342442e550c9805e1c6480590c8a26f1b6c8509135a122173282ac05d20a943261c78575219144ce7f08378a2570e4489550bd891a42f2898c16b043a06621d4c38f075144160b5819aa1cb05ac2cd9104905b05ac889821d21c9203e0628076835301a40b882d10351154e2cd816b03361e1c3dc880f105a154a897c5730dbe4302896c51f0a9d44ae25183c2a1a705ac86951298b3643a2893c5750b2a18b42e5512581a201da891c06d203d42be3a890af0b9544868578750a23f18bc2e550fd895e43f2830c53720c144760a4911b86ee058288cc1fd0af6102c8805117807201e23d6c8450f5a0c5288ac351055543a60b590e8a227167c21483c0a223159c30d510f856243aa87ac03500f1126e35290f50f0d125e24b84f10935440e02c9102876f0e5c1db510d8ab6186a885c50109f612d23cdc79b0ef9442618d822ea20f00cc03c51058562066a881d0e321ba42860b590a0a203178c2fb50ff82aa058286ed0dd0fad43f6254850aa1f7055401d80a6a1f31a9c2b650f7809e438a87ac7b91059) (ReplayFast.packedGroup 6 0x3cc573413d89ee14240a38145208a108c015831d065a082c3148041006e051c0a29045003e061c09e81fd07822f9462c80d107ca32a4202c2170b420134129879b03310f960a38145208a06ac0998cde878307f40a1840b0af6206456c89ed15ce205c10b87cf074e0eac07c8c5317b606bc1f68c5e827b010401b8147028a41146038bd117f615ec09e89b7180104f610b85a1009a06643bf87cb22d500ae18e832d041614240a2832509ee051c09e83e502de05dc8228865003a108c1cc83c1005607f443c8c17180e302c60092470462085c60881c717a20f54470402b873213dc2848423065a050c1928c151a7e33fc68b802b046232cc10b88e3012621ea015c59f005606b40d78bed1a6603441ea804f00ee18b4890909287cb04f418e832d04160514192814707ca21dc4658405110608c40b8801d1836050c42a4883919649140a380c3028a051c461817111060072465c8cb2486305243bc3e5027a0c74196820b0a12051419284f7028e108c1cb801d02e208c443f88c3248a232c43b8c14919707e40fe8c9a9187230c10c8215196d230e28484ff09ee14146148217187d21fe0a380c287cb04f418e832d041614240a2832509ee051c6668c0319a2323443f81ff08460e5c00e81710462328c922821d018630aa09ec31d065a082c284814509ee051c09e8ccd1806219464681ff10fe0f94211487f991a07fc0a28147080a102c6618397003a157c1da48659806333418e832d041614240a2814309ee051c0b79045003a108c661840b119e21fc046886490ef30045fc8bff042a07ec922413d827a0c74196820b1a1a05140a383c103f607f45ff816f003a07f40a3814503f62ffc82284f70a12108c600832d064a40241178bf910ee08542fa88e290ef3004196831d064a13dc1178bf9042a405c47743c1863a0cb410583c0880b05140a388cd119e0072201c403081210146034403981e102c67d43c1828a051c44183c087cb0e5c1e0c881003904f618e832d04163434284814509fe0c9427b8147182a32cc09e801d02de157c2b28569193607e41f28cff2066345c46883b5119610841de83c111aa1dfc81c91911a6618f42f086170d5e1cba1f2c31d065a082c0b78c9b182a07e40a188770a1213dc1cf8423119a023c42943c1828e169c02c83c0827b0c74196820b1a1a32cc60a85f9028e0e5c1cc8cff1a2e00ac2d38059027a326c0fc8583210e0f943b8413d99660e6468b80590b4e0e5c67f802b028e04f469981c717da03441ea80770e920f9630e83c1a1d230f209eccb30732345c02c85a7072e33fc0158bcf065a04f40a1832507a615d487387cf0fae0ea41d383e507820f0c289840308da14e43d887e9086202bc10a822f10f6024c46150e780b2169c0a38785218630f60cc90e7187934360a2814702e200746a284f70a120e5c211887909ee14241cb842303f6233c60d83970816343243cc399072e050c92481fd119e215643c808f10a949260a28143180e302c5ff857b035606b40d78c0517a2304401383ed0c5e16642e5880b0f960ea423e813302122fea923cc17182a15c418e832d0416300c0a28325028e30041188217248a07ec5ff816f208a00746038399181601641e98ffea48b05140a388c311820072921c1fb17fd26de01b804117a22fec09981ab18091a2629483550d11133604981508997132c26689b6a48314447f18710a47f1c242f3850aa47b05cc0b8822e85430a840c64fbd83be02dc11f83690c0e3ef28d9c3672365027e04f815c89f7140427d84b8a46f097491b523b868602340a8523988ce107a33ec52b0cfa48d291bc19d046548d61ad871ca467463c285520d8a32468c906520b8a62482a0c6c58d031948c61ba922f8d5e08de2a1872e846708dc1918232a45b067416b522b8c22489a901c43b240548a62a0922786ea1c5a912cfa70e49488e2fc818f06da08c2910c5110f8d487e0ef823f109503b623b80eca43b0d3c80b501f879a407c16a521b8a8641aa8d7c223235e10c290cc5190e21457632b915ca42f1ac439752158bfe1c8a909c19d046148463c98222a36714dc8d9520f83be0904101520d8bea1464389520b86b6405a401c519100548262ef81daa40f0fe420852058cfe1c72901c3630bfa208629e8820a40328fc3338290a3ff1ce43f851e18a7647828fec3630e49478e29e91e2a3f721048de51f9816e39f28fbc3410cda1c3a8fac359202d47ce1ac91e6a3e3060415151ef8bfe1c9a8f6c4fb08413f7e7ef870ea3d71d1c38851e98a461c72206c3f9081920ee1a0883b0e1d479e2919016a3cb162c1da51e38bfa1c9a8f0c6990e49477e0c082a4a3bb1d0431d51db88de12da8ecc69b16e1475e1fc8430a3ab115481e4b578cca199c5ab51d380d640a2410c8210e4d47462db83c6a39f181c3934bc58d361a8c5e251cd81e6053a41dc83b0521472e4238fb50f8d472639387eb0861471e15591c58652081a8e1c323040d470628a86650e1d46fe29e91b4a37b19947e051bba07e38aa8dcc36d046946de3518724a36b0d9c8d9c69b0e4946b68d6840ea36346b40a951af8f321fb28d6c7e10ed546ae2db9140a3531ee441f51a787fe142a8d2c5f51006024c8d1c83d0fc210428d0c19d045d467e03583c8a33b169c0cc4773a2ee03443b9515d81ca09f20f7c1ef0665))) (q (q (ReplayFast.packedGroup 6 0xd3c8f34bfd8a6248d2022c04521152fee1ba86150342400a266c51b09992fe628d913309990b16138810305892fc628a80f5068e053a5f6c19d21652f9629d91b697c714ec1b18699244a2c025f0c54106e61cba5efc52108be153a5eec33704920de25edc517247526a628d89a897a31a1424a4bcf8342183c8014b0185e20e0215acfb30e4e1c8c27482b50f592bb61b891a08a270fe428984ec95d70ca418c8fd895b30d448e291de93db0cec8e049b78a3a05424d4c08f02a1264e35690f892ff091412189b492d31664013857512d2430426a84c921c20ea24b4c027101620243e590890752130407848ef86ea02fa37fc6ff0e021cda471c04d215110963e590390849238602e904691ab015c86e9174903304545314147828a051c40c48d18b66185a467c5970daa1732466c28b02f9232e0019032918742440cc48838c2e1abc8e8486580b22192416c059105921fe2d380590c3a427c0cc487b8062160c843487980ca429243bc013213921962d3906890ab03dc07a893c903305bc01e801c902f08440cc480f8c3a422489f90be874f15d41d347cda0421c423cfc5b10c351e764b2809313251d3630f90868afb0cb418e8143028e029c055803d040d15ee2b885ca8a1314741a3871089ff1ef41bc442182860582202c405084213fc06380cb17a113fe210800109fe2f445fc8063025e2ff227fc421080a0004023831d02860c9406a80d117d22f5c033806500c62f9c5f08bdd0b4e05841c684a30a121f643c384fe8a132f842d3832d064a0f0c1ee83d1017e2fac5f282310b0e18f42d483070bc113fe0cc84f7842202fa210c40500020174030805b09ee108460580c7186913de5fe80c7184510860a18161064a0c74251838d0002050c0b0805f000613dc210812b18a5108600080030286058427f84f7080a016c02e850500c212dc192832d00be08bc210812b183d13de0a281430602041a210c21514611016000832d09fe0c942828c03080a30ac0628be300ba017c0308c73045e331425b84a3081328c405b8a9e880b016c0318be3025e31ca1e0c9ad127e024c4b542418782100c4b482411351100e11e824512e50f960a181628783261c4b1824b12fd025e83f8096858b0be415342a180820a82129c04f101d04f60218a0681e3013c1e140c382722fd2015c5970db21732000c00119b5007e4b589eb011e2be2000cd4500560c74196820b0186000400f850509ee00e401a84930a12108c60d81fd01e2102c5808253027a412462d4253828603d44f640f18a0a13dc01c8035092607f41e080f108062be42698b0081e3412467b80f119fa04ce31e846281e315f4317859907ba04ca00fc31d065a082c01580c30002306c0fe80f120922f9c00f840b07822f942be804302f640e4405825317d618bc2cc83dd0b95094e20084f70a0a1cc42028494803f0004061802b063a0cb41058c1b20922f9c0fe801f027a0f040bd87750eaa061c8048bd6830f01ec0638096827b142427b839f07a2108c57c4133a2da05ea078c1fd063a0cb4105850909ee10845f4840901aa25b2000cc1b018600ac00f831d065a082c06881870266000404a900918710256027862f0ae20f842cc918a8003013c1c880d103fa007c03d813d04a633f402280431932317c0b4817b0ee21dd4000875501e20252129c0d107aa0f9209ec62f0ae20f842cc90af009104ce00f904901a207f4689862f0af61dfc3ce8253042204f40218c5b10fe30d48618cad024e04cc2da902d18f60b14671413d8a1213dc211813d19ed15ee2b88509028a13fc27b8505028e1f2c81c817b192e411467b840b07da0e9a0c3c1870afa45dc3bc82d9018600ac00f8147206e15ec3b98049009e013461a9199195915ee1ef8d22880b100439885a9063a18f409186ed0d0a41bc2028cf3050a31a20c3c1fd00560c74196820b0a12051427b8147193e41140208187038a108c2bd840b19be04cc62c457b828627b457380f318b20fac57c440595d617bc57643e588161f321e0c3c1008a00e45ef43c197ca00dc649413d881625b2061c32d064a030c8048234818700ac18e832d041604f446583c10c520f9440b80c317be03442bd8405191515ee09e83e50186205c5ef80d1063a0cb4105802b078218a4465801f103240b42bd81b90272323a2bdc01f0c522f7c068881903b632641628c6d009615ec03b83ed024e324c0218c4e8af716542b886290a1213fc27b85050e9a0b643cf880d0af6172c61383e10796325a40cc5930b7616bc64a8c99009e15c41f0918a8187205c18e832d041600ac09e83c1119618a40bd87750f3e15ec0a380c31891205e1f2831d065a082c015813d0782232c00f8bff17a215f484387710c3a205c600804d21a5205e3148bff0afa007c84390391016205c60881b90272301240bc59507ea172a1f2c31d065a082c015813d0782232c1f28bff0afa18a400f8143210e1dd43cf887f17f2086488d825087cb13dc284802b0072108c18e832d041604f41e086291196051c1f2817b0eea20543cf88190af602e4618457b8432031c12943e58072051c649840b15b2086405c8c268783232c1e0803900862fc409a8c608783305c28484f70846340c2058a12827b00ac18e832d041614240a2814309ee051c8228041084604f46818c1718c2102c0fe89ed030e) (ReplayFast.packedGroup 6 0x33123c5c35524091e26293904284df48cc91a80c5019a385a0a0c14104de1eb2043c08706020592389c4770a151b3e19b837e8cff01d484845e582de05d415242b58d0a08862958220832320d4387411386e6485a064c369016e181c29e843d07f246ba043c16502c6021c3448bfd0cfe2ab426a8ac2810f2b1451992692496422c0b18353056a0dbc1c6823b0e0a03240a18345196e2b0469f85f1010e09c4367878b155a1e3c28a883d0e21021e56085f1115222b41a286fb03be0d4c0a1827f14be0d9411187950f2e1e643c6871320fe41a43c58085010e02240bb858104d61a84154817d0f122ab43b8877909d6050433185e50e72064439b80470226164c814902d18dd1e2e152833302ee077410042b5958a492c0b183532116286c0648345146608fc0ef8ac1158e17c42ff8839056a1e2c41a907f19a21c4215ad2550df63ecc3c982b50e46087c52f86971a2d20e62ff81df068a1bec190836b054a297c0bb82b50f1641a2110c1031f710326562816306a6422c064836f071a08ec934865d24960d1451981df158234fc2f88cb70e261e54111822106ca063c52f904d248620e473d471386a61e347da907f0e26334604285150d422ab2064d08b2496286c5198ac515822b1c11f81df24aa0d142f885ff19a220d441e87930f1e1d0411180c920fd422e0b1835324c228cc934908b158d49a69258a1aa4c3099c92c420399fa080a8ffd2610e210ad61b487930569064e1b1837e8323064c0c891fe84370d947d987a704361eb2933c74706fd49963a38fc0a4c7116c0704fa581ea3e92064c0c90c71498626f8726a4bf16dc3644b7d86ca0da45be525d8b721b2292dc247047e2c32804d009187d49661b7838ca4af177c32540d9811a036292ac369158d48462d4921081bb10f405b80dc8de316e437852539fc20df2928c1e504aa081a927c517249d472629e91c8a49f03d40a7524d80b6017c117524b82ca45a61a8826106020e340c0830104c20d448b45249a3860e328ccc3652331491e9058162904b0db412b838c83130d440c48824829b023c0a65245868e26a27e1c3471f85196e23a86a90cea196a921c27105a549066ce8e93024e3ada91dc12b1af546768ce8d9ca46b359c6eb80d31cb148ce6b38d570192366290cc05d023548562ea856c9ca732dc72952118b561cca62cc52b18b1306e6248bf5018a306a8b1d1631c4547ee2d586c89f4b0d1c7e1876f23f503664db8fa501b1481e1b491e0a3ef077411151ef818239f28f6c05d0241209601982048ec3037c31d87611049477e1b6838c8317062c56c516986420c8c15191691fad42b60ed81d300be42b28eec37702c9473e2408f3ca39b14ec60b51c780ea367264dc09d04091a862958c9a8b8f1a7c35087370b8d424605b844301bd069e13890911f8e1c1c0d34fd983ca0d447ec51c586be0b941be5097a12e19ba8dbc329055546a619d870ea3431b0c399519d9c3e031472e51998d36485210dc21b0e45462e29e8724834f09c47e383710e12069a8b5c5b10da1458e0628da2a2b306041318208a0bf185482f4bad8be62eb269fca331a7e2b0289fc43d1769394e05f8e52a26702fc72e4fbd9f7a26a2886c323041943e619c89a8a1d314f48e74c7398e62132873c7c106f14386278850108451e463b382490f2143762ef8644a16705d413950af9fee26da854c4ef23d9427e19082a2a13b1c240f48332a1230d440c586830549422e60a8aa0856b0ad410f4cfb99f6037a83fcac11062286a834c5f103be0802360c0a30d811e463de837e8e8703743a18790a0c3060432e8ad8a083177c131818103a5086e189821b0571409e28e83472012053a810c8032352324a804cff71f8133f63c7876a82b7056c051923281ff077c67e8c3e81f703ec07f801c9f7b3f841bf46cf86a61b3a649c5190bea324a69fc601154134ce2ac910c9a2f063c8274d0d86520c6c152465b84ea196a681c35f06fd2c162f88b0484e709cc00e4cffa3ba1f0267ed2110ec91b06297815c8d771b0435d4cfb8e861f0a67bcfed22b20cca671cfe10701212e124884a99a319743864ccd86ea409a662c2750665330e2ae85590d99328e1a88ca2996f28cc05b8aa0996719542b64cad8192387a654c61f02f1328e103829385260cca64fc1110275326e081815c993318542b64c9784861a1a35dc6bb0ad9325605b843d01bd324e0488c8f887a481a61cc5f5187132360f485ea98f70d7c7f14c738e8a0df2634c4490c7131860de820c98bf0d5c051820a90970cec401884b10820c443a2837e98b70d440c08263238d31661a8810301460572627c5ef243130fe28e923a987b097461486448d6b1fd428e8ff72475069e2b686b5034e0b5214ac29504191ad635586b50ad930e604882028f731ee43c847ed8ec21fb261ac18103b530c61a88259031630ae0f282069853182c307856c984f1bf4830496987a625a246ac5a711a915ee2cd857a98470cec9204c1f8b064102162c6850589305e1b491ee979f09645e748cf8ae6233a466c5811199100e1218402982b14f47de4c0f867e4732605c35123bd1fce01891628e03014487445e58e0217920f1c7010fe505b60b681e297f709545fd4c07868613325f2c36717c926de1a389b6980b01648ce4c038a2a47da600c3eb097920de19d883697ff)) (q (ReplayFast.packedGroup 6 0x2f261a692b28de3119c3788e7683470594059836f04b648bc0d18bab817e047c65b8e4b03df2e9452f41a382c60d34059836f060e096c13081430e0a1ac486281ef03460b5c0da86f683df005413b81ee834702cc1b7922f023a068c02e806b01660c1c15786b104b602fc65b8bab04b632dc05f84670de204e46b74bab9cc6393c6b48e61217e1e143eb909a907320e45d58ba708ca2f2458685f51e4d060e0c18c9a907320e42328ba71e4d0b360948ea481cf0b340734e5ba2c63992729c005000602ea659d09d0f3d02e67e88cb30a15006643b8019017133c60ba801b0022047416d40e781ce336632b827c8e6b14f405b87348f8b1f145f24bad86ae1b025ccc06920552d7e3328b5e96fb1adc08e4b41869e2cd61b59284961f0d3c837421b8be2086a538c21d1de520de2f8883680830104102483990722eb458740b3a3ba02ca3dbc33b0e211e867d9929309d246d23cac6a908ea12d2334cb99220d06462db908e816702cc0c88164851f00dc842419182c6482c0b18191069a099c92d8087051e424416e8a49158e2b1452f8ac30682199c1b3869b0f5248920c8c163010e0d34133925b051e06445198a4905ba2df43d081b9039e1e54541866900ea085c6c847a1810e1e845244669a38e2a0a0c8c34d04ce496c1478087071a0c8c5198a4924da19a450d8c5f0321086e333870c83232b1c5628a5f15862a4c1a0866704da1464678821b03211e8632285f90f2b2b1c5628a5f15860d04333869b0f521c8a334c087146629249369272851f482c56383070bbe1be433482670bbe0d3493c832324b649ec14747358c0e10c2147c65d010e317c103864502ee17e45248ac514be2a4c1a082e104da32dc550828f0a7a4a2c3d0466984ce0c1c1a6925b24f6021c5248a1b1466297c11f86688167491c059466985c2394a31bc2e1052102ce0598a708aa706ec37b42839f6a313a059c16301662b141a6826124b6021c141836d24f60e345248ac705ba0d045618a5f0cce1a6c1b3826d252e1ea494d4283958228cc72d8ac681672b14059825b14362b0412685f11e5d02ce50d8669158217c40598b7d14be154c1418b408aa7154c1368a1b0df619a41a28ac10be2077c31b838b060e336456187b70cce49aa31bc55305c241a2059c55315820bec059855320d20bbc5614553810e2922059c2fb158202cc519428390422cd2140cfb50e1a087e3c6873505060802059c6d3055e286c2f8866903be49548348281108e1e5440e8ac70bfe4734391821f044618e431b80b308b6154a140c5f1068a3ed414084e50e2141a650d85f11e950a060ef83450df61e3439a828120d12c163288692907320e42f78b04907320e458652bd86b2043a671c2eb19c6303a95dc1ab0409331600b801119894ae62fc92aca56f0d641995215830a074a845c5db2429145e19f908b0a2d17ee00b8011017117062fd85c10c754ad635790d0a52f0d043d09297051d0aee17082baa35f088c8d7879509d21cd224cc5270a16105c24c4bbf8cd62efa806d00d181d44fe19f80f3227e303a919c34724654ace1b79278a563196423b827c84f309e416a52af84da0a3a956c255033a0dc4801487986c621e2069d2a51b3a387c0698f2a841f1bdc10786f8a54b4a9406a80d71ac54aae73b8f2b01963702954c24f23a94a9e03c81d0a54b38e40688dc0a547093c7d552a19b823a940938ecaa53f005400380a6a53b0054053529b8f4e1c8c15c85f9031e400a94cc66d0a2a03dc41d529782ee494294ac34b24f5396e12385ff196e02fc0608e5aa52709b410d529184863ef619c8fbca51f0d04627528d8a2e3fdc601528b8fce10c2944c2eb24a6303a943c6b70ded4a1617e838c88630fe421e8430a11703e484540a18306028410452838696098492d50ab822a42aa10dc6fd0d36086a940c36305da0df293fc7bb1f6647823afc449085519ee3af838088e311c4368452d8a5a19ea93ec51b191d49ee1b6825b24f30c1c1c65277869e1c7233dc67b08f546861b991a0a4b70dac59ec2fb071919a6126925b1679198633086690aad33f62d6856c899b483c67e84cc8f5f1e943d74b7d96fa2c7c1b38b4097db2fb457652758bf219125f6c32917d92f761af8bdca4e708fc7875271a49648f2937c5f1049a2082855c3670d4642ac5f2526d85c20bbc5bd526b90821c32112c22521ad49a62c48208a4971dbc4208fe483e707cc70990051d151a063408673193148f628e8c0ea46b1a0437c4517867e145c07c814e9feb0d7c1be48498ece3fd23d4c26d108e21243d187a9052204ac15d5233a48a3fdc6275225a37e2a827facff5136d485e3338f4ea3bf0d9c8f1513f8ed21e94146509184be477a845d00d052141fe340856ca08700f401d82a29f430d8c8f14c998c2632625dac00302112e9e5d3913f17552e660068003015104161d7810520491bc63788bb508b62e62378c4490de139ee86680789c2f433484248398bea2eaa043c08702c907de0fb870c810f20e412d8086907320e40b24d3f86be3e8434d8d178a7a4892668c5f9046531ce1b1853d06fa3e9c8da4ba5822a2ada41cc30110711bc62218ba48ba7174c378487998e61c9a41cc83902c908d611a88790461331605d923c98df068411948218bfa112441048a986da0d241c648398692477c04347998e0e) (ReplayFast.packedGroup 6 0xf441ef8dae8fe71e6c12847d187760f5c936404b8fa63c8a024c04900961bac3e8804300723a6c6d183df1e8a0f340938ec08fa31f446d183df1e8a0f343f947d18fa6071c0e681bb1e8a3b747878ef707ae169c7a391871e96388c0bd87710c3a1c0489c8e6480931bac02580491b461f4c7a2803903763bdc02c85a70fa23b0402b87d90f0e01e40e6805b03323c3c10a8e648fa3012c37580491b461dce01c908480931bac02487f2884f3ee41e340498dd601241e68f44824b1adc08d40498dd6013c09280491ded049602586eb0dce3d3c0da85df035e3c3c76e8581004a1dcc71191871e8e3d2c06b86311369012602586eb00921d2c3a490390c3a42240928e23230e3d1c2138e6500c601f48af4125a13212742d386eb0fa23c3c38090bf180a049473247d18dd607047a5817b1db901263e887d9213212746008f470092204a010c0212249300684c849d084e204e7328063026a42c474d47d18b4e013c3c387d11cca204c78780491e8e033460081c11db9300601280768093461c0248e228fa3018c3c38135217e3a6c3e4c2af2051012e37592731b461f24787804b01a2032c7118e6500fa04bc7f38ec080971bac79e86e71e9e49cc6d18c010fa21d44013926b00ee013c0258f45079a3b0272dc04d00ed1fce0978ec08f931bac79e86e71e9e49cc6d18c010fa21cf43a887c92112009c935857f239e07040da8edd0fe623340be8ef703e23a6c13f804d00ee04bc7609005079a038c72d8f452336127484c52859b4604d474d52738dd649cc0e68f0ea133169c84c5273a4d61b9c37591cf1e7a071c76e87f303f63d2a935c6eb1e7a16ac935526d9ebe0f447ba5011806240422cfc59f0e6d3a5e1458e96a39f473c7a7526b87a20fac6d191411e89499e77d83d11df1495629f91da89f313e42a7444b972a26d422589bc972b11642298b94a4a70d2465b838ca493149c248417f82fe0eaa91cc45708ba26b2912cee71f1a0a1c7a34bb5801e2ed2906c34b2491471e8e3813907d63cf28e3cdaf1b460f440988db9079a360a808d0110755458e7a58eeb050e3e6a874c521083a153a863cee507a23b8238ac34f0e294316292815ca167147c7dc50ab84da42aa847c33b049617c48f586cea0ff0d3c087507586ea1cb2837c5ad078d053628d814ca0d309647ec5041860a41024b4c04f12d140ae1b490e8858b0d4c16248cd805a233218ec32d063a082a3bec0590ef92fe61a18bf88f9b14443e6501f80d6407a75ac3391d69062e2c2818a9fc71adc25a4fd189b6287a793c2a522320a8a768c3450e1d05461a181509d6b494c0a84bbf8b0e2efa73fc53712c1398e13780cb018e033c6ae4e6181ae03546a94e59801a000c0524d93807e0ed26b4c3550e3933ee29b91fc999b090c1248ae0996f0c8418b82a48a2f024428b4bfb8a6e0d8c83a4bab82de2eaa350c3530d412efe01f83b6975705cc10349bb900628e20c9c33b03251436287850d13752ea62c383b6970b1a6c3518b84974f0d8c56040fb86a642cc15382a502de03ea5b0c9451276301c4a84b5f811e275a42bcb5f10ae08f44294b5f8492090c4604b4f8a22143c4df4b3f89b6131426c8b9e967b102c57c4297812202344ee4293852e0a4a378c6f11679236619b833b11b109ce1a981431fda09cc19944d78e8e0e02265c4cb1392135c4d84b3d941e289c11f894c9633158c2ac868c9337136c4cd4ac18676499c8d4499b899e2ac241cc9ed06763f8a394cfb510051bc63788a0d04862512378c23d0492251a360c5110a1e14345d446739b2604d4745465399f60e02327c2e91335145e2fa834524191336339907e857b301c7f086ce83df024c2f984cc81cb19ac28b40bb86660af411740b382ca058c90580bb047602cc1b78163069a0e341808bc90c9e050c38280e50e5e1cb42a1811f03de1b04560824d15862b1476986f10cce3b443298a1b1c960794065822f036e360a329d0670452194a378cb4f0d3a2d82360c64f01660dbc072872f0a862eaa072c0bb047602cc1b78163069a0e341808bc90c9e050c38286c1158209343788a1b17f6079466683330e52195c366834d071a050c199822f1ad206ac23b80e514351bc61b7870520ce336419981e514351b060598163017608ec5e4864f069a0dbc1c68301158602fc65b8bbf1582091c58c8b3f0cce39fa327c0b306e6058c05d823b02ca068e1a68b3c8177059437881a302c602cc1a6836f24b602ec3978543023e2b0c52f8ba51d6a1a7455b40bb8de2058c1a680b306de0e34180925b0346193c05d830106de0d340a18705015e32dc8388bfb03ca1ca4199822f0cae33640d586cd08ee03960ad8204817702cc1b78163069a050c382913303ca0ccc66c8015001e039405d86c1174e119472c464f82c6482c37880b306de058c1a6838d0602068c561864f0d222d7c799464f83461bc40b1834d01660dbc1c68301158629243278f330cce2b12327c6f10346058c1a6925b01660dbc1c683011072193c85b846f204a055491c4bbf8c9e42e42a186bf0ab6186c83546f18de2096c0b24b658b1a1a3a327c64f0d1e15648634b5f96be2efc5b24b5f8cce2d7a378c0bf0de1393e73286e31cfd1bc665b86f09ad30bec180827c803317ec00c856c817b016c05e4c9b85fe067486b8aec834702cc0d1816302ca)))) (q (q (ReplayFast.packedGroup 6 0x35342cc905b0c5a172c2b886e519d1025610b886480a715d42b98d06809f169c380861f10f500be22f863d015638ec017845f0156358c22f80ab0c4644f40a9804f00b6445c02980f91c66383c71585990aea025207cc0ab00a615c471a8e110b3202562e5880900b6457c002807880a7016c88b80f8809f054c89e845f0156013c04a805281f30f741f48e24812b44f404a405388be02ac21a862300a615dc0ed859b02f2172c6f0880b03f640e407c41db8aee383c70681fb0b3245b407c405388be188c0298e0f1bc238140bc903f0aea38aa029c6230ae2014c7068ddb02f301440bc40538ae2188c2cc80531ba600dc2e588092112421402b8dd080a715c431180531c2205e610a855482a744f422f80ab009e188c0d680951c6a38242cc80ab086a15dc2e5880b207203e40fd8e3c81f32be44f58afb02f2421c43d83f90a360cfc01691b1081d02561ee8e34809f18fc70f402f88be02ac31f8e1f005e117c31e863f086a188c07c83df03b601bc055804f12d626bc4d6893f07f20d0c0ea903f12d2146c2078e2b0fca02543b7802302a5013e027806f12d211b4121835503aa40fc705446d809e25a42368af913d62bec57883f90a36103c5ff87e515fe1dbc922446d847e0d547078e0b03f640fc6ff43558aaa15c471e41db88be18f40558e3a81f3117c055863d01f2076c2d99049078e0034001853f07360fd46098c1107d638a41d983b5217a094e2c590b283b70fd471840f9805e01bc22f80ab0c7a18fc21a862303b6217c431896b135e26b449f83f904a617d44dc8523202e2ffc23d831706360d544d38991047a26040ea860b0c1e08bc1508677232637bc07c89b084a7146c208822d8fca1dbc60341db8196076c71991931bc1076e06581db232637920edc0cb1c1a38c46ed804d0ae213dc2aa402f88be02ac8178e3508be18fc31e80ab0c4638ec2cc83e1005e38642b885cb101242240ed80f1093a013c8718057026a38746fa8de9058e01a482341db8272384a017c45f0c7e18f405586231c760f842cc804f072210d42fc8253019611b40ed85710b96202484490cf01e200bc0fd822d1ba625a481f8dd8845b08b405f41db80de25a48dd81da88db38f406583e10b32013c1c885f90ae2172c4049089219e03c401781ab0f0100be29c85cb1012232457c89eb0dfe0fe428d8431027e1fa43b387df0f620534207846d005d1e0612481fb047e374c81d822d05f62c8a129c3e10c46094c4b589ad0f0206ac70280950bea009c01189b91c02379c291911908f51e0603781db207e38f404a80271c591d5e18190908eab11442f787cc8c6318c44e785f5137918c62f985f1137d17962ba83d32181160e2cd85cc8aff1b9c85c45558b36230a2a8c5ff184d15161a285f10f9912c61aa8523240912be1738ff4884f0dbc397417f8b0605fa036c3511f8a427430d404b8092012c03684270376499c1e681311d5d109e02586eb238d106640990051b7101b63758049009601b48e38131026e3b0c89d8e9c80db1b9c02485df00960fac1e8806d079a1f446dc8f81038e15fc24090c7006245fc3bc87cf0756061e200846280db012c375818700da071c8e341878dce0f441f58f810fa63732036c04907a201b40988ec680db1b4c02484810afe0fac0368031050e45fc09887710eee360c30e8827230207343378e4b1d6e1554380406d8b5645046c5404b830e012c20c83d700da42c40dd8efa80db1f4c1f8806d1b21106677e81bb00da42c2025c1870092109c8588039009604c48428eca8097061c21390b1226e177401c83b70a4e11f40e681c70832177c02486e70da60f5c7c0804b1dca0a1c2c085510ee21ddc30e88270cde15548ba8ec70a8a12c42578fb88a8b0f5c7c08545026e3a7a2a2cee5050e16042a890b100720edc23e85448aa305e40fd8f7c8a8b1dc43bb861d104e19bc2aa9175229a3b1a257d0b100720edc77284af0a4e42f42a784171efa082431881fb160e10fc58644af9a5e0f5c69144278092061c1e681311d960fc43e98d828833061c1cb80490bba1bac37385ab063e1c1c3848d4f1a6215b41f883d702de05c42f28bf71a4a328465f910f079a0a1c35b8c89056223ca0c3c3970bbe17742d59187030e46042138419064e0c7c383832f0e12312c441856d1a9a05bc0b8820d194232fc11c8d4703fe08744604419830e0f3402484190262321a20cc1870832061c2d588ca884f461c0248187079a04c46fe44198912177437385ab076e0ed420c8413217a109a244c4af23a1061e8c380490bba1b9c41584890072071c0e681871c7e38d47048e1f1c7a3844143858103f605e43b8861d100e42146fe41878bba122401c91370802071c0e68049105615147798ed51e0600a40fc817b0eea1d540c391391ca1151624491370802071c0e680390092154409885448aa3421403c805b0f0212340988eac891b00a40fc8187091a1d5c2a8877922ed1e060988e4a8a8b421475b448d8e02061c3aa8780891317740248d7b00860edc1da8489091a104c09c8bf717ea04c42858d830a9612c41568544a24b0abc85f482b837635ec02183b7076a1224246841302722fdc5fa81310a16360c258882aa16342c41ef83f11ee942c66e083d71b7135ee09c81371af51f463e88f7507c63d62802c3eb1eb130060988d829027) (q (ReplayFast.packedGroup 6 0x1c1c381829d0b1a1a4c23e8d0f0aea0fb487840778e0e1c0c1478023053a2d9403b86d304260fd42e7428f8b361c1c381828f053a2d9403b86d304261722147c58f065e0c7c27a8503231a20bc24a820b0f9906460c883f30b9618cc27b41918e12141c19884fd09ea33246888d2b032216cc6968d290daa18b42e440218f020fd401042138c4617941478d24804715c42b98d4280431e042c980230042343c013829a804301342c981bd0f02008c66e90d32186166c88282af11c608441098021074e352462181531a3a21142618c82804301342c981bd0f02008c66e880d05b2008440490d32186238c1088d051866302403e83fb0e9e31e4031815322be33e21fdcd050e121c141aa8d08874f164c0de878100463374109880b0f9612f2109c053009a434c2cd9105055e238c10887e50b96173431186d30af6233c2de8027071e238c123824504260134869859b220a05ac72d874b05b21f2c1d383fb21e116f638387051a123fcc682457b8e0a03046a443fb8e061c1433586650cbe1fc41fd81e3108e46645c7830116cd0a6e2ba87070e060a742c6869316ca11f436983a92016160a011c593037a008c66e40778b1e1c1c381829d0d26123c09a8c54804701343c0859b0b26071486986ff0fa234a431980d700ee0a7414d8d4918c615cc01185cb2242396a03bc04d21a6430c620858f072e166c88282af0e12141c19884fd09ea1c140b785bd1a96064468d8749004230646a0857b1012422484c81151902018c03b47498e920b64844880d2132173c24e86d30d9516f602690d3218631040bc87070e061a5c3a785bd1902019c03b8c1900420b6440688cf0b9e35243698b6480ef013403e8d41208a15ec071880d18c60b6401180768fa31e0437f88e304221c140608593038a06f432546ff809a434c3c090c302f2238c10887d1101a0b64010880f0b6616c437f8c371a3e30343a7807d22fa31f237fc1790f02166c861804d21a61f44404880d05b2008440785b1211244141579099093a166c02b81352136321463386ff1889203e2c7882f18311f4602690d302f21e042c981c50fca1f442d88d408fa31f9402690d302f235042d987d08fcb18bc2bd47d182f2238c10887050b7a0304311857b1a8d1f3614d80448f03164c0e28d3c8dff018c82346f58e0e1c1436386c9093a0abc20346e1a0ce466a36dc6991aa1101e20390988c571c24383839919f9164e67a8139006e2fda2aac13919e9130e2cd804d101e2022147c7090e0a234207cc5710c4a172201bc1ad037e070c07c8593051e15548d5832b064e0b4c01b832f0e0e13f43828503096e18ac368858f076a16c411886db07ba331c6578c7d1a360ac4316821707de2c8458e8d1108be130c58f46db87ba33922aac28f0b2603e40e181ad038e155427e8503097e0cac19382d30c560f748c68ce5195e31f468f86db056212940948b7918ba123c37a46db8db21b94677462b87ba0fa467c45e58c5a35322c9c1c71a791556030916482a71c2438285e481f3071c2aa80f90b26345207cc555038e03e430e81c319ce06b465881bf1996054c63f90890e0a01642d38c05217e4264869870104220abc36d849d21b234da2c9c555038e03e430e81c319ce06b465881bf1996054c63f87070e0a18ac61d821500a21c040ca90a10b260abc3708d388c57071c0d681bf0386155466580f90c3a339c658815318fe0f3431541538e121c1402a91750562434c2c9819502a634da2aac0f90c3a070c0df81ad0e120c9c382832b0aaa0a3c16986ff0b36430c3c0870709fa1c142818c77184a016c3e68c850fa231f425b80590da2434c2d88c808fa316dc1e547cd89fa140c34b82b3220612e40cb8c7d042e408c640478180aa45d43a7819921a633ac677821106a91bfe14781ad18e2070c0988ca68dc312cc36846db855e070c36d8845185d1b6e07c861d21422114622446d88da1882315c32b064e06b40e182d5106517962d986208aab1874193832b194a33042cd855505aa335c15990a1217e065c0288cc7185a1c148c98b7319a6181c5b745558c3a33048728c75211215541e68cc68aab33048728c750e0a301485f909904220abc24e90d919a620b482a8c2c81f3070c0df81ad038e202407c8ccb194a33042cd86e521b6333a27bc62b198e16cc669446da0aa08ba07cc1c7035a070c40480f91a790d562d8862082f31c24383816f072e163c2b641538422188207cc7090a0e1c1c19884fd09ea05bc07c839902f2163c0c8856d0b2616cc0a98fcb0dca416c6a041798e121c140bc8ca719c2166c893909319d6188c468417987321c242838707066213f427a816f02f206442b685930b660d546828d090db6416a1aac575224e173436d8d4a83b735048938d0082f316340bc859b196a32e4317908082f33f2c3708d4281f31c2438280f902f213dc1aa821119ea11b465581db212616c489a446d9a4a30143c287d72132127468780590e0a15d484985e51f92188c36990791aa10d5627b870508da33841aa909289ef16642cd8cae88db1c24382846d0b62186431190931a1d11b66a887050db6173c1aac6230181076e6578cab19761b6c2f241798e121c1c0b783970b1e15b42c985b102f23f2c65a417982a63f2c7ce91031a31054e677802b0ae233a207cc0f919ca346c372905a81f3) (ReplayFast.packedGroup 6 0xb6c15b8b7107d20fac69e910f17ed03e6013804b1aa203e48c18d3c81f300846508d0f0b2e1b641f490c90e3231ac40580e3084a00ec27a4027809603e42dd85ad1a7a009c09183f50ee62fda091c04b01f216ec2d6802700d632fc0d9815317ed009e6a88d3d0db232fc27e83270656140c64484b905b6129415b8b790256009c37740f9809635440108ca109fa140c0918d3d0aee03e401588090c3a06c464484b90e9e448c65f41b1809635440918d3d004232842bb80f90056202c81c802300d6054c5fb8025100a06cc65f81b111e506ce0108ca11aa234f42bb802b101218742cb804d026a44143e48c6a82a701ac88b40f9809635440918d3d0db2165c01183f517ee018482483cb1a9a351c62580f9036e202465f861d043a01440cc41238e121c1c2c388772065012e2db804b22822fda025c3cd025e3222013d11918d5008e67a802302722fda011ccf5065e13f4193832b0a0606cc66e802300b6017c030805d189608bc65f8d2519120b4c10a82b10786354425f84a71639008e0118cbf205e002c0b88021194233d40d98cdd063e0c9c1c68709065e1c1c27e87050a0634940258123004e12d42dc904b05a215b40dd86d30df2162c69e8d47040e343c0fd8c1f15de0b7c57840279a4a012c0918cf5004e354436e84a10aa62e7a091ccf502623222025c00b02e21c2438383dd07a234f468785af0b0e15b2011ccf50366048c64480231a4a201c46a877f207211b2011c00b191233d415883270656063c16987090e0e054c01185b70536012c2ee89030ad90a6e0c7802103a5054e0c7802109fa140c25c905903a5048e0c7802119ea06cc66e831f064e0e3419581530f06200409183cd1aa20b5436e85a50566074c00587090e0e41642d6849d0d4a19346a785850ada242448085df120e093c42d412399ea06cc66e81530f0a1f5c3bf9039031e0c9c1978d250536048c6a6823108da43ac05f8c4a88db008465083d707ba0f446988d3d1a1e461c60e817b1a8d0f0e01087070e0a2c6c856804b23f50a6e0c78cf509fa0c9c195850305aa12d4470813718d5048e02c85a7031e1c2419783270e0a16c40cb82af0246101c24e846c824716c41eb83dd07a234c469e8d0f0c7a012c09141978b621c1c3828ff30da212741e183dd009634f20a9c1531a4a169c85f8c050e020abc10888451895054e1e68d510b4a0acc14d819702a635320d9c1b3039a34f437283e9222e343a372c1cd1a7a06cc03083dd1a4906ce0d986e5039a34f2372ccf5004232842bb859b0dca173440588092072187483d90e518d644ec64441b3836632fa27acd0f1a8e0084650832f0a0e0c7c27a8c1d041a108c0ff8b3c8707111c1c14b2188de124220bc15d0926125401f858b082e0ed258fc32906360a8a0a3c00b028e0002586c00721952bfe12486ce90bf0cd442f4afb8a821caa198c33906612be61b9871694e30bd482749eb8a6e305a4dfc45d137b0da42a849b19cba29c479849a786da095c80147578a6e1d5a4c8c26724b52606298921c92d7099c18392088e5b0dbc39643438686493a4b4c36d202524fe1b48607016e4722479cd4703f63372468c32f11a1203e16e880e905b0d24416487f90fe1dc42c748e386c20dfa468c021040d233e1858c4e83df0d0c0f748c980420cbc18f8257040d230e12b85ca9183093c06f48978676313a228c2ff2459112e22584512471220e1bb914e90f710e42a44865a13e0e32431c64108cd217e175837c8f5f1ebc146482b86c620aa417c35b02b920b617a915a8fa30d243e8482b866a49fc940481386763f7a407caeb18151f967f0814e8fa309c417a82a68f9b0cec8e247cb86d60b4a3c0c30503020aa23abc4530a911d2e5ff81608e93148c37fc5410a9d197e12b900e8c6710f473b400b8016225a2fbc53f0969179629f84b68b9f3c7476b81ff1c29172e1b68cec8b7b187c8c245938a7e153a2c7c1fb10f50e5e0fd804e8017002c1cb457b87be0fd41f58f528833150c285439987a20f746d4417f806205fa1cbc397073210622bac3e91b6515562ef825d0c89142630f917e89ef0d440c091b71fad0b6616c8fc2898709c41a891f0897b0d2c13092b280270ea4922400b8026002c03c449f84b245ba247c3490ead0fee122868687db127c3d943e189ce15221d4c08f23590e9e0778fc286630d8c1be42d99fee142214ec65d01de409a14dc2b3042e065a147c5770b95084e01c8fbe83b7124c8f28494837b150423341918a4649da0bcc4a31911054e108815280ef16d431040538e0e1c142dc82c70d9100de2f186250bed008601b8bf7004206ac2aa40278e0e1c142dc82d10da100860108cbe80471c1c382925e804300dc5fb87810b2600843bf87cb004e084c3c080210c3a202401183e10b2606f40138cdd0fca014c03b88cf1a8501de3c080210c3a202401183e10b36172c31190c10da601342c981bd004e33747ff87e500ee3e742d881da80ef1c2438286170dea352a013c593037a33742c9878100421874404802307c2009c3f288231a85009e2c787070e0605e2011c0210c3a20243bf87cb0f02166c2c981bd0e0e1c0c03b80270b1e008c0bcc29d0d26123c09a8c6a804705e42c7839702de008c0c8407780ee009e1098053051e0a6c01383ed09aa0ea214dc6df1a0d0a3e1fa85828427))) (q (q (ReplayFast.packedGroup 6 0x2540b2412582e20024008816f0bbe01e40ea40a58e3204943e48791014a1d2c0b0810305ba22d414f888d17fa22841af883911711a3622f864a814b1f243a5880902ca1d2c052816101530d4c86240a58abe00242b5817502de005c05280a902b20aac087868c90131d2c0b2851f0aca157c0b88009002205bc03c81d50bc2202429f846f09262f7c1da4809901224bc26e891e9013132445a47c9824a1c643a58308824b04943c8c74b111d049638c82f7116a1e4409288568f231d2c0b0879105ba157c2b588090c621a3c318817302ea05bc44088891172199c1c08cd50f7a0ccc7da81590f92420a404c37306e2220444288bd100f305444e48058a6220ba169c80505a6214c125886a900b217448a824d118d1d2e3a588b509ba224a3f2c5f91362086410b8e508f971f2c47b47d99112199c45a47cb8cce24923e4c7c903fe07f476c47c99c0e07ec70d47978f2e24dc47f866b12591e5e3cb88f90cca23f23cbc6670cda24aa3c8c0090022005c0a180a500011df61a58baa8ea323ec498866712651d3e436886f0cce21623a6c35917551d1e1a5826517551b6e3a3888885a7092412788d6824b0dc466240958db2157c0048173003615ac0ba86db02be041c09286930e9a0e2c1c4838705a60ccc04a88888e9b1b6c3a5c3070e3305c4004801102de4a9a092c01b00121b6c0af810702e200440ba8125023a222443988a50e32223417e87ca8e3303cc1708115060e3a0a36dc6db11421c64092c74b0a7e004400d91db024a03ea3a5c565002240ca3a3c8a50dca0cd4175837d0f763ecc0b888bd116242ac29d91cd111a47f4442869706e233c2394c6a305751c6645284c711251bd6815889c8dcb0d8c45e46dd84da4a6236dc6db0012006c23e810d0abe15ac36c86931112223c45c866d0dba22f41b186b08dbb05c47448011003611b408d888d1d0a045415b88a50d5e3aaa358c6b118051b6e07b88888db3482c3a546c7849e0de235dc33f25111ac6420874510bd1a962a192b485a7002400d81430d02041c352888900360044169811b19e605c40b786b1050a31b41588c8a8d63314c1588c4c8d4b2234169c32502e2004400d817505a51a06004801b02ea05bc15282a30d0a042233bc259185518c60a1870306b63fb2169c2d316fa0b5215dc26d057517ae35f84cc8b9b10ec8eb445788ae26d422289ae88af116422b843f138109be1378e631cc235bc0688ddc8b8f18c44b689730bde25da2ddc45d088e2a8a2dcc087136516be1cc8da48b3f003400180a68b33146c0478eb48b0714e422183bd086507b60f685ea8adb161480d45538d7e1ae40d844fda3da001c84244f5867647ac1bf4151867202343c88150884f1504213449186721f94198413d892a04f424844cd8a861caa25fc3350a3a4a22253c1b70ded120e3b38fb51f863f3c3874025804a01343a6910488ff02cc434446d8d622f82212c0670791101e2ef864887871d1c3e640fb8a7e4512005c00b01f509ce0058272877f002c26642d180163262164c00b0d010b1e0058cf6834f002c0d342b380161aea14dc00b13250a3e0058c288513002c61e42318016428a0d9c00b0ced06c6005856c803b002c00e419b8722167a0cbc34910c905e6819856107fd05762a186af0e55054e1b0879721cd048e17c904e824323ac47488dd11ce23c41278be281f300e41d94095804202546488c9d0512314204acc65050e0a2c62b40579512276c51f928d14fd014e03c803502b900ae39487bc804f009c0158b390bfa2cea015c6070c022f1a013cbb3166617fc5d8402380a600ac69e80271a4a008c1ef81cf17ed014e0158d3d0046015c0058023004e34940158d3d00a6048c38487070e0a02546a685a90396337407c856d0242248a091c6eb09423542090c49d0e0e1c1436386db124103e62d4802119421c242c385db1a1e21fc6a34095801617e40c7802b1a7a009c69280230e120cbc38383270e0a072c66e8231042e025446f8b310bfa422c5964053805634f40138d250046014c6a680f90fb21e1c0dc8cbf00b2434c0e58cdc81f3426402bc1b9197d014e0158d3d004e349401185a90042328438487050372073c0e58cbf17ee33742d38059213200943ec87870ea2066472d821101ae186431e8d308057009c692839100460084650816909fa1c14281857707ba00ac6a680531aa212d425086d917462e7c1df82ff0bfa180c2e38b7080a700ac6a680271a4a0f74011870500ae014c65f80f90d960abc1648179080d03e60138d25005635341ee8599093a03e484c405787ba16640108ca10aee1b4c37485cd1a9e202c40490392112233402b90eb18d6322462580e30592018c3be8121197e12740db80f117ed00ae0138d2507ba1664011870709fa1c14281802b197e16d4091904b058e06dc37486d117ee353c24e80f121aa208a091c00b0e0e1c240138d25005632fc84a85b502e20f742df802305ba13f438185031aa212d425086d917422e7c37786830cba13342c58b59173a343c23f8483107609b417f8b7080570f740108ca10aee01640918d5100564354871412380b2008465083dd0b3215dc2d886f50da6160c0cd8809055e42240cb40f9804232843eb880d051e18946a3404b80c2441a013c04b1aa213f4193832b0a06009c68780f9191212e42529123197e) (ReplayFast.packedGroup 6 0x15600481b0803b002400e401b80aa43b2008c12b026e3ac2004c09502c600240b78173014a0d5c1028155012a029c008801b02ca496c66e8e930236227475b838502523c3a04ac009014a02543a3888f0012235c05240958012029404a800911a9025600480a522361df4318887d012a18c4004817302de3eb409040959232025445e88f4824b146427a40198a7e2f7a004c01904ba0022012c53711d10026004801904b6223a004c8830011005e2f88fb68013006423f802504b600641ba87050c62223c00481730022005c88d889d04e6025444088b11172157c2b5868f0be21f647cd402588fe006412a8024812f199c77740258c62009400c8125012e008c0ac888f10a6213a0acc121001205cc008801704e6220445c888f116222d444486e50fc9049631880250242050c2af80190aca00240b980110ad605d40b78017043a008c163827302ae056404a868f024a3a6c7a78edd1c463d2c14581ff1189049644782f11169048688d887d118e245442e86b51231009612d80198dea0984012801911561bd4318823b024a216c480890d1216236c4838c9702421eec4828fb313d5049631888ab004a15a42b286190476049423f817105820e1c4768939126617fc1728f4c870f1d34288833b10da2b041bf865d0f763ecc1c3853719f646cc5fd87270d2e189c3798930870f1d3419d837f0f861f8c2fd88708583009445581250c6211fc0b8874d0dea08ec16e81cb07021eec3de8fb31f6a0b0419d8c23104619741c38935189e249c4428166870f0cec288853719f646cc5fd87270d2e189c377893082e322ac012891b02e2245442e88dd06d214442a842c191da24e44f58932824b18c445580190dea08ec090888e804b009400c88ab0dea18c411d8121024a006437a82611201049611d86310dea22ac00c80250242223c008801b07160e240928869023633cc1588c8682e31bd431882611231048645c911b0f92048428c88851131048619d837f0f7a3ed488d8ac10cba239c0aa80a310b202543a88c4f0f9500960b282610de9006637a826102ca0abc45586f503e218c40b8817302de1a0400c82dd0716072440682f7039605840a18357111e0e1c2cd8fed216a0b040908f071b9a3e5c7778577004904863a787970242434436d459b97ee32fc41b8d3d1a9e15cc012c59b00490e1e38283731fd90066340838702be223c2b5855f0ad2159400c884f112622d41788e64870f15a42b2856b0abe006488d888f070e0e244378893109d1a0637a809505f22194340815511cd22f693889169157098c37a489d82860d5c7f648858146239a37ac84f0ad6157c2b4856500321bd41c38389112621be6248c4b1fd91bd644786310476236437a871f10dd1bd6372837f0f763ecc45e86f51109223631f8e7690df18c4427888f1172221411d86870f861f8c1bb8269110222f44258899113a0e0c42288aa900f199c560421d900e18c411d886f043a223a2fdc383125108761ae85fb117a0dcc427889311b20dfc3dd87931102221444681df044617e4172821c870714441c1486f86ea22f2403c88f10de213c4408807110921be1ae825d0c62236411d837f0f763ecc43748e988ba1512473c17302de0d5c10648e184ee03b246fc5dd24691c4628c83f909d901fe03f8415073515c612c8fea89af0d1412584d70e210e661ef8398806f15c401b48d185c242aa2c9c51f0b2520961a5882491430dac538487f8a3e2c822bfc5850afd21ae18f88d0906f008465042998532055c085421f867a087a3d4c2e30f5102ee1b880ba82b7050c0ad421b867a086a3f2c24b106d1d2e1a28c38834f0be40d3429380420a4a0d1c36b03451c0e13392788cef150c2a9872e8b970dbc917447388e6124a293c1e518bd029e450823b0efa029a1acc23b0fca39f410a8f04824b05cc0ba870506de0cca053c0a7114205cc0b7823b175608247d6835906ae0214435911b123221f428e89b70ede21043e3891710ba1d2c092891485a71c0c95b40a78cee22840048173003605bc00b823b0b960524169887f1232237c3b788411f8219741048fad014e23d4083928d24e2243c48b8527012a3ee448984c51221237e28e817302de26dc60780851faa23d2169c87f05a5172e450817102e600440b7823b11be0d2c2e590a50409237e33b88a10476235443e467791be2282169c16f06b219dc16948df8476235e88d88d586ae2eaa452c3750665228611d80a4812f0c1404a40298052025c8434893913a02dc442487f84ae1df23a5c24f048e2372318c89310fe1d2c1c3863102c5224e43f816490a722c41b8837510a6093c1c087bb1f6622f4437c86f113921fe905887e843b05c477b8f4d1cca0874442412186ee14cc29f812104860e043dd8fb31162305c45e429f853e0c2243fd11b17fe223a439c5230a9d1d361b1836111e10b4e11d874d05a521be7d088b08aa311742a8486d8a2213d2435d11b11e921a60b8834b070e32fc65e8fec90cb05d40b7835105451a061a882f90d01214e17888528e33197438c485982ea05bc88a4857854a0a74151485385ca2422422c54117bd20ee2a0922a905f0cec63d870e8d631ac41879298904714448d4480d8abe15ac17b82ff0d1d2026932837c8f930d7c446479186c22fe2052c0a5109d1c6607790b2814b1c643a580a5060a)) (q (ReplayFast.packedGroup 6 0x2aec9388a468ea3255c55c86b5252a28622e6c95713c60bd43a88753004e17323a9d0730bf2255c2e6ca3115762ae45408a9f048e02dc2e6475192ae1d4405f8027018228c48fc8a9e8ea3255c3a989b70ed61d743a8475392ae02343af475194622ae454082470ea50b1e548875105ea278c16387611076097c4ab92450eca1dbc7d9884115762afc54f8fe5237e291c315c62b14b91d86548876112ad1df61a5826524b51d86922876b0eba023c5188a9f016e10f406d807515010b1e548875113c60b1c4ab92450ed61f843b08a1919262a7a3b0c48f148e097c28e834b104a079433b82dd14ba09b489f8177040d0b1e5488957058e1d8233bc34b0ced1d8692287650fce28c455f8735153d0b1e4ab8a310ebe0b1c54f475f897a28623a8c95713c62ae49198a908c3308d495d45cd88b61d42141c5cd0c321fa418582828eaf1c840b047558b7e1bba3a9c07524c51d4603a85c50ec11c8617a815f14dd18162f78519191e1f743f08fb3107a233c8f140d581aa3792293c601016e42ea208c2590a4d0f862fa8091107a20fc3f087e307c2104215dc3650575168e30287210b4610aa04cc7d50ea602623a7c0a304110c5624b8085073e103a0f9cc0f0eda03cc09f836704da0b8489f81f306291d3639a87198fd640aa2b4c2570e3115961a087548a67111c2bb42f585ea05921c3c35f14b90bd655b82f50aca15a455e816312ae2afc1c3823b04ae14ca2b4c56505ea058c4ab8abd14622ae455f8247070e0984299cab908ba14443a78a190a660d142f8906b0bf23eda2b2c2f502c62afc133838797921d4217acab70e9a058c4ab83870aca2af40f282570a6e2ae42b487f70ff23ecc7da875f06160d043928a4711520c0c17a87568ebf313c62f8a908acb2af428885648ad3144429b83830a9211745d84565946226fc55c43878e9a058c1a6895704ca0e1c2938abd06da14dc54885690fee3ecc3af8a5d236a159455d475f84ca2cd43a84387957a14444ab8a31070e2a7a3a6cab712ae14dc3a68abd0e9f28644748ab88e9b099c0b1874f0e9a0b741a690908e9b0d343a88957166a047c3a681311d6d1d3e0b1834d0e9e49ec3a8475795761a6c52e474f8e9e1d4626d8aba8e9f255c3a683071e1d1d3650c823f14611ab63568afa8ad7177c2b586f68e97001c1ce474386a206041388856847b0d8c19b902b047a3ea238cc3031151111622285448dcb07941ba861104b208d42b846db860225a236bc2dd20c112be19d91b51f4e12ba358c1e504aa317a347c25d1e551a061a7927a8cef099459a45298672471223dc58b07610256294809508f519d634287d08c631acc35480548c570bd445445eb84da0b8c072455f86c24a421c9c2eb0d61004e0098393115913b629d8878882f105c28544d783d2079c8d343958be2135a1c9c4d911290e3e306815c8203095c41640138d02004c080889080270e541c7862b0a360e4c009885087272ffc45d438f872a1b5c1ca874310c1004e1c783930025075e0eb838b03a90e5644d86e50a7e2f7c44a84dd10a2057c45b85cb161e22fc33a8875117622cc37e8395072604fc28e86b50abe13b442387e90ede305c31889b711ca234c042865e879348442f043a99f6a1d9c7e187191f81040644a84dd02010e4629f90d082030e4444a810111362f7c29f84c7114d0e4642888b3116e0ea444a8391072601d42638677117e227c453922f02ba0dd42fc8887016e23043f6842e8753116c224891c820310041d481010db6118c29286fe87370f1c1e4855900060ed2080c3a90d0241342a0870508021b6c0a185250dca11bc285920b020218341cd800d002a1d2a080c705028614942a0846f0a16413457d85eb0e2e057435c8317082e040c08080fd0d1e156c1ff800d0e97046c81984b68d1f1a3c3a3c3b510fd1c4603590328d03229c263889487531c441d486808e231c444284743886e219a388c37702c2225437288bf117613742638075116e1d0c38882b5114d1c4644f83630df60e5429e87110e8a217c4454743871e0e446908d0b22522fca37ac3b30762000c8b846e59146134c44a46db90ea0ea644a8851089e0ea236bc44f11291a0690588748cef0d8c44f91e30fd618c233ac53d113d18c629e8391072617f43af462b82be21d21adc35b23cd0ea61c7839321f2146c1d446278292058230cc5fd089247222fdc2f10661172608190b28b73093c0924225833a0bfc1b88c9b044a08e22cdca35016e2a8a020c1550082043201ec1e5063209dc1038571007a00722bbc38709c224fa2b5c263030242b22b4c5190ead15961a587028abf0e4c1ca87b08aa70b841728b52821332dc921403b80764a74084455184aa2bb223fc5d703023eb40c58ad903d219d402a43bf8a22472c8d9438786d2111c3038c2685a3143c3ab42c98122077c11f87430e9503260ef823f01910b1e11f81df19261ee43a542c1894a128475d42b38b722d6a14dc1371aed0a3e40d881d1f663ed48ff41258bde0492145cebb09423afa0cac21500a20652139c28b04e50a2632686d722ad09ce84b817c843b15dc2e44009801219da0d9c0090aa506c6004862a8173002405c41a780120efa0bac00905a105ce00482c882e300240d3416f80120aca0acc00905350486004828e814f002414440a58012204204ac0090365) (ReplayFast.packedGroup 6 0x7a410340cda556033406b80cf1ae503563e5887101aa39720d2c0c10f3e08da0a3c2871d2d00f60d2803d028e0cca30cc36d04ae07941a5827d1ff618644d344058afa1012437c66b15650afe15f886e88331c1420c441d89de1072445c54323411fce2ae8ffc832b085415887f30329222623a86c8910f060458f8fd6910b11bc443888500f11c7688c871c910f00e401a84929047208c30d488580ba01848ed457789b615da0d4c1a9096d1f5627884ef0faa46ac25b4117813a055408b88e09053076441481d0910706140ea4881955202dc51d487d8ce612e243cc79500a921c63e58e768107020c8a94673a30612d2032c06500b6076214dc67302720a6a3bdc1450ef521660c08d0d1fad1f762cf910681071f7404146c19af64a1222ec0b71539020e2a3914f010609941a5845d071a15a61918c5f08c2217222ec307229d03468ce845d1ae603446f2445da33a032c0638d628107453c2a380830ad221d422e80a308ce16ec05e445da29e020c2b485cb018221d415a85470d82117423280bf1e5639dc438859b018e216243bc4f10faa474c25a408390ea020c051914f06960c1c8b0838c90eb09848a74083a29e0d2c93d914f0b96151c22e8465018202fc7c580831ced02f679592a50f9602f473b45538a064ac419940838b36154c05b8874803b007404e80828aa728ec51c8a25146a154c515487188ba21c41238e751e5221d62ff8aa890e32a8c2998acc90b328ec51c88590c0a28b2437d09d00a90b1e2ed82c690db02dc552463784da03cc31b486987ea0fa46d3456b860a15aa433c46f22a9219653580b7144d21862a1922a90bb098c92b47b18d161ec242dc46f096a01ac8684859952a28ac4df8a9a90af16b425d4855848627c2429c665158121467d38c968d4b090c47144318bf210c22bbcaa515a215dc51b44cd88de150c35786a5099a3f3425a46318d6618c2414c5890bc103367958e5d019a36722b2c8290aca2722427c33b0672250a389c1450e2520de42a894101e62652413c79f104707a410547eb8e0a0794452464f85e2193a3f4c6b90e0a1fa413e909d03651fa62ac855d0ab609f483e42e98fd60ba43f48b6a8eaf1d5c55848118f3e1c5a406c72f0e2e457465947f1849e090c5a147eb85d21faa08cc119022e00723f7c18104c63eb23f5c2f105d62d423f4c2ef16991f9626d895c8fbb14c48fa47d98f9a26923eac4f122e515964e8866d132d154e29b856485d30ba42a9429586520a523e8c6c50d7a21da102c1e504aa08123e5c7cb019e031c71c47cb995a3caa22ec45d17291f2605b8e768f873b040978da28f7311d425c47b582f2142a318c46f034e18c43d8c3ad2491116622c844708a62e420c1c1e504aa060a3cbd02f2326400a00ac01508ee469a0c1c35703051d862998a9c813b026c04e475f83ca096410247578cda199452643bf9292252c1df895c8dbb0b8436e473d8e7a155a39dc5470e6e058a27fc00f00060432242c1271d350c3e71b8e27090a37c2072c2ed17b603943b3830f09fd1ce60b08737a41607ca367c15920e9027604e801c8d4f1a9c0ba46558caa03a41ce468f970e2e145b4467f86e2484a330cbc7178a2dda323c8df02b118e631c8b39049a2b6a31cc247047e2c2a315c59f21490a3e147863889d7191c880435d86ba18aa1c3c5110a92405440142f589d6465a163c2632429097e12f8091011e27ba12fcb03011a28020f9cabd0cc2097c33f81f312ae0bd41638a1912ae09241c38ab908be255c54f8a8108861a3a1c3c2490e761b3c3dd8fb30e710b1e50c833b04920e1c3e087411076150491385f9157217c4163438786fe1cdc23683868ea714543db466184be19840f9473787020bc455d425f83e619fc39b825e8cdf14f443c45e98cde209c2f4474b8e0e414239ccabf1f422a7a39bc3770d620582163c63908922a7a12fc1f305ea19fc12f895706ee0b1c0b0825f0e6e0cec55f8abb153e14f417884af10f24ae452e473784be050c12c873b157e2a7c29e85df0e6e1f3442f8a5d02e2291a163c73b0e720b1a39dc363157d097e41d825f12ad0b1e19d837f0f7a3ed41638ab884bf150412f4739849e2ae212fc25f15711cde3dd8fb324ea1c9a33fc1f31462255c1218c970f821d7454f867f1501191e40a86468e431d2c1db466192ae2a444258a188027004c33046cd80261cea323c0130f6918ae00987f08aaf004c2ab45e980261fba2e6c0130e6d0d760098738858f313c548425f9522093c19d85190bde475427a85f906ba1c5a0f9c7210eae173417a85e9058e117c4ab89e303e6097c5408a9f0ea601d422183491b8242440e7864a83e70bd416385cd0bd2117c315895713c60d1c28e86fb091e191c3b5875d091e20ec12f8957157e2a0450c8a47153e01d4046844301b602bc93d830706362bb40f98a5c8c8f14746078c3f15d118ae12f834b104a079432581c5040d17a616382f50b9a278c3158957108a1b3422f834b04ca191c32585a90c4217a410381810ea51d4672c91068c57117c4ab88450c561b365188a9f157e305450c462b84ca495a2e6c2f513c6173455c875112ae1ad431586b520e6109c30a8a1906da0d2c412825703ca0bec0118cc30d9a178432b83331a8a336c3178d3a8c5728641a582571092211c55d8a9f157e1d4c8df862a8ea7))))) (q (q (q (ReplayFast.packedGroup 6 0x91412189ce84830764120453585ee490a287c24d15e90aee08a82ba8017197400543e187c2454a232c34d1321114e08a894a87c308dc1d2c4c50e6d0406080894885a32e1434c8b6a857b045440c869914c908de2a3816505a20af42e5823715350b4615e8009074a0b4411b8537152a284c4a888e90d022a621d2c54705a20db41f082bd846e0e92101c5f304960cdc15e831104050f8682b8702852709743078c6e846f151c0b283e108a608dc2a385cb08ca143c0488293070d143e00482370b963f421f0c2370a8e0f840b244659302058a225c5cb02c908de11b915305a2151c0b2843f869a49ea11bc50f046e151c0b291530ff23ed44c08009087d024e49d8093128908de11b8e7f08a6112a11bc50f046e152426d84531385112e2a485370ba100f6010803c887f0e1c4018fd0887325dc4b389650dba25c2101cc070126080a168c2d114560b4421c844b0a8e119405f8a8d0f92254221cc2d1229e10e400480bf151a25445098a9b016e08fc223854320d6223472e443985a22a3429989508863181c21f8c2685a30b44229843912a50a4e287829287c3172c3f2438789b62b3a168c0090ad2143c8a78431070e14d42e582d1169618641f08ae085a315a40048431070e0b443fc8fb51376283229ac569001210c41c38a0d09b62d1c8108b36870f262c4b183870a6a260a218c6490ad210c48a785cb0b76002431b8ad32042288a324c5690862453c2e585bb0a66002431b45bb92c20024287853706d2309c303896f070e27122bbc09116bd10c68a785bb0a6a08dc3fb8fb30fce40ac2bb87e50a8641ac05b84308aef15dc4b04637942a487c55346219596200c50e46199696200c57045d189b62b422ddc4db154916d626c8a288b23136c26c8a8686b30d646d141a9835212d22bec23f144515b651685fd147515a68a78531a43a14c48a945539102258200ec231003911fe182847e846f143c43d41d983b208da22bc5bb08ad154619f8636852b0d4414a44458a6a1112295c3370ba10efe1b383be85970b2c5cc450d80121cea234c1e50aa1100e373856c87cb0ce440443bf822a1ca21d2c4db152d0e8e1b0836314750d761d283a306b90b4e36b837c83cf079c0f483fe85270e1c40185f509ce468a137c9c1130617fc4e34237846e2c941268ad4846f091c11f8af2840b196c341805483b3093c201824915b906560e18590819b074c8b281d88013151c8a7819504ae00240f284688013453c0ca82570696496c0ca8205229e151c1f2825706960db41c681e5001230c414987990199002611b8195040a21848a780090a8e058c4c083be846f065494a914e840b453c0ca82570696496c8a7854722d2453c0ca82050a8e0f9494a834b06da07940049067046e1fac16983be840b453c0ca854707ca45a446190710b6a095c1a5836d071a07942a981ab040a1e7c30b87050a861cbc3f5815b04dd00f60f2803c877f257c1df8960899715f418e419580121f942a38163229e06542a3838584ca0d2c2b48702831316b425a400b830230d40c481d300be002c04d8858831300d458f8188832b02fc004914f04c2151c22b84671e5639dc0ca836f0995065600483850a8e0f948a7916908ae119c73b82611e560d2c92d8163175a0654265c947018208647c543858896453c1a5826100120e141c6836f0c310e162a383e50a1a112c8a7826100120d2c1c28163099611bc29586210c33186428789508c43150c39787170832463c41344cb8012132a286c44b229e00242e586190a1a2c3c5a740ed813a0554076461992b6251c4de896088b31af413c4251a07e081a066c121046a1d7a004c0cd0012151c128841102c509468a7834b0012209412b836d019a2f3c311821106ee07c424288c30a8e118422c83cb1e563dd477e82510f363012242c1ab24a10336066914f0012095c0f2854708d3317c0b140cd8a8e11948a7800904ae1014066836d03ca0d2c833823711920cca11bc82506020d2c12b925b06da336411b861884df0c0412b81e50696336494f820a819b0d2c12b840524b607941b688250602154c83888c30b6a06dc0d5826f0f3e185c3828543019a056c94f43c58c022f2a1acc4851d8106562a1880c81a30d644d840cd8e5e1fa438b4009801202fc8a7854702c609841a58c5f01461d3c191838d0386034205ecbb71686181c5e54009817e151c8a780bd069621d492d800906ee07c423086230c9203340e781bb1c2e116473b8f2b1e8e3bf40ca8eca817b453c1a5887524b6151c0b1800908d2112c05e81551d4a02fc225854708d23e2c79580cd1cee385c765859b025218b47a381cf1f0d0afe35e86c5057d06ce44484ba834b21b451b4009817e0022041c5a70789002643a914f0696496c04185a910ea453c2a381a50c7a002431081e9229e0d2c10381c7019900261b786090bb600220d2c86b080a0d2c060861b06de06940f4838d0f96328c0d9408390ea453c1a5925b010521c61b780088107151c0418162836710141a580c108ca150c1b7872f04de4a7c3f4408390ea453c2a38083034a118432541a5869603041b7838d034a070c3cf4083810606cc22c85768367453c2a388750f96020c382854306de1cbc30481b3030a08240ad846f13351f2e202834b01821194382854306de09bc1c681a502b60c04958909c8f3f) (q (ReplayFast.packedGroup 6 0xb0c13e8b868d8f0d7c17286c68d7f096c13387cb01661afa3e5cbff0f92096c51c47c984b60984506825b0f92057c4a386b513b11f2612d826714691f167548ecf0f4304a47a445118a2204e409b8d748a2335f409a8e828a1f143c2884757822a2982061c0c319e51d2e2f782d8856700e41db400980120aca36ec00917491afe00489848d7b002451946a780122dea323c009155918560048a828ba3002454945b58012297a2d1c009158513b60048958886300245b142bf8012286a08bc009154101f60048ac480cf0024563406580122d6a01ec255007a3fac1ab834b02c100f6234807d0b46050c1ab80650ff600f2032c5a300ce019417f8469214a018c02d815506b1019e1b8835703ca050c3a592ad0ff605d2032c46922f606741b8853504aa168c0d1806503e64ab42fc8067022e0afc19a82eb09da2a6c56992a915990afe53c92ad0bf210c45398a7514d24a3c7f887fc822f28f452883631496293c2dc8a4080cf25344a4895d10562582032c5a306ae07940a1818308d201f412a92ad0232429c08b805b1ff2081c03281c506b101960338065057e12ea2d1c62b08d1164625b9143097115fe35f905e8aeb1c1c38480548a9304bc75b45458a8a151e1ba91948a8b1a9c9144537862e4582299c0091491133e5298a6b14f229cc1b3926e85bf133c53b4025804a2ad20fbc35f05be07da287c50f148a1994527450f8cce21ba1bdc37b0a1e2e22298c3cb0d7914463ab8ace8a1b15244c540b3801202ca26cc515211d133e5348a6b2042283a1bdc24f04922c420fbc34106f6204c27281f6810f002404344c585c61e8222bc57f0c2910fe2ff8e7c87c317fc3038bb886d340c41e54121823606ca004c00922a500965578fa1153900261b4914f06da0d3400487030b210026004812107c21c2c26284d90a1a009450843e187c2453c26c8591161e2a221f0d14f06d210fc4cd4121824214dc262850d07c225144ad84570a890f868a783e10a221f921f0d14f07c2133c83f89ca8a232c3c4af4121a29e0d341b4927b0012174201ec1e506e21d2c090825903ca0dc42d1803d040d0da62da83690a2214cc26c8a7c8a23002426c8a8a86d300244b084c50a1a25144a9823d129a14c44af851106d2253a26dc09d1fd511764d188971339111e0578468888b11744aa4237927608dc4ec43a58f8a257a1c3c249049e28721c1c5690e7100268a785310dba00248a9834d24f60e9426d8574801314c40044237816e277a004c445001208dc3234009870600241c34383870611162e58387898a07ca1c1c3a5070e0e0c26d8a1f088a2a921c1c95b1592488441f87e307062a8a1d2c36f22a60d3438185310dba454c22388610749111e2a384470c8f136c5264447967e413490d85f90fca0e1c37d834109b628dc5528a63143e111c32347c5947202dc55346158c2a274a347c26721b9191e13683650d1d117622e8a2e82e7184c0b986470de51a3e05b81df047e0bd617a91ae8b4709648014499800640b213ec27d171a1a745b6443194ee20ac56742d1893210c451a42c38e3e1a3a13ec49d05a103ae075827c8083010408540e58672039215fc2c3057d15b61ab848489df13bc43b41458a2a214a00ac145002909ce29e85a2805b00b41394431893215b2012ca8915160094542436986d210c23d7c52b15391ea687090248c433b242518f728b5f09bc30385fd130d005e1a280168af7188454a42978aee0a5c5094575954a2b3c50f84451591151e2a381650aa608da1ccc5af0af60e642ba47619d96128c7ba473b9d960b361668f468db70bdc5f641b3836612da2a9c3490db504162378104846f131411b873a8933126430386011599126624c8aa8846f453c2da8553046d17662ef86f88aa7151c0b185cb056a133c3b04237a29e16d411b85b50cb2136c4ae8ad10a662a9211bd153046e151c06080bf08ae119c73b8f8b0aa6181c24cc5ff154508de2a18705028608dc4cd846f0d42040c3c4849907fa1a2c43841a9a03a06a217cc2f9250d081632d86af071e0574304820500aa1764377476192aa1d8455a46dd898a143232cc3490602498213ec65904f91b3e047808d15cd1a8e33289f486b335ec1ac468f85a21a3a338c3cd0ded185634e89a48aff1a6435189a0878b0f145dd44eb977a18045e6433d8bc613aa0fbc26d067a1ef40fb87a3255d14b613683650f5d07de37d87bb0f7a1eb47da81f689c715fc322428186821bec1404419883221a436e441987c60fbc1f88da8863336ec1ee8db08523010c1da428d8a320e5208ec06b0239087e001810683eb1ea439241ed88de10620a7c35f066e0de43de813f01e609b43d18767029e052c146829109c607fc0fa821e821f0dd42968615021e0c64338817503da0152338c67120c518562b086150d9d1e7e17283630f891e6e21d840c8177099426581e506963fac31588c90175125628f849489070d1c241429d83023f5c42c829d163d05be0b78be08f33394c89c4425884a0f1a356c60d0d591b961a586e48e5305bc399403b8076065a36ecf5b07d636ea212c4250dad16be2bd85ae8daf16cc35ed02f04651a0e0a183570fd51a063578afa84e7160413946498c9227cc07b89fe8c9303cc07a8b5c8c6f045452b4619961e07ca307c2eb066a0de22ddc59b130d15a608a8a528a93) (ReplayFast.packedGroup 6 0x201c53f87c1147e1a843ae808501ba29f204ac94f02ba29540878a8700ca29ec87c876b0ede1f8442080950abe2cbc5958fe5162e13e46498ad6812b47748f990f90ed61d7404780650012080c5988ccd0129080e0a4810f150e01948ee83770a820dcc3a48717203200bc525830d165a2bf4176879082bb0ce41af810f150e0b9c0ae824306f21ef43b390f914f505760878a8705ce0d7c03285991651043e88d820723ba054c1038a8523ba1ab4292846d0a82153c0ae8069228d025606e8b9a80cb0024545826b23ba20ec542824b066e253c04a8a890be2212c35a8a7b13b601940a987bd150e3ed410d89ed211a28fc53f865d0b9203962648a80812b09ac8ee883b150a092c1ba854106b6406438b872f13b628fc2d88613040629ec0878a8701ca025453f426b9422253c8ee8207107647cc17b89db0d0609ac8ee8a851512093c19d80650f7a1e8c7da889714f6054c5d680a3150e03bc17889ed14fe1a8490042f7a3ba081c8f9883b129e2a141278fdd151214746718a3e840f00245454065a3ba1b1c1c08a5505e211b45434009929e01940048363142229f468b8afe80cb002c004835306c647741bb894f150a28444258aff14f61eec7d9806514aa2f9400c873880cb0d8c53e853d0016253c0048a1115fe1eec7d987270bf2094c5148353150a1a5c1b8806504ba0674909832903d63f9c16d406586a648dc542400b830a2a22004c1851512253c1a9806513b600245428a7d0822094c514400980ca276c0a18023129e0d8c103800914aa3f1c13882f70986302c081865d00162b041218a288017145428c8b928013081c03289db06a61f3417287bb1f662f940048a8514f62a1c13185190bbe0c14005882e840f105c51f4065882e253c8ee83a914aa0f9454383a7092e019413185df02920d441829041186a0a7402f929f040d0e9e1d48a5507ca2a1c20b835306c60ddc525835103020e9c928830c87cb147419d836323ba0ddc17384af07ca124441c8c730a761974077873921662e5a1d4c529082e253c8ee826309f20ea454385df0d1a01960328b54875313e42fd836323ba0ddc3dd87bd1f663ed48f08fc10e720ea45ab4529882e0d4c52584f985ee1d0a24bc45f10b9105e0c28a89129e105c514825314f9105e88e89db072629fc1a98a8506c6217c3de8fb506ae10440f2825914f6094428c91a90cba15c404d90fb092d0d4e1a98417257a13e45084417929e2a2419d92a314f90d4e1b1818506a6093c11143538c460d8c4dc89ad0676313c0928841200e3ebc3a2803d06fa0b9452a400984fe00241b182f1107214941a9814300460ddc39c853f14fe040c237841685c71b4c171811f0d96451c7694065867226a43b387bd06c62bfc352851b0a52295435d8065162e2b948f9803c8a4f2ffc53344f98a5629f2272c67d02c1131627884f887db24f42bb89f2852f1b3c3ce4093852e024c4a843c18e162ffc03e42f58a46491a0c2c6d9248d007e1e0801e82cf482c38a915102cd057642286ad0a8211b4292920b0dfe01a417a8a8880d348ac38286af02ba08141f6863d0c1218fc03490cd0dde0054842811b03aa01ac0c6818510f10bd6236811f05e90fb6357815d097612e431e86090c7e40bc8a084750dde01542c681d485eb21142a0922b08da2954172835f0e6e16cc53d833b0df602fc28c894f145229f412183f90a7202dc1bc8e4718420fb43dd4153908a054a140c46d14aa0d7c5448a8514f616e44a741538a4a1bfc231920b02a6149437f843508da29541af8a29245217e43588fd31f5e0dfc3e08a89150a28443a08fba82a72a144bf82110a4a1bfc21a846d14aa0b941af80bf1512253c53e86fb067602dc300873f0cf639940a98e5d05ea284404281dd06ae3182111ca89024a29ea0f0c12512b503c61a78990813346347934071816e325c3e087410eba1eec3f3879304860d842dc85270c02112446082230b8210bc33d807103c20264078425390a240aa0efcfb50be21edc28a8a7f09ca1e3419d836103be483c14080850d4228fa015c363005506a61da8253076501a62a18069035203a408d42e385c647645d142e38d321a745b9403782f607fc3ba8815006d0ae67df858b014a121c1fe83b484db1a6c1b386fd05c609b47d987a7098a1eb439182b90d7a1afc0ee9222874f147419c837f15821ef432e8767074e1e0242cc6bd016e045a15fc2bf047e1af203ed24700f9214e04384ec905740342a8434d860e0d340b148278166256a207c3f9087a103a36bc6d7228120465e58bc516fd1fe6505866b14110d361a68968878307c43fc83c1011a27f23a3c7fd0e8d20362d0913090131bbc0e586f28023004474081311d151ff643f804321651f8e52580f30fc51fe62bb83c08fef3adc0958e928c9f093c32942318c9e26ac17289a081cf03ec07391da840f06041038aeb208608c2015c33700560df2261c2f70985144608f91470a210c6618c83f107de0f5c6d9431986320fd41ef8f6e8e7b193439e42c185823d0a394c3730e511fa618b910c8c6f18dc54847e58b1647a226bcb370bfa2d22196c32d09ad07a62a0832303ca07a440891948b670f1c8e885b315f51f8e52580f714090436237847702190c4e34290b2861b26d459682431705054e189830d02a6088a3e5c3050ded0b0e1ef8f1c84fb))) (q (q (ReplayFast.packedGroup 6 0x2219fc3d900110ce61eb8008865f0f54004432d87a60022191c3d100110c761e7800886330fd4004430d87e6002217bc3ef00110b8e2e1800885c3171400442c385ce31ca15dc32f06590ae61f084ea81cf14fc07342b380d216ca028c05110190aae2568654854f161c15942a58a8615fa082c1051ad10a8e2588852852f1474241414f85ca053a05cc5750171087e2c38290801f003c10f4281961a281a0ecc6190e71070628f853f072211bc85985b7092640cc00182b880eb1ce438d81f280d31abc2e585430382112c2368681246248bc1918325050214940348845099a4444699800924161a4c37986ef101216a40e7861b18be48fc0ec8241052e367403a84390be20b0c82484ab09fe490214bc0bf074a359c03a84d31395076605f895b0b36076472e4069852e112c2a182810a4a153c236838f00d10a5e225854305021494231854e8503172c0b0427587c60022137c43309ce10ba0e0c1c110a50816868846f0ce507062a186af08da070410284ef0a9d081635781c1040a1a049178317064248c42a1870508c61484699865b060a1f2c2eb86f300aa1a1488c85e708461c4c82190f284db33fc34341c1a45e0c5c19082052462172c35781c1060a1f2c151847f038e090414d41c1860a1f2c0e082a284d7134c00442658e7248740f940b3816613b2111c6a90f71007e00f84df09d21c3c1368834843721544fd41df83be256a103c0750011080e2c1800883f310543c441f5852e0fb20efc5af04de18044c6418d834a25720bace41025639120b9c039021d057626b85ff0789054e20c8008829b146c415414b889a0022087c7e507690416291885281e3008481f918d08261e22072c3bd0011037622b8956811b173c0468e0303f638ca046c1f903fa3b8a038c6a705c210c2036c319001101961cc800880af0e8400440458786225a00fc36703e90026004807080171be40e082a480131854004806513b6002c544923d147e3f0c0778bf114fe0114543801f151626dc0428347129e26a40468a7b1422130c21390730b6215043828057129e011428f90df21660414442865f0f520ae405f8c1a80af109c83985b106de1c141a4867904ea0aac15381c507161a3418e806c808b147c34283030cea3ee437c82a9038e144200fc71f001201944ed800b15122fc453f923d147e26dc1a38615003e2a144a789a9011a29ec508845f04ca164c41682e2803f002c544806513b600244db80851f8603bc91e8a3f129e1ad4508830104c2221a005c00900ca276c0058a3f0d1229fc07a834314224af453d814d129d002e004806513b60cfc60780f30a36052c53d92bd01ba2842004c009147e185400585230f161a2454384d514fd002e544861500ae109c83985b10a82007c28f80090ede210403289db1f82197451f800b0b2621fc35c88850cb211bc1a4870500ca276c54284630fea1ec420d8413142205d441187890716030a005c00b0089015e545876f108201944ed8a891f8219740118615003e147c0048a3f00ae14fc2c9846f10fe22144a78553060203c451480c31422487c285841314f5015e0048a89147e002c54387651f66185454082e3240e1f24416401f80162a1c03289db15123e9453f400b801228fc0058a89003e0c0c02b8a850aa628a40728a1101e309840c0925281cb01944ed83470ed61e3c2f8920f01bb02344a740578606176200fc68501e1002e0f980570606007c52a86b7105a002c37b4057801228fa00fc5cb0c2a1d943f38a8b003e00642478a7b1452253c39a8a7c801706d4450400981ba015c004800b0ede21043b287a71f6601944ed8a89150a2a040728a8b077e47343fa8a551452284417e882481cb015c30a80091502130453f87650f4e109c839846d0d2e295415d8a29060e05ca06ec05700122c3c0788a80808b0394543400980ca276c3b487a5001229540228a870aa2185432e866703222a22022c5cb00122954005801f8eca3ecc5428a8b23be29f2004c6150a7e002c13f805705fa1adc37986f70b0a002429080450a0214142378bff1609002617e836b04fe01944ed80f300120bf435b86f700ca06d40dd925b0696007c055810f021603746f5410fa05e03ea004c6b70dee1bcc2c284590012118c2c940098012149c3494057950e18543b7884100ca276c7f28bff1511011617e86b710fa1bda005c0570016185413f876b0fc201940878a870cee253c5088a7d192629ec22f8bdf083a42a40228e59220e25aa087c06513b6492c02b40f1898229fa06ec1391aa9015e00580f11511002e00580570e16295430a876514f61e9c00c884503e60efc545405780ca276c3858a550c2a09fc3b487a50eca1e9c20085510cba199c5438057004609fc032851f01ba043c29f90b30ffa1d1c083855b0029043e54588d103e50376213883b0b961a5c0f982bb1451027e047927c812b14bc0c682a1013d01c60048a6680cb0024533815f0c2900260048a8b2236051404a862323ba019414091dd02a601965438149028a043c1b0809500ca401c17883810f7a3ed4111894f01ba2a240ae8c59147e13243e384e100e229f20aec0951512077c5084145a3ba0d6c88d410f80ca28a204ad1dd040e02544228a8481bb2a240a28a7e812b043c543809513b6253c1788065145229ec1b0824324162a2428c88391602) (ReplayFast.packedGroup 6 0x363c1588d80821300c408481cb039a367c14e828722fe292c3bc81050f9e2ee433283aa82133c846cb81cf037600cc8428f0b1de23acc14382b1149604245ba444b86e63722221c5dd06f20e841c589c288830a4485e843f8ab210e620c800d20650e5628a8394886f11bc29f874710fe156420c800d206612dc25a86c320510d0e21b831d068636ba21bcdb906e63d6214ec29d1ee236fc1978f5c886743dc8e8873288631fe44fc442f9b923df41978f66883b0fdc7b0429d853a3d5c1a18dac853b0dcc14e410b8216198220cc55b075a0ffa20bc4171ebe0d9c6d7441784ea0f0c6e041238d6e048a203c32f1b450fde1de83231eed0fd628d91a487e7168c2da88530a66019c03e801f8d36199c1a0801e84db0914136407185de01c21f5c2e106a60faa1f8cdc1065e3dd21f7c24d18d10fb620990bc87d736e418c8f7887d30d2c59a43cf86a60c8c6ca43c5879e0ef41e243e7862e44221f2ceb709463c8a1f1c8592265068e0d1816287c303a490c43df8a7e3f8a1eec621094a12847624285850a3a8a1edd1810c7a08ca1ecc0a302c10f5e6d783231b710f566e283bd1b5d0f4e6ac83231ab50d961b28e73067239ba1b2c2f706a239b2194c3291cce0ef4737432986460d4473442e19b8a0d446dc42db9bb20ef46ef42c3858638c41918e2885870d441de8e24848f09341238ade8583135c5a142ada31a2ea424c81d0853b36dc18e8dbe82df05bc3048af885171fc459382471711042e408810b0d322e0212cc259230615246ce42599e460d4c6ce425384a636641a98f1884a70ce41b38d96802705a42d080510bc61dfc3c3801309e5055629f878882a300e41da85592281053e26285e48233006c15b849a822705545da410b8d3a204207fc28b09460b0206cc2071ae5026e24786770ad50096323801914da026c559815f13c2009450b826100222ac49388a4506020604906402581362acc0128955047e084400c8a6d0c8e057c4f08207088a036204dc01914da2ffc3234025803229b4323809b003229b4517801112aa191c385815f0aa6278428790088023006453689550c8e0c1c0128ab502be109c25e8a17055a03fc51786bf1076154c557810b049a004207fc01914da191c0128ab502be278438d8ab312aa12f450b85410226296c83985f9042208fc1b2844501fd009600c8a6d0c8e009404dcbff1565009600c8a6d0c8e0a740128aaf0e3e0064536830712aa1ad450b8825145e030405f8445087d009600c8a6d060e191c4aa81851566057c4f08025151e4914047876b0eba1f8404d8435040e2a7406d8c93088a209450b409b803229b41339256804b191c00c8a6d04ce177c34640198c8e00945588119155e06142ef8ab3029e2a3c22f809b00322aac1298ab506c6064c29d87bb1f661c9c2fc8642829f06145598955029e212c50b414f82322abc131802515620614559833b0bbe495c32284350bf22a741fc814f156a0d8c33791c905d611148348a44829f0464557802515622554323883b08da01a451780bf088a296c08f8aab0486045472141198c8e04640a78a8f02a217cc29191f5142d053e4aa824f0c460094558864705860a8c95e920b148a285c4f08259029e2ad42368a5a85872acc1e98253156904664aa824f0232094e01283d5156105465478955156616e4425835f06c2285c52d803d145d046655a836310422a72012c95505e200ac557824f07021eec7d980250c8e15044aa802b155e093c17883810f821d0454e84490232489c2fc82e10c7504664aa802b155e2a74224824f05e20e043e08741145e0b847d1402b8c8e00ac55a81510f821d7408c8845151d05464aa864700562ad441d8a2f04862c0208cc64700562ad441d8955145e090c54e8207192900ae1bb816102a209740158a8f24162acc19d809b16021eec7d98be315560bc454e866f1a7e14f42fc8a5b23fa0dc40ce92370cfe1a5c729832903d6046416d4151a4162acc129895481372554124824302a2285c517841113c100ae4aa8647080200ac1248243142e28bc8f9803d1566296c19d82c3153900ae4aa836305e216644f0840116021ef47da83d7156600ac28c87c7142e204c522865d22b2316c04d90fa87af25541b182f10b32482c4f0415192aa191c127824904862abc50b8a2f02a220ec55a4253945e094c54e43d580d20d6c5554331908e46fa14ec15f13c109660a88a170f5e2aba0a8c64723e62acc1b183d504b22a3c0a8823b15660d8c14e88411f821974407859912a90a763a2876f066226dc16e8085053909660a8823b07ae09645598647010a255412189b7145e1dbc0f2849710821fbc2878fc084b3191c22f841f231a08220a8c3d71566147419d83630c8e25540a88fbd15820dfc50b8a8f0f761ef422f8fb30ece26dc54e8085205614f4517872704b2127c2fc84070a1d0f5e5578ab307a70f4c127895487ab12fc52243d386763eac54e40a5a29612542d880a487a30f4419c83231eb90f467ab82751ee1076e28f81da838314fc0e091da879f3c4c1918f1a878b0d44788400987ee00221e1c3eb00110ef61f4800880e701cc00443a9889e00221d3c44300110e862208008873310dc004438f89a200221c5c4dd00110de622d800886e70f9c004436787e200221adc4c700110d4e1ef800886a30f74004434387b6)) (q (ReplayFast.packedGroup 6 0x162477381690ab215bc83b8f8b0b42178c02885cd1cee19341e58f8f1eea44943f940138b12177403781cd009e0364041920d24d2004c0dd85db12b603442ac91410b0e1614039862900b63fe40198d3280b7400c7a68f9f0dc60bba027c01300de176c4ad80d10ab245042ee81cd0b0e013c83b80730c523dfc1918f68809f004c276806f0376016c2c285db08c610040688559228207342c485870ade01cc12082110066013c0b58f591f023b9424080ca82d70c8c6028f6b1dc216f4716403380de00cc84285db002613b414e81bb00b607341ba913909da16148a880830b12161c2ee8bed045e330c686887f0aca08c47a740d9862e470a068c5851f36020c7a585db00de07340dd80d11e063cbc10882171a663e62068c5870b1201bc0dd855922823c0c7b38f7d1dd6034460240cba022163a037c06f205e032a04bc38b031901be2c380af0026176c2ac80830bba20a4431858522a216242c3906f230621fc0de806f0aca32dc29a8097078612046d186e31391025e77c8f3d0dc60ac44d0406f9b9a0f0c7b540138b0e004c0378097205e02ba04bcd9107863be2037c0130b0e15640dd9141009f3be41918efa809b3c7c1918f148027156400983cb0bba176c04b907708ce16148a8804f02d6118c20080830b12161c2b7804d00de063c2178da31b9636bc6c58db90bc600c48bf87710ef218740cd87cf01b230120c7c1cd00e73c8c1918f1680df3ccc0e68dcc809b01bc039842f009a3dac1978f80809b01342b7818f1e7a3b847ac917f0ee2187485090bf1eda0abc3f9418f809a05ac1978f7f1e8a3b942d085e322fe1dc43bc861d0b9a1f3c0cc80d98756198c15c40138bba176c04b9077009e020c00980d90b12161c2c282071b46372c6e68daf1b160144068c0310a11004e83b85850b12161c2b781cd1db6063c1198e5d1e5e3c5c79980d11e6200c400982c0812f069404180970b0e3cf41e18da2834b025c2ed85850b0e17740d2906f23064134233887f037a0ac453181fb871e00920decec30786360a0d2c0970197161c057c3d706a60f0c7ac4097812e176c233818f00b606f42c2804f010616242c385dd0ab207348a080af0316032c6998af90e2e06944328cb705da0b9c0688b148197161c04185dd039a062c0c785890b0a0dd41f3822f1a1a058417480cb00ba2fb20c5cf0906463c2a065d0f5220e4312057ce550646395a04bc5db08ce063c0de84630a42020c2c4858711de1c5c69982270452074492680ca80b7020c2c485db20e634cc12d8969012e0742027c18f0bb6119c04185890b0e16142ee823b03a2013c057805b06de41cc1c68d33012f1e641f3405b8bb616140418589047607442c385dd00b6062c72780971a65016e23384630a42016a057c18f0476074483b80af08ce118c290818b00b7016c065418b8476393c119828a815f08ec90687991c9e08cc05740cba14a020421140af848e2d0c11f8b10809f063c2ee80af009e069404bc23b0106176c2ee837307ce25a41bd404f831e08540658097015e15640418589047607448a085db08c6119c2c3858522a2062c7fc8d3306e60f9c1ba822f12d234340fd824f15ee2b8c3338eef1ed6013c7c041fb96262bcc52582ed242d062e10a80af0476063c2c48587046607ec56e8b4524d2062c90680a3149649c410d41fb8c523dfc7b483971dd9025e05780830b1208ec2ed84670b0a17740fd824d04920a1c11983e71ff247a41ba8259045e34345258969012e2e2a065c215015e15640c780830b1208ec0e891410bb6118c20085870b0a15bc065824d050e08cc7fc8375045e34348b18a4a850f09342dd4259849a07c411d837b168605fe1f38968819708540658f6506463dea065c0cb1eaa3ce476f8c05050e32a2065c32309023b8c7a0828702fd020e0658083039e061a08cc5a50231061e1e18dc88197032c041844304b2073c2c485850ade362c6e680310b1e12043bc87cf030e0eaa065c3c30107161c7b38259010646042c381cf1b5e112c0658e6a889717742ed85870b12072c12c808323023b840fd81b912b618a47b4838b1a660dcc4ba40838106073c2c38daf06a63d62041c3c304b2073c2c485850ade0c8c6c38db71b6a00c42c787790f9e120404183aa830f176c0c340838802176c231844280b301640414443839e161c20b43f187e2369c1a98f5084b3072c0e78258878f43f48e8437387ce1fea177c28b13562624122895a853b2bec2a38d3281af110c2ed80d7020b2a541d4895a81af176c22185870ab2256c08280d72282081c6d740d7820a161c06b8f17039a0d0a06bc1050886176c4ad83a70b0e10d420f8589019e035c7b3829d160e07ec6c291671c990a7622185db12b617742c38435104e0e9c5db841f010a16140518fe914062ee41a389b70ede21048e08baf10fe04261ad81f2820b17742c384350bb6110c4ad83a7176e107c2c485850ab215bc1b9831d020a033c14e8109089645047be429d9dca45041e58d6482130214200803103f6163c583877901463fa43e78a0317720eac85791bc820b0c741b985dd0b0e10d42ed844312b60e9c5db841f080216242c285590ade04140848edb039a361a082c373074e209c8a083c7205e460c43f8baf020a072c6ce4105820a292c33582ef1b4104160828cb70a6a2ee45ba86651b42) (ReplayFast.packedGroup 6 0x7c06580e3033a045c0c18255033e03ac92e87070d9614fc2b38525027a12dc814811b175a005209ec0e30196067436581170612060c259911f027103ae00f830905d203ac08f90290a7e12d488f86c081d704f400f4041803e038c065819d022e0c2417481a1033e09541ab81e506420cac07582cb029a1dec8ae80410722448c0ae414d803e09541ab90c5013a09ec364813d821614fc25c410b8e72042c0a640e3803e032c0ce835702861fac07580e3218a48a400f85410e0a056a071c35706ea1c14065819f04aa07943bd84da819704f408b81770612038c17480cb1b460d9c7a340cb803e045c0718177027a0ba418481a504aa07440a18139023e474c29f80f10195069609e80e3022e05dc18486c082731f0c09c8c008347045c09f4177803e038c1ab8177218a2eb40d181a5037104d609a923b1b0504d609a812f1d0d06e600f825503aa0084441854b06ae0794128806508c61094053855508ea056a0d2c5df08c5068e20b8bad06ae09540f28250832309541ab8fea82ef045c12a835721fe3faa0b2c10d0971058e19f873a81c7095408b80e3027a0d5c0f281631fd649448b381c3038e08bc1ba816500c2408a0b2c15f0dee41b48b5416386ae08cc8b38fea82bf0ba40ae40e3803e04f4071853f02be00d4086911f096d057e12a801f06ae43142929167175a14fc09e80e303ca050c119822f231e0c8419380ed0a1611d4030815f038649420afc01f0466053c2318133058e029a071c01f06ae079408f83e12432095429f80e320ce4314119822f064e056a085c6cb023e042c75f8f0d0ad2093c3ab410b823e09f408582bd049e3ac20aec739023e1b2c07f414d88ae114c75f414b897604fe1ad8738827b007c09e83570a4a405a082d1f3003d00ce019810512a104f61ab803d04aa028c7f5411782be007e00f84ec816705a42c0873d22fd021e00985e080fb01f41e78f1080fb0f3c1e18d9680e31aac13c401987260062033c003225d007e0b1806700e2007c04380b302ca099c03e870b0a6616d42d18667022e1844396921b09c61b7408f82071b021e640be411780e20fcc0b2407182ca0d3400fc1650166007c13383e2803f007c15f4067816611940b2401f8166059413381a30166007c0b2838502c5007e2da80b300fa0594043801f0dca1af41a5826724b201c437d85330682019c1038163017e21645d6874f18be03bc0bb81c303ba2f54296406782ca02cc00f86e508c202fc42c81170c66174200fc5b5010e14cc2d1806700fa007c0b2407180e214ca091c26702c104562868243049e2d12082c14b0209040618c82f71b3103ce6cd83671e4902f60ae80bc81bb0f5418c83c31ec502ee0099000817302e4693831917d102e61b382f717d502961a183f08023026405d801112c2252c01285eb0cb22522008c4ed0a3e099c008814912a22584382854120e60dbc213860d0c12254c1cc83f907ea25141a584cb014a330c86f80b90cae079c1994099813213b400880bb01ba252c26a80250a3e11bc14b833112a503764a589570e3e1b2c06e8115023e3b4a05dc01112b9026604c895b04ce20b4008895d12923f9441f876d01e602ec4a340f384ce20b44a4895d1fca20d47d9902b12a502ee0a4895101e617d405d894481e7052416c8b6101e6040204cc95112a60d1c627883d0e821f8441a87e70bde146c1fc843b0bfa14f42068635065a10aa008c1230076256c4a880990021002e17e83490d0a09c4005882c81332c3c04c80ef01e619d44a440118022252a091c4ed12a200ec4ad8123029220dc5ff8098824700ec4ad89510546009407a8098819b048c0da82f880770614008895112be254c4a583f9073219dc1fa89448023254428d81a5007600444b0895307f2033418186850bb1033627689530a7a1bf428f8149027e2524607882b0eca19743d387b3077e11ac4ab8495027a14fc00790d123b61acc819403b89da0044587895b034a0abc4a8803b06061a1437c86f30b5603340778098819b147c189847117a100ee4a480f30131004601d801081331d2c4af403b81ea0534181834908fa0abc0a489510aa600ec04d870301560c8404c8057019a024c6f640cd976a177c13390f5019a25ac81682a10ba500ee0a68553128e0c0c23e814912a2256c0c88261030200ec104419183de25120a6c19112920534336895e829b05344a8419189da254428d81910cba20ac4a441a580d20d6c4ab419b9d8e12947c141379e8a04dc09c8db8826f3d1409b81311d3e44ec7634199976a43d2041c19500260dd480080830e55065600983c882fb46e4119831b036e42420b5c267005e05ac11940bb817620920b5c26723720c6c84881b90c89041e07c8194814b147c21390730a821c142378871002a07b405283ff086e0014345810681af3d2479e832d1e8903460f28797045d032e7a284071e79023621a82070ca5014e8838052810716a469985e080e73e842fe884280df037c3f6873480b7023458440518826010c85e8ba8809f0fdc20e83511ea900ce1bc83a9152900c615482951815004e06b80130b0e176c0598031037640bc1f840318026020c06b85db0bba162477385870b0a15642b78f5f1dfa4894018817d0ee21874019804f1a6608446028f752282105a027d2291f1602fc0288e76806718742c28f8d1f12)))) (q (q (ReplayFast.packedGroup 6 0xc9e17282f114c50c8608b894c8247048c325431d82563af2189cd6b064635b2184c63d02be2532181ca75048628da14ec297053a3d6214bc323052d0bf654680b714550bce1798e2f06a63572179c3670672356a176c15d0b210ade0a58093005d00ae5358a8d154e2a941b1833b0a320bc441c837d00561ef47da87c72352290c32e8220851310ec21e895a84ef07340dd8799046508be3ab8ab8843f09a412080a6836310244ab40bd831a02f473e418782ba04f20bcc267044d047608e811f04ee407a0b5c96112be026449d401b803637241a98f7c824f03b4028c051043d0466043846303f2108a00dc18702f204640d8816b1ece08bc8178eff01c635141b38f8508260bcc7ce801b233e09942528ecc803716946a2815d0a1612ac76682b700361e0c400812705123a9c88c8f90845f3d9c0bc811903623514837903700062ea40aa8413013907e60ae822307fa177402a411382ba07e40894179823206c46a28f67000b0e6c0ae82ed03520014001903302f215641d88487045d06c669a8d010b0e06c217ac61f119905ae08c8dab1b86161c2d6816b11960ed20b5c0e30b0e2fbc6a2906f206e057400183b702aa104c09e41199a8a0c646d58bef05ee36f408c8dc7223235e40b580e308260bcc7ce82f502ba142c255812b1afd05ae2c5847b076a0014001839b02f205aa08cc2f71b7a2fbc6a281191f3a0be624482f30b6e47441769033000606a2179c0e308260f1a08cc2f71b7a2fbc6a2864d05e6038c209902f1b1a0bd424e815d0a1612ac08c8d7e85eb09948cf84a51afd0bce36f8bef1a8a40fc6c486f508fa00b46bc839b02ba0bb208cc6d502310bb6220905c85d33a4c0e683391d410b9e15882d784d6009203bcbed06aa2fb403b82d685970b2c1b383531ee90b2e6dc83391b8104663268118858f2c3409a42c185960b0416342d986463cea165c2c11f250b1e7cc862d1e5d0b0616086250c5e3cc2160cf950c523cb215fc73107d5034681780d0857b16a4043415982b207ba15cc5610ab21ca481442b383de083c88842af9bee37ec18e8df88553090413483c4814f029c78983c31b35051e0bf814703b70d6c39c815d0173414c09e40678172019c81b40b984f20e6c011846f02ba056c05c850b087e0ed4148800303b509e639883b101f20ecc2ac88cb00d905fe1d3839912a1051e1bb835b021e05740bf80a5050e073c0e381cd01963b9c158813d09e20bd407587d5003a1f7402e913b080601e4154814720ca0f44003917f0eee1eac16790cd071a0abc1a582f303ea09e2158c15d056105fe0ae817f00da03e4158c15b110905fe04e8730821f07cc17a834f02fe043c38e8173161a4a820bfc1f3069e255c05282870f3207340e781bb02fe496c06584090262047c72442a183e61cdc95e87508083053410a80408517093c1228946850b166c4ad4147828e0a12143c28b05ee0a1a145c28b067209d47a9428b85163d6a14ec3bd1ef10a5e1a88f6285170c8c7b7428786a20ef47a8427d94d6112453941db82b6076c05c80050f6909ee1d083a712b509e671b86e31c4106260ae808701760622138c3bb01f5091e237824684c30d8c09292031389096604380bb10ad05ae0ae8486819705ac19c80ca82d73cdc1918f3e803f05ac00f4255a4aa007a0a7c14f003d05be0b7801e83b7076c00f4247a296007a0aac155003d08fe1ef801e8383070400f417382e6007a087c10f003d08d624a801e80eb01d400f41a98352007a073c0e7003d08be3a3801e845744b400f42298566007a0f4c1e9003d089e346801e843721cc00f42158a8a007a107c547003d07be57d801e83cf479c00f41dd8dfe007a0e8c391003d06f68ca801e815302a400f41b99076007a0d7c46d003d06ae213801e81f703ec00f41a590fe007a017c02f003d0686859801e832343a400f4183a18a007a0bbcbdf003d05961dc801e82bf41cc00f415d8a7e007a0adc51f003d05362a0801e8297117c00f413d8a9e007a085c54d003d03b62a5801e81d7149400f40e38a42007a065c2751e69029e18c83bd1b2902762c9801e80ff16b4298404186ea065200ec5f7003d005600f80cb033e067400e8041014e20ec1ab807f24ba00548148475205e179200ac01f0e0e159c29f841106ae14948628015013901fe2ef86a900fd029e00f80410a7e032c0cf819d03060d5c05390c5013a11dc81784b4814f007c29f902902c9010600f801d1076032c0d0819d022e0d5c020875f035e06ac107912302bd010602080ca80ff1fec0534041822e0d5c09e819d023e0d5c24280e2803b007c065819d00fe047c02081a1003a067c08b8357032202743fd854521fe44aa071d0ff06b101fe12a83571fd6060c065819f01d6052c0858255033a0d5c0f280a301c601fc92881ab046a0c8407690290d81052e12a886a8217007c29f83570a4a050c2858713021a027486240eb86ae04f2020c0cb033e09540ce818306ae010408580eb027b06b4928410b803e14fc2928143175a21ac814810d09f6142a075c46301c7032c12a835703ca09440a981af24a1010600f80410196067408f801d0a8e06840cf8117041e41640a540418ada032a00ec0cb0342067c12a819d0306045c1ab81e502860ba418480e3008203ac2808503066608ac00e847701d211e4368810a81d7) (q (ReplayFast.packedGroup 6 0x2cd2003c463000b052c004800704ce045c006801f040e101400287990fba05f432f82b6800b0db400281e5069603441288064800b02ac0498004803f002400381170372052c1e0816a800b357c5e98351077a356c0028d58801b001c0048117029604cc01d865f0126099c0dc83c102d6081c03f802b001a44bc729801e807718ac83880aa801b197c04983d2800f00340038009015e0374817864107b500be0759034801b0034021802e801b052c006839b000e44bc1f5402f801a001c163400d829600340d4803f029600340d481610286001c0c180a9100a0c7c00282bf08de06840e080fb219a08fc85b400d81da05840758143029600240ab911920ba0a44110846f01fa0034011850a801b156428384190872442c00681eb23b6039c1678332800f001c015c009029604cc13b40078296001c10b813e800f00ac09f800904ba1e6436b83c506520a4c0dc802f00f2441c00382c30242031c234894503fa013a017c2b102ba097436b82930372052c0cf805d04660f9c3ea81b30976182c03b86db202e1f4434881068057177c004879904ba1b5c0a581610056023c1e2402b8bbe0614004879904ba1b5c0dc814b005600bc01d8a23141e288419d806f026e039414b82170e6d01be16e81b719a219ba01dc02f0bbe0614004825d0f3206e40a5803b12a225844a6895f06c614f440188351f661c9c39285f90d2e129c119403b805e052c33485df030a00243cc825d0dae0a4c0dc8435049229a453b83f90122145c161865d0072085c1da86f90dde157417f86d0805f29ac4a98249142900ae0f287ef002900260a580bf005e03ac004802b00de1bc41ab807500a60184046803b011f085c0d1408d801201bc046809a80eb0024037802b0296026c103802f028602fc03a808d87160c0a03acbd90bbe35c41a883bd1ada00146b5406f822e00ba015c097011e052c017809b001200ac10381430bbe008c06e800505c100ae4408185074a08ec07585df022e1bc4432835704860cec0298a2d00be410451282eb24ea19ba004c02f022e052c04d8207086a00ac004886514d2289c1c58a75011e01bc53c4009805601d404b814b01360bf41038435030a0e9428c808f0746220429e8193013e2e9c3dd87c101c213d432e8fb30fb6102c393872508521a5c3aa800880eb026c0a5802b040e00bc21a80df0eb21d743f387c1016e0324046807514c60b945ee8d03143e0cec0828ace80eb05348268af900ea17e4101408d81360bc404640c996022b4454b8735146d02de3ae87c1030a027c05b833b1a06023c1d18a650c1e2944162826b156902de0478ad2813f1d743e087590fce064c54c8735147100ae04d8207086a29ac04f8aa90056037c3ae87c103260614553402b813e2aa404d814b14d62a345168207005e10d405b886d16022f8c3e081b10eba00ac07081050122285205bc09b02962a34103802f028610d40c28aa7109614640c98a15174e008c3e087bf06ae1974076875d0ec60384042818301de02dc09d835b04d604440d8844523b600140d240b785ba176204fc435029600bc04d820714d628b4546809f06b606c40348096813f037c3ae87c1013e28540828aa706762c046818aa5035e296204fc2c924162a9a04dc02f0642254c4a3814b12a20d8404d8961205608f4423884d128a3ed43a2810510be257c4a485190676098c16991a88137251c1b0814b12a2254c1fc802f086a023c4ae82f10136257c28c833b10720df401287bd0fbe3ed43e391a91292197435081030629026e905802e811f01a41ad80748077177c194402f82c2052c01d895112a60fe449d802f086a0f041d2801107ea4a0c4a2403b8296081c01780bf02c2099c11b82fd011e00ec04d80ab056e355c6b0815f043222041e08a0d145a0e942fa809e8137042c076816104ce00bc0a5834b06b609ac04b81b1088a026c1f4846f05760944123800f20520bb201dc02f02c2052c3ee803b0efa025c13383070bbe1bdc85691ab207e0b0c06383c4807700bc0b082b70d1e025a017c14b0076081c06480bf016e00bc6a981510fa60b6a017c03b016e03241dd80bf029600bc515808f13b100be0a58435005e06b40478a8d0c0e1c6413741ad93ba1d344ef40c9829606f481f81ad02c202140a582670191085e15880f8835b06b401dc14b02c224ec01d820b871625720d6c1bd017e052c05b8ddb035a44dc1a88dde837b02fc1058207065206f4189420b817e05841e0814b02c20ca41bb830902d506f60a587dd017e07340e382091bca052c04941ad840e02fc6b68313017e052c1038d53207e0d446b886410193082404940b78296081c05f859f0fba02dc6b680c9230e0d446b840c982961f7410380bf0b3e0c4c05bcbd717b2052c00290371ad60ef46b8402f805e052c10380b70c7a18fc104903f0192354c6ef8dd9227a0cb46ed40c9829600bc05b863f041240fc29b863d019205340de81610696082c08582bb065212a48e840b7805e052c10380b70192057c0b040c99536023c4f440b79aa6378c1318dd7042e37540d68208805f052c04980ab005e0584133815f0afa375a04fc0c9016e28ac506822d013d02de30380b71bc503264eb89d901922772033c15300ce01b21a0c15d03e5088e2b1871104450cc683780ae8313062406e412182ba0482197c8191575) (ReplayFast.packedGroup 6 0x240da8b410d26088c3ca400980161adc37b80770bba1bcc1b5807100121a4c1c481e68017003487786c1161a045c140800b01590136264895c80970034076815d21de0122023c01b0df1003e007804709920cba023c11f007d010e00280d2805f0dc416a823906560204285402180361cc423d86f88037006c010802f006f0a743b9800c805f008400d83ea804300848cf800c8043057418380b9000a118c07182ff02ba00dc010846f0086074442d811b23a611cc20d8413005d010e0108307000a118c21086e90c62069438482f880430014231801b004207240214021804200dc183815d000a118c071842105fe0c1400d804d0096201402391ab2282385c37784fb0ab22c12025c01b0836012c053404d806e001423180e3060a0132010c037000a118c07183050042013627f829900a6011a010c23b006e0c1c002846301c61084817830500362eb4120804d0306012c20a81d50042025487e86ee809b40bc18b831b06d20f9a01bc15d000a118c11182ff060a0c1c00d804703920ac40e191ab2282012c37785590d264af4006806121ea44f4158800508c6100441986d704820b0476d87e31d223a346f480371d1d011e00d800508c6010e0ae80e3027a008c00680dd0956104c021850a806b118c033401b8036057418384210026175c2ba82ff0dda02e401a805103422ea4866800c806b073c014401b85fe006a014c00d230602ba00fca61035e2b3200dc11f0019003e1e081f2801b007c007801b007e00340e481c300521fdc14e913d00c2441c0238035025637ca023c12b1d5100d601a91912072202c02383bd1ed1011e2ca862d0716087201ac3bd1dc100a601a911f0539007e00d81cf001b00fc098800c801f00a400d8047225200e489c807900be007c0e481cf00b6003c026405b8036007c0e48039227244a4014858b029e0ed41ad895705420352026c04d1dca3a7c77d8e711f023de402d8f22809b013419f8e771d4a3bf47c68ee71e56016e17a90c2809b3e5c73c8f011dd23aa479688cd0b4e45e200fc01b007201e402f9129008e00a401f805b003e027415381d3047601340b187a105d1007e00d803f0262007a02dc01b225200a4007c14f003600e403c835b001d011e014801b0072463404e81c300b644a403c800f038e06fc325804680b7006c0e39129005200fc166803f0f8a0cfc026ce9f02523d12023c01b22720d941f28761019e09ec4a940298036042c0148217009900a600d803900f2017c02391392252100420d806f014a09548c683b70ade001400d803f04d604c400681c9041200a41a880a900b500a671d8f931cf23ba4796807b03fe031c01440a986a20b8c71a8efb1dca3df40bd80370ee23dfc30e88171a650296085804c80df042c00d9129054e0954026c35b04c9006e00d80498596105c05480491f0e0d9c6e2404986320bdc6e0404397ea0c6469d401b809203740028023007e04d488c804306b609ac1c5812f016e37141708bf51b9a057407882f90ae6362c6e786ef0972434400d816702d2165c3268bc1178604342f6827f0bd1012602483bb015e04d488c8043175209540524049807e01340248003206d01260028049015e01bc198815d026a04e437584b9060a0432024c0050b0e0594024806f04b202ec0cd8264809300fc024804d825e36e2024d12f1752104c011906f02ba08140aa8049025a2fd201fcc89190e01347658005019200fc76780cb1d8e16b481b806f0fa641bc0018d8302ba07e43c483c317523b0a065c0cb06a6360a065c03f1d9e013476580c9080207340e381bb1d6e3ab475783231d86461c01c8dfd22721234725403f877a0d4418c803f1d85032602680071d95013602683391d8d013602682751d8610d4054d03720de000c04e8ba8809b09d47618ecf061a0cfc01fcd8322523b1a013c13f004e00cc231835b021d009e09f829d007e02ec0d582bd039a09dc1ad802703e6255c02692bd0c7100fe09f803f20fe042201fc0a9027e43bc0198463007d02a614e86e7014b0d6c05b409b882619442c5850b090e1c8204bc09b06a2025a04dcbeb06a6344a04bc31917cd003e39b81f3001e1a245da404f800a0eec052809701361cdc39c81f312ae1f741338105069e097c0b9925b023e0abc0278636814b025c1dd8005014a02a42c38d9307760014179809b0e6e07cc4ab810504bd02de39c871503e502a61dd809f800a01b204bc0970137039401540978e7241fc0f9409381c604f2048cbad02c1023e08080f2811b0c041338197038e192a03fc147005501de416836b019901d605d82bd03dd01be2d6808680b310c434a86a313ed013e1d48e38805700ac26a84c9009e056c012404f800a061c54f403f87ba043a01dc005027a05dc0ad806704f2444c143402b954a00ac0a485df000a048a015c185000a00ac075813d06b60d02015c161022e277a006c139001a0b9c00fc35b071600e489c801f00561ce40f9825b0e2a44640d88174805700e403c805f03a640fc8c680e30562099200fc2a70562076455d400d801a0ef4191801f02560c743e98eba803f003419183bd1e8a018487a87d31d3100361ad8eb919c2337c0958e95006a43d489c806100be397c06580d71e6a3bd4002810b039a169c0c587010f0a1f5c02c842908c60b642d4826502260462004c36b1f62))) (q (q (ReplayFast.packedGroup 6 0x254444b88410e8a0cec8e2894a80270b144a540038026009c4af8363000a256c0008951112e21043a2833b09b204948e2894500060a2a009c01112be004c1af894b035e2572009c00500220ddc000895112b60cec44b88410e8a00c40d784d906fe251400982ee806300144ad800112a2225c4208745067613641bf83930f9a0fec4b3823b131e3f644be4027800a00044a8895b13aa225c420874500b6009c125824512f2263401e87d8804f001400081e112a1004600881fa8027000401e40118022012c013800108de004c01884b50d8a252a018c0050b5a0ac401a401386ee10840a28013000a009c4ad800105e2268c22e883d0fc2254428c85ef0da60ddc4cf879b073e091c0d2829f1e95004e0258005028a11bc0ad904d0026142c3848d470c2e00cc6a64013800a0004178895112b600c400981df00664ab44a2824b04c20a344ea4033800a0004019895112b617bc3148625138a01cc4ea4013800a0004178895b12a23e642f785c7138a27547d0866f109a213c3a28013070100c600285e70c2d009e0a280050002256c4a8804512bd004e0028357022a3f6c00a400f927a00544bd4003800200f44a540018026010c0108377006200040348229001e0a7400185dd0429000601083770086004c000803100760014007802720de02ec15e9075000500ee002846f05620622018c04b0062024a01cc0e303b900c601083770842012c00083ad00861c141f68031007200ae015803680730014010801306ee010c03a804100360904134829a806300041d7803a804f00140258065043e0dd4219400180020032007c0052226009a000c013008600841bb8031233e00e40078047009a00041078003800a0904134807c80030014025870501c6161c5d48bbf00821c84001824104d200048c48252809b001415940478096001401083770086004c018919f0072003c38280e300da025c03284130a1603a4159839c801f012c38280e30556003c00280bb0bba16ac0d7801b042a090413482ad00f900e60028031233e010c01c8773053a02ec0d784fc807300c48cf8043008e00e43b9829c808f06bc70b4039800a010c15e848b09f900c60028013008600841bb895b00d225141258031008e017403c8039009a01d400280210026010c1bb820f05510136002895b0042004c0218069128a092c1bb80bb0d860f1411881c901ad011e002804b00420ddc021801312b601a44a2824b00621c140718047017612b4007c00f00d9011e002804300d2011c15e83ea808f012c395804280630014025870501c60f340359183095640cc82482a511161ccc13483251cf6023c2858413014d004e0218013005700341e6806b209207ba009c0050026010c38280e30056077403481e9009a011c2ee8215006216a4888805507fa02bc025918d177e1c844cc820c808f012c071829d008e025c04d404d8056004c026829d0426011a026c1cd014200ee842800c806332340ac402b80960014021808307d60a74015801301c6084c01d80a3175a0d5c029803109fd00ae02180370096001402781948027012c0028043005601340ca8013009f07140e580d88027001402580430056013400982bd09160814837895700420ddc118811f01fd0136025802b0026010c382802106ee006c0f7872f0de616a419281a707fa121c1ec80608057004c015801b0ded00ae01083770086004c015804d12ad00ae02580fb21a2216c819904905720242009c0050086013c01b85bf0176004c10a8021257a00aa027c3cd001900de01b83ea809306043f440438076258400282d70042256c0278049000a251400a81df00860bac4a4404f804231644a2800512b6012612583371f56254a021c95312920cd4337403ba2360082015c00512b6254c4af89470c0209ec1364021929a002410540118992255a007c065012e4622002c04b02ee020408b800501564a0c94f859f02360032002c0050102004404e802b0042448c00782fb06d604748a44021800a0204008809d001e02040028011013a013c17d8136802300440248799002200ac021401180ce020408b80211396250404c801100762732024c02b000a0352015c26701010086010802b000a064403f4021804217548a08005009100ae23e80210e62012c0bb402180a211f403d802101f205e40b040218056014423e807b033201c40bf80950096001410d805700f611f4010800516324504143405780e203d407b805100f61f74015817f08fa06640108005011a098c08284f70c92016402b8f5c811b11f4002802b00e205fc028807b0fba066418781f5011a0582038c05100f60014038841e812b0014752407180e21d4203dc47d00f6463404f902f03ae0206028816080f700140a94031830200c2007c009001d01060dc804080ef056c0f6407184c6089a037c02b154500ee025904d02de176c01d40678096001410d406181c6108a02fc94d00b70d8c4b04021809605dc0104051809603ac002813c8043012c002801b0456177c00680210dee0f3414e400b8bfa11542f78605018e2084185903c80130c1c08b80090016003408f90cd00a2385c025822b02b6008c06186c107da219c50340518096002c003822a8017045c0058bb5001240a4006400b8012003470b86c08013012c00586b70dee0814025800b0d6e1bdc03b85dd0de6) (ReplayFast.packedGroup 5 0x1ef40128fb500ee423432e81a5082600e2000c5f107421b0c44585f90002005c40d84e109be14543f3842b04e2009200cc49d00120ddc09f40139f562a92003c00700120ddc0ed400d8032000c004800d06ee076c00e801b0046050c0028013003e00a409386c0803f43bc15882a7031d00768c180128033446c0044013803619c401b400187de0002008c2070001002e3278000800b093c00040038012002c000800500060e1c50e801d15fe1ef47da8011152a15ec7de920b13c9004600280010006287400e8aff0f7a3ed43dd8fb3070e01bc88e89e52416004c5658acd0a7a47f439386970bf2004401283930a2a292c768865d060a1bca008c001000a01bc0098acd182a28d40a1833706ee0044530879f0e720ad407d846f03a2292c8e982350cba07da008c04b01c60894228819d00320bfc03190d700210076002836306be007a001c37702c200140018285017e004c16891ee8027001403481af0039000e00281f10422000c00a8013159a01a400ec11f045e00fa009c00514c20a8c56587cd0f7a3ed43ef87bb0fce3ecc3a2833b0df60d7c03788af06ee462c3ff853d17ca1a5c2ce869f0c061ce415a80250a2a1d4c8d48579067a155c1fc8289002610b41dd801d097611ac4198c470a25004e00080b102da050400080b1016a0d74366808b081d002e0028ac880130014005801300122b22009c161000a002c08b8a72802311bc01740038286000a005c011022e29d400980270056002c010402ba4160b7c000400b822e004c00a82a30015009e008811714ea009c35880050002004408b8a75002629e453585fd04fa009c9058a0f14ee09342f883452176005c267828f07de138428a83111036207440f81e31f661f9c3c68fb50ec63fbc139883104021c3434b864d01120314059802d193e1142013c11700260086002800114f2289c2ff80bf10ca47ba00cc2250dc21142009c1af00d2047c1c1803e80230584000800913ce004450f86b507822b3a008c3c10096002400981ab20d616c40084013800a0024009800100122b44567834b154a11244f382571092211c3ad91df14c6081c32f8085088e036a009c0bf018202f2008c005010e00aa005c00514d629dc53c8a7314d200042fe853d07f2002c141400f949a0064567400382e20052000c02106ee000400784e500060092007c01112b9000e4a9800306ee017c4b08005000200444ad8fa1109a1d1442f895d05462522001c01112ba01a4260895680030ddc313893b0006257c012801112ba00144ad800112a2225c42087450a320cec1bb91c507f6004c01381af00be217c847800f12c9009e002895b0002)) (q (ReplayFast.packedGroup 2 0xddc00c8739209a00340008a1f06ae001c5d680a300122b3c55287050286000c0028a63064e0d7c3e687bb0f26002c00786b100920a540c68a37066618048fb400b8006003455283a1000e002462c8015031a00440054001800600345528acf00120ddc00c87390286001c00285f10002298c19387cd072a) (ReplayFast.packedGroup 0 0xe2c004837702c2482c00680090002000c0028acf15a20cec00940018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25654 : (runProg 6 (evenMask 217) (s25654,get4 s25654 0) p25654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h44 h64 h72 h76 h79 h80 h84 h100 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25654 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,Z5159,Z1117,Z1117⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z2797,Z6949,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4194 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1309,(R (R (R Z5271 u15 15) u79 79) u100 100),Z1309,Z1309⟩,⟨(R u44 Z2150 44),Z6280,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2986,Z7176,Z2986,Z2986⟩⟩,⟨⟨Z503,Z4470,Z503,Z503⟩,⟨(R u84 Z1450 84),Z5474,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),(R Z6552 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7622 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4816 u72 72) u100 100),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5704,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6776,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,(R (R Z7795 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,(R (R Z5220 u15 15) u79 79),Z1171,Z1171⟩,⟨(R Z1974 u118 118),Z6105,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2839 u103 103),Z6984,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z292,(R (R Z4226 u15 15) u79 79),Z292,Z292⟩,⟨Z1353,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1353,Z1353⟩,⟨(R u44 Z2197 44),(R (R Z6400 u64 64) u128 128),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3017,Z7266,Z3017,Z3017⟩⟩,⟨⟨(R Z562 u76 76),(R Z4578 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),Z5528,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z6597 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3232 u64 64),Z7657,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4846 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1723,(R Z5777 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6836,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1205,(R (R Z5238 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2036,Z6156,Z2036,Z2036⟩,⟨Z2885,Z7042,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4314,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1392,(R (R Z5303 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6452,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3043,(R (R Z7352 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4761 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),Z5580,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R Z6676 u118 118),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,(R Z7700 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4879 u72 72) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1788,Z5847,Z1788,Z1788⟩,⟨Z2633,(R (R Z6862 u64 64) u128 128),Z2633,Z2633⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4011 u72 72) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1238 84),(R (R Z5254 u15 15) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6218,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2950,Z7119,Z2950,Z2950⟩⟩,⟨⟨(R Z379 u16 16),(R Z4384 u100 100),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u12 Z1416 12),Z5430,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),Z6496,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,(R (R Z7530 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1555 29),Z5638,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6727,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,(R Z7754 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z5066 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨(R Z2675 u100 100),(R Z6896 u118 118),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u118 118),Z5176,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1940,Z6064,Z1940,Z1940⟩,⟨Z2815,(R (R Z6958 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z259,(R (R Z4202 u15 15) u79 79),Z259,Z259⟩,⟨Z1323,(R (R (R Z5275 u15 15) u79 79) u100 100),Z1323,Z1323⟩,⟨Z2171,(R (R Z6292 u64 64) u128 128),Z2171,Z2171⟩,⟨Z2991,Z7224,Z2991,Z2991⟩⟩,⟨⟨(R Z507 u76 76),Z4502,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1462 u76 76),Z5490,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2326 109),Z6564,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7633,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,(R Z4823 u72 72),Z926,Z926⟩,⟨(R u80 Z1646 80),Z5747,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2552 113),(R Z6801 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3525,(R (R (R Z7811 u64 64) u118 118) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1190,Z1190⟩,⟨Z1996,Z6118,Z1996,Z1996⟩,⟨Z2844,Z6995,Z2844,Z2844⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4233 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1357,Z1357⟩,⟨Z2229,Z6410,Z2229,Z2229⟩,⟨Z3028,(R (R Z7282 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z568 12),(R Z4646 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),(R Z5542 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6616,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3254,Z7663,Z3254,Z3254⟩⟩,⟨⟨Z988,(R Z4855 u72 72),Z988,Z988⟩,⟨Z1736,Z5800,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6842,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1215,(R (R Z5242 u15 15) u79 79),Z1215,Z1215⟩,⟨Z2040,(R (R Z6166 u64 64) u128 128),Z2040,Z2040⟩,⟨(R Z2891 u128 128),Z7060,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z357,(R Z4329 u100 100),Z357,Z357⟩,⟨Z1396,(R (R Z5307 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6464,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3047,Z7375,Z3047,Z3047⟩⟩,⟨⟨Z671,(R (R (R Z4771 u15 15) u72 72) u79 79),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5585,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6692,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3351,(R (R Z7722 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4886 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5864,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2650 u20 20),(R (R (R Z6877 u64 64) u118 118) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1251 u72 72),(R (R Z5259 u15 15) u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z6230 u64 64) u128 128),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2961,Z7131,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z4406,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1423 12),Z5437,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2305 45),(R Z6516 u118 118),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3082,(R (R Z7556 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4802 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5657,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6737,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,(R (R Z7765 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),Z5998,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2720 113),Z6905,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1148,Z1148⟩,⟨Z1948,Z6078,Z1948,Z1948⟩,⟨Z2822,(R (R Z6970 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z263,(R (R Z4211 u15 15) u79 79),Z263,Z263⟩,⟨Z1330,(R (R Z5279 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2183 u108 108),Z6360,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,Z7234,Z2995,Z2995⟩⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨(R u29 Z1474 29),Z5503,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6572,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),Z7643,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z953,(R (R Z4828 u72 72) u100 100),Z953,Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5753 u100 100) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2574 u118 118),(R (R Z6817 u64 64) u128 128),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3533,(R Z7834 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,(R (R Z5229 u15 15) u79 79),Z1196,Z1196⟩,⟨Z2001,Z6130,Z2001,Z2001⟩,⟨Z2856,Z7003,Z2856,Z2856⟩⟩,⟨⟨Z304,(R (R Z4238 u15 15) u79 79),Z304,Z304⟩,⟨Z1368,(R (R Z5295 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2234,Z6428,Z2234,Z2234⟩,⟨Z3032,Z7332,Z3032,Z3032⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4710,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1498 93),(R Z5550 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3261 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4861 u72 72) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1759 u100 100),(R Z5824 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2612 113),Z6848,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1223 u20 20),(R (R Z5246 u15 15) u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2044,Z6180,Z2044,Z2044⟩,⟨(R u113 Z2927 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z365,(R Z4338 u103 103),Z365,Z365⟩,⟨Z1406,(R (R Z5311 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u44 Z2256 44),Z6478,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3051,(R (R Z7396 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4775 u15 15) u72 72) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5595,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z7733,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4901 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u44 Z1820 44),Z5954,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2654 u20 20),Z6885,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4046 u72 72),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u93 Z1281 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6244,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2973,(R (R Z7144 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z460 12),Z4418,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1432 12),(R Z5454 u100 100),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2314 109),(R (R Z6529 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3100 u128 128),Z7569,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4806 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5666 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6742,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,Z7773,Z3488,Z3488⟩⟩,⟨⟨Z1095,Z5111,Z1095,Z1095⟩,⟨(R u44 Z1836 44),Z6014,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2749,Z6909,Z2749,Z2749⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R (R Z5216 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1961,Z6088,Z1961,Z1961⟩,⟨Z2835,(R Z6977 u118 118),Z2835,Z2835⟩⟩,⟨⟨Z272,(R (R Z4218 u15 15) u79 79),Z272,Z272⟩,⟨Z1345,(R (R Z5283 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2187,Z6378,Z2187,Z2187⟩,⟨Z3005,Z7242,Z3005,Z3005⟩⟩,⟨⟨Z558,Z4546,Z558,Z558⟩,⟨(R u93 Z1485 93),Z5516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z6584 u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),Z7652,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4836 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5763 u100 100) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6821,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3543,(R (R (R Z7845 u64 64) u118 118) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,(R (R Z5233 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨(R Z2864 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4246 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1382,(R (R Z5299 u15 15) u79 79),Z1382,Z1382⟩,⟨(R Z2238 u108 108),Z6440,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3037,Z7343,Z3037,Z3037⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4730,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1503 29),Z5573,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2393 45),Z6668,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3325,(R Z7692 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4866 u72 72) u100 100),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1763,(R Z5833 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3998 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1231,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1231,Z1231⟩,⟨Z2048,Z6194,Z2048,Z2048⟩,⟨(R u113 Z2939 113),Z7110,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4362,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1411,Z5422,Z1411,Z1411⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z6489 u64 64) u128 128),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u44 Z3060 44),Z7509,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),(R Z5611 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z6721,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,(R (R Z7740 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z5059 u15 15) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1824,Z5960,Z1824,Z1824⟩,⟨Z2665,Z6891,Z2665,Z2665⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4132,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1293 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z6256,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2982,(R (R Z7162 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z478,Z4442,Z478,Z478⟩,⟨Z1443,(R Z5464 u100 100),Z1443,Z1443⟩,⟨(R u109 Z2318 109),Z6536,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4812 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1627 u16 16),Z5695,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),(R Z6759 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,(R (R Z7786 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1107,Z5125,Z1107,Z1107⟩,⟨(R u45 Z1873 45),Z6030,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,Z6923,Z2787,Z2787⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R Z5168 u103 103),Z1119,Z1119⟩,⟨Z1931,Z6054,Z1931,Z1931⟩,⟨Z2801,Z6950,Z2801,Z2801⟩⟩,⟨⟨Z244,(R (R Z4196 u15 15) u79 79),Z244,Z244⟩,⟨Z1316,(R (R (R Z5272 u15 15) u79 79) u100 100),Z1316,Z1316⟩,⟨(R u44 Z2151 44),Z6284,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2987,Z7177,Z2987,Z2987⟩⟩,⟨⟨Z504,(R Z4474 u100 100),Z504,Z504⟩,⟨Z1452,Z5475,Z1452,Z1452⟩,⟨(R u109 Z2323 109),Z6554,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7626 u64 64) u118 118) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4818 u72 72) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5713 u100 100),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,(R (R Z7796 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1172,(R (R Z5221 u15 15) u79 79),Z1172,Z1172⟩,⟨(R Z1975 u118 118),Z6106,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2840,(R (R Z6991 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z293,(R (R Z4227 u15 15) u79 79),Z293,Z293⟩,⟨Z1354,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1354,Z1354⟩,⟨(R u44 Z2198 44),Z6402,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3018,Z7269,Z3018,Z3018⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4586 u100 100),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1490 93),(R Z5532 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R (R Z6598 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3233 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4847 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1729,(R Z5778 u100 100),Z1729,Z1729⟩,⟨(R u49 Z2589 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1209,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1209,Z1209⟩,⟨Z2037,Z6160,Z2037,Z2037⟩,⟨(R (R Z2887 u118 118) u128 128),Z7056,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4316,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1393,(R (R Z5304 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u44 Z2247 44),Z6454,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3044,(R (R Z7361 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4766 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5581,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z6680 u118 118),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z7703,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4880 u72 72) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1789,Z5850,Z1789,Z1789⟩,⟨Z2634,(R Z6869 u118 118),Z2634,Z2634⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4012 u72 72) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1240 84),(R (R Z5255 u15 15) u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6220,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2952,Z7126,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z434 65),Z4388,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,Z5432,Z1417,Z1417⟩,⟨(R u45 Z2300 45),Z6498,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3068 44),(R Z7534 u118 118),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4799 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z5644,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R (R Z7758 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z1065,(R (R Z5067 u15 15) u79 79),Z1065,Z1065⟩,⟨(R u44 Z1829 44),Z5982,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2682 49),Z6897,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u118 118),Z5190,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨Z2817,Z6961,Z2817,Z2817⟩⟩,⟨⟨Z260,(R (R Z4203 u15 15) u79 79),Z260,Z260⟩,⟨Z1327,(R (R (R Z5276 u15 15) u79 79) u100 100),Z1327,Z1327⟩,⟨Z2179,Z6350,Z2179,Z2179⟩,⟨Z2992,Z7227,Z2992,Z2992⟩⟩,⟨⟨(R Z508 u76 76),Z4506,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),Z5495,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R (R Z6565 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z7634,Z3158,Z3158⟩⟩,⟨⟨Z927,(R Z4824 u72 72),Z927,Z927⟩,⟨(R u80 Z1649 80),Z5748,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3527,(R (R Z7814 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3855,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,(R (R Z5226 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1998,Z6122,Z1998,Z1998⟩,⟨Z2846,(R Z6996 u118 118),Z2846,Z2846⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4234 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,(R (R Z5292 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨Z3029,Z7290,Z3029,Z3029⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4662,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1495 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z6620,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3258 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4856 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1737,Z5807,Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z6843 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1216,(R (R Z5243 u15 15) u79 79),Z1216,Z1216⟩,⟨Z2041,(R (R Z6168 u64 64) u128 128),Z2041,Z2041⟩,⟨(R (R Z2892 u118 118) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z359,(R Z4330 u100 100),Z359,Z359⟩,⟨Z1400,(R (R Z5308 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u44 Z2253 44),Z6472,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3048,(R (R Z7376 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z5586,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),Z6696,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,(R (R (R Z7726 u64 64) u118 118) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4887 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5870,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2651 u20 20),(R (R Z6880 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1254,Z1254⟩,⟨Z2083,(R (R Z6232 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2962,(R (R Z7136 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z452 65),Z4410,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1425 12),Z5439,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2310 45),Z6520,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3087,(R (R (R Z7560 u64 64) u118 118) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4803 u72 72) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5660,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6738,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,(R (R Z7767 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5092 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1833 44),Z6006,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2731 u118 118),Z6906,(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,(R (R Z5213 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,⟨Z2828,Z6971,Z2828,Z2828⟩⟩,⟨⟨Z267,(R (R (R Z4214 u15 15) u79 79) u100 100),Z267,Z267⟩,⟨Z1335,(R (R Z5280 u15 15) u79 79),Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z6362,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,(R (R Z7237 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z520 12),Z4534,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1477 29),Z5504,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z7646,Z3183,Z3183⟩⟩,⟨⟨Z954,(R Z4829 u72 72),Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5754 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6818,Z2575,Z2575⟩,⟨Z3536,(R (R (R Z7836 u64 64) u118 118) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,(R (R Z5230 u15 15) u79 79),Z1197,Z1197⟩,⟨Z2002,Z6132,Z2002,Z2002⟩,⟨Z2859,(R Z7004 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z306,(R (R Z4239 u15 15) u79 79),Z306,Z306⟩,⟨Z1369,(R (R Z5296 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2235,(R Z6430 u118 118),Z2235,Z2235⟩,⟨Z3033,Z7334,Z3033,Z3033⟩⟩,⟨⟨(R u12 Z579 12),Z4714,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1499 93),(R Z5560 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R Z6654 u118 118),Z2382,Z2382⟩,⟨Z3263,(R (R Z7686 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4863 u72 72) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1760 u100 100),(R Z5827 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2613 113),Z6850,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3990 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1224 u20 20),(R (R Z5247 u15 15) u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2045,Z6182,Z2045,Z2045⟩,⟨(R u113 Z2928 113),Z7107,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,(R Z4339 u103 103),Z366,Z366⟩,⟨Z1407,(R (R Z5312 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6480,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3052,(R (R Z7397 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z696,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z696,Z696⟩,⟨(R u93 Z1532 93),Z5605,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),Z6713,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,Z7735,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4902 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1821,Z5956,Z1821,Z1821⟩,⟨Z2659,Z6887,Z2659,Z2659⟩,Z3642⟩⟩,⟨⟨⟨Z154,(R (R Z4122 u15 15) u79 79),Z154,Z154⟩,⟨(R u93 Z1286 93),(R (R Z5264 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6246,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2975,Z7146,Z2975,Z2975⟩⟩,⟨⟨(R u12 Z471 12),Z4422,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1435 u20 20),Z5460,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2315 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4809 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5671 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7774,Z3489,Z3489⟩⟩,⟨⟨Z1096,Z5118,Z1096,Z1096⟩,⟨Z1837,(R (R Z6025 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2750,(R (R Z6916 u64 64) u128 128),Z2750,Z2750⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R (R Z5217 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1963,(R (R Z6098 u64 64) u128 128),Z1963,Z1963⟩,⟨(R Z2836 u103 103),Z6979,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z281,(R (R Z4219 u15 15) u79 79),Z281,Z281⟩,⟨Z1347,(R (R Z5284 u15 15) u79 79),Z1347,Z1347⟩,⟨(R Z2188 u108 108),(R Z6382 u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3006,(R (R Z7247 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4550,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1486 93),(R Z5522 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6588,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7654,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4838 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5767 u100 100) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6823,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3545,(R (R (R Z7847 u64 64) u118 118) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R (R Z5234 u15 15) u79 79),Z1201,Z1201⟩,⟨Z2033,Z6148,Z2033,Z2033⟩,⟨(R Z2865 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4247 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1383,(R (R Z5300 u15 15) u79 79),Z1383,Z1383⟩,⟨(R Z2239 u108 108),Z6444,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3038,Z7344,Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4751 u15 15) u72 72) u79 79),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5576,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3327,Z7693,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4869 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1765,(R Z5836 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4002 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1232 84),(R (R Z5251 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2049,Z6198,Z2049,Z2049⟩,⟨Z2942,Z7114,Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),Z4374,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1412,Z5425,Z1412,Z1412⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z6490 u64 64) u128 128),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3061,(R (R Z7511 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R Z5612 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6722,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,Z7742,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z1041 84),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1825,Z5962,Z1825,Z1825⟩,⟨(R u84 Z2667 84),Z6892,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4136,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z6258,Z2133,Z2133⟩,⟨Z2983,(R (R (R Z7166 u64 64) u118 118) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z491,Z4454,Z491,Z491⟩,⟨(R u84 Z1444 84),(R (R Z5465 u100 100) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2319 109),Z6538,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7604 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4813 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1628 u64 64),Z5699,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R Z7788 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z1108,Z5144,Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z6034,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2794,Z6924,Z2794,Z2794⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,Z5174,Z1142,Z1142⟩,⟨Z1936,Z6058,Z1936,Z1936⟩,⟨Z2804,(R Z6954 u118 118),Z2804,Z2804⟩⟩,⟨⟨Z247,(R (R Z4198 u15 15) u79 79),Z247,Z247⟩,⟨Z1321,(R (R (R Z5273 u15 15) u79 79) u100 100),Z1321,Z1321⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨Z2988,Z7185,Z2988,Z2988⟩⟩,⟨⟨Z505,Z4494,Z505,Z505⟩,⟨(R u84 Z1454 84),Z5476,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2324 109),Z6556,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7629 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4821 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1638 80),Z5740,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),Z6796,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R Z7803 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1175,(R (R Z5222 u15 15) u79 79),Z1175,Z1175⟩,⟨(R Z1976 u118 118),Z6108,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2841,Z6992,Z2841,Z2841⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4230 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1355,Z1355⟩,⟨(R u44 Z2199 44),Z6404,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3023,(R (R Z7271 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R Z564 u79 79),Z4610,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1491 93),Z5538,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3234 u64 64),Z7661,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z979,(R Z4848 u72 72),Z979,Z979⟩,⟨Z1730,(R Z5779 u100 100),Z1730,Z1730⟩,⟨(R u49 Z2590 49),Z6839,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,(R (R Z5240 u15 15) u79 79),Z1210,Z1210⟩,⟨Z2038,Z6164,Z2038,Z2038⟩,⟨(R (R Z2888 u118 118) u128 128),Z7057,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z354,Z4318,Z354,Z354⟩,⟨Z1394,(R (R Z5305 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6458,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3045,Z7362,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5582,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R (R Z6686 u64 64) u118 118) u128 128),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3339,(R (R Z7704 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4881 u72 72) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1791,Z5857,Z1791,Z1791⟩,⟨Z2645,(R (R Z6873 u64 64) u128 128),Z2645,Z2645⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4016 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1242,(R (R Z5257 u15 15) u79 79),Z1242,Z1242⟩,⟨(R (R Z2080 u72 72) u103 103),Z6224,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2958,(R (R Z7127 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),(R Z4391 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),(R Z5433 u100 100),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2301 45),Z6500,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u44 Z3072 44),(R (R Z7538 u64 64) u128 128),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4800 u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z5645,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6734,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,(R Z7760 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5069 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5990,Z1830,Z1830⟩,⟨Z2705,(R (R Z6900 u64 64) u128 128),Z2705,Z2705⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1146 u118 118),(R (R Z5208 u15 15) u79 79),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1945,Z6068,Z1945,Z1945⟩,⟨Z2818,Z6962,Z2818,Z2818⟩⟩,⟨⟨Z261,(R (R Z4206 u15 15) u79 79),Z261,Z261⟩,⟨Z1328,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1328,Z1328⟩,⟨Z2180,Z6354,Z2180,Z2180⟩,⟨Z2993,Z7232,Z2993,Z2993⟩⟩,⟨⟨(R Z509 u76 76),Z4510,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1469 29),Z5499,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3180 u64 64),Z7641,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z934,(R Z4825 u72 72),Z934,Z934⟩,⟨(R Z1654 u128 128),Z5751,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),(R Z6813 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,(R (R Z7816 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3857,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1193,Z1193⟩,⟨Z1999,Z6124,Z1999,Z1999⟩,⟨Z2847,(R (R Z7000 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4235 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1359,(R (R Z5293 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨Z3030,(R (R Z7319 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z573 12),Z4666,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),(R Z5547 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6624,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3259 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4859 u72 72) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1755,Z5809,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6845,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1217,(R (R Z5244 u15 15) u79 79),Z1217,Z1217⟩,⟨Z2042,Z6170,Z2042,Z2042⟩,⟨(R u49 Z2895 49),Z7085,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z360,Z4334,Z360,Z360⟩,⟨Z1402,(R (R Z5309 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u44 Z2254 44),(R Z6474 u118 118),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3049,(R Z7383 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4773 u15 15) u72 72) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z5587,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2476 80),(R (R Z6700 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3353,(R (R Z7729 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4888 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1817 u103 103),Z5871,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2652 u20 20),(R (R Z6882 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4038 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z5261 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z7137,Z2965,Z2965⟩⟩,⟨⟨Z455,Z4414,Z455,Z455⟩,⟨Z1426,Z5441,Z1426,Z1426⟩,⟨(R u45 Z2312 45),Z6524,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3093,(R (R Z7563 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4804 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z5662,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6739,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,(R (R Z7768 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z6010 u118 118),Z1834,Z1834⟩,⟨Z2736,Z6907,Z2736,Z2736⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1154,Z1154⟩,⟨Z1954,(R Z6082 u118 118),Z1954,Z1954⟩,⟨Z2831,Z6973,Z2831,Z2831⟩⟩,⟨⟨Z268,(R (R (R Z4215 u15 15) u79 79) u100 100),Z268,Z268⟩,⟨Z1341,(R (R Z5281 u15 15) u79 79),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z6366,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2998,Z7238,Z2998,Z2998⟩⟩,⟨⟨(R u12 Z522 12),Z4538,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),Z5509,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6580,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7648,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4831 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5757 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6819,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3538,(R (R Z7839 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1198,(R (R Z5231 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2030,Z6134,Z2030,Z2030⟩,⟨(R Z2861 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z307,(R (R Z4242 u15 15) u79 79),Z307,Z307⟩,⟨Z1375,(R (R Z5297 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2236 u108 108),(R Z6432 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3034,Z7341,Z3034,Z3034⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4718,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1501 29),(R Z5561 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R Z6656 u118 118),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,Z7688,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4864 u72 72) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1761 u100 100),(R Z5828 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2614 113),(R Z6851 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3992 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1228 84),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2046,Z6188,Z2046,Z2046⟩,⟨(R u113 Z2933 113),Z7108,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z369,Z4346,Z369,Z369⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6484,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3054,(R (R Z7500 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),(R Z5608 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z6714,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,(R Z7736 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4903 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1822,Z5957,Z1822,Z1822⟩,⟨(R u84 Z2661 84),Z6888,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4123 u15 15) u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1287 93),(R (R Z5265 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6248,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,Z7148,Z2976,Z2976⟩⟩,⟨⟨(R u12 Z472 12),Z4426,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1440,Z5461,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3102 u108 108),Z7578,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4810 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5683 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6748,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,(R (R Z7775 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z1101,Z5120,Z1101,Z1101⟩,⟨(R u44 Z1838 44),(R (R Z6026 u64 64) u128 128),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2754,Z6920,Z2754,Z2754⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5218 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z1971 u118 118),(R (R Z6100 u64 64) u128 128),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2837 u103 103),Z6980,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z290,(R (R (R Z4222 u15 15) u79 79) u103 103),Z290,Z290⟩,⟨Z1348,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1348,Z1348⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨Z3009,(R (R Z7256 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4559 u100 100) u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1487 93),Z5526,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6592,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3209 u118 118),(R Z7655 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4840 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5768 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3546,(R (R (R Z7848 u64 64) u118 118) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,(R (R Z5236 u15 15) u79 79),Z1203,Z1203⟩,⟨Z2034,(R Z6150 u118 118),Z2034,Z2034⟩,⟨Z2872,(R (R (R Z7030 u64 64) u118 118) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4250 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1388,(R (R Z5301 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2240 u108 108),(R (R Z6446 u64 64) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3041,Z7347,Z3041,Z3041⟩⟩,⟨⟨Z618,(R Z4755 u72 72),Z618,Z618⟩,⟨(R u29 Z1505 29),Z5577,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3328,(R (R Z7696 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4872 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1770,(R Z5837 u103 103),Z1770,Z1770⟩,⟨Z2626,(R Z6858 u118 118),Z2626,Z2626⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1234 84),(R (R Z5252 u15 15) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2050,Z6200,Z2050,Z2050⟩,⟨Z2946,(R (R Z7117 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),Z4378,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1413,Z5427,Z1413,Z1413⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z6492 u64 64) u128 128),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u44 Z3062 44),(R (R Z7521 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z722,(R (R (R Z4781 u15 15) u72 72) u79 79),Z722,Z722⟩,⟨Z1553,Z5618,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6723,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,Z7745,Z3395,Z3395⟩⟩,⟨⟨Z1042,(R (R Z5064 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u44 Z1826 44),Z5966,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2669 84),Z6893,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R (R (R Z5269 u15 15) u79 79) u100 100) u103 103),Z1304,Z1304⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨Z2984,(R (R Z7169 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z492,Z4458,Z492,Z492⟩,⟨Z1446,(R Z5469 u100 100),Z1446,Z1446⟩,⟨(R u109 Z2320 109),Z6546,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7611 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4814 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5701,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z6768,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R (R (R Z7790 u64 64) u118 118) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z1111,(R Z5148 u100 100),Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6038,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2795,(R (R Z6931 u64 64) u128 128),Z2795,Z2795⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u118 118),Z5175,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨Z2807,Z6956,Z2807,Z2807⟩⟩,⟨⟨Z250,(R (R Z4199 u15 15) u79 79),Z250,Z250⟩,⟨Z1322,(R (R (R Z5274 u15 15) u79 79) u100 100),Z1322,Z1322⟩,⟨Z2170,(R (R Z6290 u64 64) u128 128),Z2170,Z2170⟩,⟨Z2989,(R (R Z7187 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),Z4498,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u84 Z1457 84),(R Z5484 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7631 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4822 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1640 80),Z5742,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2551 113),Z6797,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R (R Z7807 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1184,(R (R Z5224 u15 15) u79 79),Z1184,Z1184⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨Z2843,Z6993,Z2843,Z2843⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4231 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1356,Z1356⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨Z3026,(R Z7278 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z567 12),Z4618,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5539,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),Z6606,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),(R Z7662 u118 118),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z980,(R (R Z4849 u72 72) u100 100),Z980,Z980⟩,⟨Z1735,(R Z5791 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6840,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z1211,(R (R Z5241 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2039,(R (R Z6165 u64 64) u128 128),Z2039,Z2039⟩,⟨(R (R Z2890 u118 118) u128 128),Z7059,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z356,Z4326,Z356,Z356⟩,⟨Z1395,(R (R Z5306 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6460,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3046,(R (R Z7369 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5584,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2435,Z2435⟩,⟨Z3341,(R (R Z7711 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4882 u72 72) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5859,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2649,(R Z6875 u118 118),Z2649,Z2649⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4019 u72 72) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1245 84),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6228,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2959,Z7128,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),Z4398,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,Z5434,Z1420,Z1420⟩,⟨(R u45 Z2303 45),Z6512,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,(R (R Z7545 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4801 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5652,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6736,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R (R (R Z7762 u64 64) u118 118) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5070 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5994,Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6903,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u118 118),(R (R Z5211 u15 15) u79 79),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1946,Z6070,Z1946,Z1946⟩,⟨Z2820,(R Z6966 u118 118),Z2820,Z2820⟩⟩,⟨⟨Z262,(R (R Z4210 u15 15) u79 79),Z262,Z262⟩,⟨Z1329,(R (R Z5278 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2182,Z6358,Z2182,Z2182⟩,⟨Z2994,(R Z7233 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R Z511 u76 76),Z4526,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),Z5501,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z936,(R Z4826 u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5752,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6815,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,(R (R Z7817 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1195,(R (R Z5228 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2000,Z6128,Z2000,Z2000⟩,⟨Z2853,Z7001,Z2853,Z2853⟩⟩,⟨⟨Z300,(R (R Z4237 u15 15) u79 79),Z300,Z300⟩,⟨Z1360,(R (R Z5294 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2232,Z6416,Z2232,Z2232⟩,⟨Z3031,(R (R Z7331 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4682,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1497 93),(R Z5549 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3260 u128 128),(R (R (R Z7681 u64 64) u118 118) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1756,(R Z5819 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1221,(R (R Z5245 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2043,Z6178,Z2043,Z2043⟩,⟨(R u113 Z2921 113),Z7096,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z363,Z4336,Z363,Z363⟩,⟨Z1405,(R (R Z5310 u15 15) u79 79),Z1405,Z1405⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6476 u118 118),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3050,(R (R Z7387 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z4774 u15 15) u72 72) u79 79) u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6708 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3357,(R (R Z7731 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4899 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1819,(R Z5935 u118 118),Z1819,Z1819⟩,⟨(R Z2653 u20 20),(R (R Z6883 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R Z4042 u72 72),Z141,Z141⟩,⟨(R u29 Z1266 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),Z6241,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,Z7139,Z2970,Z2970⟩⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨(R u12 Z1429 12),(R Z5444 u100 100),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2313 109),Z6528,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7565 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4805 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6740,Z2522,Z2522⟩,⟨Z3458,Z7770,Z3458,Z3458⟩⟩,⟨⟨Z1091,Z5096,Z1091,Z1091⟩,⟨(R u44 Z1835 44),(R Z6012 u118 118),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2748,Z6908,Z2748,Z2748⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3816,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,(R (R Z5215 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨(R Z2834 u103 103),Z6974,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z270,(R (R (R Z4216 u15 15) u79 79) u100 100),Z270,Z270⟩,⟨Z1344,(R (R Z5282 u15 15) u79 79),Z1344,Z1344⟩,⟨(R Z2186 u108 108),Z6368,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2999,Z7240,Z2999,Z2999⟩⟩,⟨⟨Z554,Z4542,Z554,Z554⟩,⟨(R u93 Z1484 93),(R Z5511 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R Z6582 u118 118),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7651 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4835 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5761 u100 100) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6820,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3540,(R (R Z7841 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1199,(R (R Z5232 u15 15) u79 79),Z1199,Z1199⟩,⟨Z2031,Z6136,Z2031,Z2031⟩,⟨(R Z2862 u64 64),Z7013,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z310,(R (R Z4243 u15 15) u79 79),Z310,Z310⟩,⟨Z1380,(R (R Z5298 u15 15) u79 79),Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z6434,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3035,(R (R Z7342 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4722,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1502 29),(R Z5563 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6660,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,Z7689,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4865 u72 72) u100 100),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1762 u100 100),(R Z5832 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2615 113),Z6853,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3994 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1229,(R (R Z5249 u15 15) u79 79),Z1229,Z1229⟩,⟨Z2047,Z6192,Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z7109,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z372,Z4354,Z372,Z372⟩,⟨Z1410,(R Z5421 u100 100),Z1410,Z1410⟩,⟨(R u44 Z2259 44),Z6488,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3055 44),Z7503,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1534 93),(R Z5610 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z6719,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,Z7738,Z3378,Z3378⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z5058 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u44 Z1823 44),Z5958,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u84 Z2663 84),Z6889,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3649⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4130,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1292 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6252,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,(R (R Z7151 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z475 12),Z4434,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u84 Z1441 84),Z5462,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),Z6534,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z883,(R Z4811 u72 72),Z883,Z883⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6752,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,(R Z7782 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1102,Z5124,Z1102,Z1102⟩,⟨Z1841,(R (R Z6028 u64 64) u128 128),Z1841,Z1841⟩,⟨Z2757,Z6922,Z2757,Z2757⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z1170,(R (R Z5219 u15 15) u79 79),Z1170,Z1170⟩,⟨(R Z1973 u118 118),Z6102,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2838 u103 103),(R (R Z6981 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z291,(R (R (R Z4223 u15 15) u79 79) u103 103),Z291,Z291⟩,⟨Z1349,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1349,Z1349⟩,⟨(R u44 Z2191 44),(R (R Z6398 u64 64) u128 128),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3012,(R (R Z7264 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4566 u100 100),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1488 93),Z5527,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6596,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,Z7656,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4841 u72 72) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1712,(R Z5776 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6830,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3547,(R (R Z7850 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1204,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1204,Z1204⟩,⟨Z2035,Z6154,Z2035,Z2035⟩,⟨Z2876,(R (R Z7035 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4251 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1390,(R (R Z5302 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2241,(R (R Z6448 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3042,Z7351,Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4758 u72 72) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5579,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z6674 u118 118),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3331,Z7697,Z3331,Z3331⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4874 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1786,Z5845,Z1786,Z1786⟩,⟨Z2628,Z6860,Z2628,Z2628⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4010 u72 72) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,(R (R Z5253 u15 15) u79 79),Z1236,Z1236⟩,⟨Z2070,Z6210,Z2070,Z2070⟩,⟨Z2949,Z7118,Z2949,Z2949⟩⟩,⟨⟨(R Z378 u16 16),(R Z4382 u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1414,Z5428,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6494,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3066 44),(R Z7526 u118 118),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),Z5633,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6725,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3397,(R (R Z7747 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1827 44),Z5974,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u84 Z2672 84),Z6895,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R (R Z5270 u15 15) u79 79) u100 100),Z1307,Z1307⟩,⟨(R u44 Z2147 44),Z6272,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2985,(R (R Z7171 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z502,Z4462,Z502,Z502⟩,⟨(R u84 Z1448 84),(R Z5471 u100 100),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2321 109),(R Z6550 u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7618 u118 118),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z908,(R Z4815 u72 72),Z908,Z908⟩,⟨(R (R Z1630 u16 16) u64 64),Z5702,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6774 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R (R Z7793 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z1114,Z5158,Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z6046,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2796,Z6946,Z2796,Z2796⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25654 ok25654)
