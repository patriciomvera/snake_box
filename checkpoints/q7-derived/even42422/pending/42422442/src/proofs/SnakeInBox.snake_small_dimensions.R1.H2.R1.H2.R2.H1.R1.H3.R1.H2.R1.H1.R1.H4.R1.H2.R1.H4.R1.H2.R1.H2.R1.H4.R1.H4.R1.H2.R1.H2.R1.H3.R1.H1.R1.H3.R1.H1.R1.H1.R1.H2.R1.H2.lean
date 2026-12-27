import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 8781505959233624260750) (lf 11677581358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 698139315632504846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788341934) (lf 7305658333195195957270) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81000834017446539126980612) (lf 94563235029036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 139652204838996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 1130531060959739942) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 792724801130463270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117659959222406) (lf 15033171984) (lf 117659959222406) (lf 117659959222406)) (node (lf 417835) (lf 1080981565829988392) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 16846225512) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 15972810860) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128487) (lf 1144050653250650128) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 9150593972437638709312) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 7305649321597894688782) (lf 7449927751) (lf 7449927751)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 131953475846196) (lf 62126769446957) (lf 62126769446957)) (node (lf 100948774286038799349235726) (lf 1130534357884059662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488242360368) (lf 108861718052886) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961448974183116652550) (lf 1116998268757762112) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669479) (lf 783720896249823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1071953478740197424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 101166881374256) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663780156267462668) (lf 810742494416699408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 8855301941074556616748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 8559928838321111941132) (lf 6376054863) (lf 6376054863)) (lf 3178765)) (node (node (lf 59926403964965) (lf 85767141785628) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713432342661) (lf 9150548943038434689100) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 101164599672846) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 2617434119) (lf 136347495456784) (lf 2617434119) (lf 2617434119)) (node (lf 131954281685164) (lf 116561118134336) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843418129) (lf 1130531059751780372) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225023082331250700) (lf 117653516173379) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 35737953558581) (lf 954862082686615592) (lf 35737953558581) (lf 35737953558581)) (node (lf 991305) (lf 891820488761327684) (lf 991305) (lf 991305)) (node (lf 8121032761) (lf 134152230699056) (lf 8121032761) (lf 8121032761))) (node (node (lf 1400995) (lf 954862082686615568) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 918829986730311726) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 8781388846397831544844) (lf 1892581) (lf 1892581)) (lf 3473693)) (node (node (lf 6936768500368374268044) (lf 11677319208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 8855446078252865290324) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 6789140490831622602772) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178833))) (node (node (node (lf 13422870660) (lf 15033172035) (lf 13422870660) (lf 13422870660)) (node (lf 101716973740197) (lf 131955086458956) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429430988) (lf 1130538756467507222) (lf 131956429430988) (lf 131956429430988)) (node (lf 136905641205941) (lf 107763145932836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117108525670533) (lf 864776894657298448) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639529) (lf 1117002666804314152) (lf 8120639529) (lf 8120639529)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 130854232637496) (lf 2056435) (lf 2056435))) (node (node (lf 30239724216359) (lf 112155421147152) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 9150404814656219037748) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1044912086612508684) (lf 7315693637) (lf 7315693637)) (lf 3506477)) (node (node (lf 97318524510375) (lf 105564659515436) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399365) (lf 792718755963994124) (lf 14027399365) (lf 14027399365)) (node (lf 62129856700463) (lf 108861583835156) (lf 62129856700463) (lf 62129856700463)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 1204357) (lf 1204357)) (node (lf 26941189365777) (lf 131953073193006) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 747682759824424974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 6789194535126662774806) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95118293049477) (lf 864790088998453300) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 138552827412566) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1130534359494672422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775538359) (lf 8781478932684030279718) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 466965) (lf 17046683664) (lf 466965) (lf 466965)) (node (lf 1548459) (lf 1135030259721961512) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 2056300) (lf 15101305037) (lf 15101305037)) (lf 1148555359906676926)) (node (node (lf 57728185999397) (lf 95667980976156) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 1008916274136858696) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 90169483231246) (lf 6912794663) (lf 6912794663)) (lf 3375425))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 62125695639569) (lf 105565330604086) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523156041) (lf 16845488142) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 127553416003606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95667109314694) (lf 954873077803057219) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 963864884028997672) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120885333) (lf 11811553307) (lf 8120885333) (lf 8120885333)) (node (lf 9372063017957968232630) (lf 108863462883376) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684861581) (lf 1080958476085461008) (lf 12684861581) (lf 12684861581)) (node (lf 8389140541) (lf 8265060173910305767468) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 81373255860236) (lf 17114603743) (lf 17114603743)) (lf 3211535)) (node (node (lf 59926672416781) (lf 7527055294175667142684) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 9150666036628746534988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751456828358694338600) (lf 8781587005880947834894) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260743))) (node (node (node (lf 1237127) (lf 918841536836894748) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 138551351017536) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 16845537300) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 792723701618835492) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 963886874261880899) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 864791188308672552) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 138001863508036) (lf 761883) (lf 761883)) (node (lf 136905641238713) (lf 107764488110136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274378863047984037892) (lf 918834384642424848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 1080959575597367342) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 6494001588452941152268) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 846771849111306380) (lf 13690830888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436416071) (lf 9372026971011221946454) (lf 5436416071) (lf 5436416071)) (node (lf 16040943819) (lf 738671709997269012) (lf 16040943819) (lf 16040943819)) (lf 3277145))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 14227767374) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 792723704772952100) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513108) (lf 9076689887159191650340) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087519248530) (lf 1134992876326060048) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184565) (lf 1080976068271767592) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728667) (lf 1130531063778312272) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 127556637229126) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 1135019264605519888) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 9371900851529957670964) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 6051207674188580175886) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 105015240155279) (lf 116559775957036) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 1130512367516958732) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 134150351650836) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 100067638165556) (lf 62125695688745) (lf 62125695688745)) (node (lf 990906280989720716) (lf 1130504671069667342) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856716849) (lf 7674674279463350894614) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 918820095354028164) (lf 1080962874132160564) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 882802294390292528) (lf 5839052823) (lf 5839052823)) (node (lf 136905775440087) (lf 108862791794726) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1286299) (lf 105557411561488) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1144050653250650152) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 16846323828) (lf 16980353237) (lf 16980353237)) (lf 3195139)) (node (node (lf 90068884478223274941366282) (lf 116558702215196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 55531042086981) (lf 954875276826361932) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 7305703364793423233038) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 13221601413) (lf 98960543219728) (lf 13221601413) (lf 13221601413)) (node (lf 91882494582086001678942224) (lf 117659958689846) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412361) (lf 747682760227078164) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367650955440) (lf 135249997512726) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 95667109314694) (lf 1144024264971190339) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 864786790262095912) (lf 135801968320663) (lf 135801968320663)) (node (lf 712777) (lf 1130512370469748792) (lf 712777) (lf 712777)) (node (lf 2039929) (lf 9076734929752535203888) (lf 2039929) (lf 2039929))) (node (node (lf 1835164) (lf 918829986595848208) (lf 1835164) (lf 1835164)) (node (lf 4094009373) (lf 8855401020266358947884) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 82472767504396) (lf 15101321425) (lf 15101321425)) (lf 3490065)) (node (node (lf 90673421184014633310388236) (lf 7527091322972686172188) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217785703672605851654) (lf 1080981565829988430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 130851414065166) (lf 132506789404873) (lf 132506789404873)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 131954818023496) (lf 16308953267) (lf 16308953267)) (node (lf 101553901350691461298454544) (lf 1130504671606538262) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 68727329169461) (lf 7305739405685070168100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 1080981565829988419) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 1116992771199516712) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608356753915930) (lf 13153894427) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933496) (lf 9076689898154307928120) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125906229502117) (lf 1144014369366392848) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 8855401021365870575662) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 96766418878476) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 61026184060967) (lf 15033172008) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028805) (lf 698136016963354636) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930637) (lf 91269397528596) (lf 68727060930637) (lf 68727060930637)) (lf 3539291))) (node (node (node (lf 1155085) (lf 112155286634531) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 16643981390) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 16845668388) (lf 14430134419) (lf 14430134419)) (node (lf 9298262528114529304756) (lf 127554355527716) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838659603) (lf 12080021520) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 123151745400872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 1130538760359821392) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 8781695128555888640080) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035927981531652258) (lf 138546787237904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1441187618913452080) (lf 9150449851752004452406) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547813) (lf 7674521152677973508110) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 131403384971407) (lf 136350985551916) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 1130531059214909452) (lf 15772246155) (lf 15772246155)) (node (lf 132507192058031) (lf 7305649325995941199894) (lf 132507192058031) (lf 132507192058031)) (lf 3309933)))) (node (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 12080234548) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232238784527) (lf 1130531059349127182) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 101165136543766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 900825483422752832) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 139654083887216) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1130517867491098672) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421687) (lf 135251071254566) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478020865789331144716) (lf 136347495235600) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 8855220876281263800364) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 6124958620587021942796) (lf 16980353181) (lf 16980353181)) (lf 3350935)) (node (node (lf 11745452171) (lf 138548935098396) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 1144026463994495052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 7674674275065304383502) (lf 16577781959) (lf 16577781959)) (lf 3195205))) (node (node (node (lf 1105927) (lf 112163272884240) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 138550679928886) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434513) (lf 1130511268542185492) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986913395) (lf 7305658340891777351716) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398541) (lf 1080976068271767619) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076626847213796245654) (lf 1080959575597105192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696393) (lf 1130534360702631992) (lf 696393) (lf 696393)) (node (lf 66528440295481) (lf 127555160834096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 1116988373152940048) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 819750794927980590) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 7231862344203410636812) (lf 876645) (lf 876645)) (lf 3490073)) (node (node (lf 97318390292621) (lf 8855392004271011168284) (lf 97318390292621) (lf 97318390292621)) (node (lf 963880284776317062) (lf 1117024657037197390) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 6493929535256949604372) (lf 136904835899593) (lf 136904835899593)) (lf 3359055))) (node (node (node (lf 13356032135) (lf 639043) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 13690847308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 1130531059885998102) (lf 132506252353741) (lf 132506252353741)) (node (lf 134706483601589) (lf 7305793448880598712356) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801187861) (lf 1144052852273938499) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 1080969471201902632) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056413) (lf 1130531063107223622) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 9076734934150581715000) (lf 1024123) (lf 1024123))) (node (node (lf 1026915284114751620) (lf 1116998268757737488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 9298276001523035996206) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 9076626823570268815372) (lf 7852597349) (lf 7852597349)) (lf 3326251)) (node (node (lf 91276186993368266130636814) (lf 17046683688) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035271) (lf 738675560435449868) (lf 128107132035271) (lf 128107132035271)) (node (lf 110016382146554406048989228) (lf 7674674278363839266836) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 878297596391964716) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 123159530176596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704818709) (lf 882796796832153638) (lf 5704818709) (lf 5704818709)) (node (lf 69827109511255) (lf 134151425392676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100065692762246) (lf 13690830864) (lf 100065692762246) (lf 100065692762246)) (node (lf 499739) (lf 1080980466318344232) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 1071984265065775208) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529118) (lf 130855843250256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786663461) (lf 1135023662652096528) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559217) (lf 8855392018564662329398) (lf 12953559217) (lf 12953559217)) (node (lf 7449944167) (lf 6125057700878335901710) (lf 7449944167) (lf 7449944167)) (lf 3473717)) (node (node (lf 8781505959783715651750) (lf 100067235512366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 1130537656284774412) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 9002749780780306956310) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309935))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 116559910174766) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 698140415144149006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 8560036930209727168534) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049483) (lf 918841538044854318) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 123159664394326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 91269867864102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113038991888536552793096246) (lf 96768163708966) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3825393685) (lf 16107044880) (lf 3825393685) (lf 3825393685)) (node (lf 94905178124558540946620442) (lf 1117010363385823272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 138004682096748) (lf 6241755165) (lf 6241755165)) (node (lf 1148555360443678942) (lf 16509747308) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57728185999399) (lf 1144052852273938448) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 8560027918612425900046) (lf 7449927719) (lf 7449927719)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 62125695672337) (lf 136351522422836) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364581849158054887438) (lf 1130537656418992142) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312604388730732592) (lf 8781587010278994346006) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961593089371192508422) (lf 1135012667535679552) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135802102669463) (lf 864785690750451752) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1130534360165761072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805189939383) (lf 882802291236175920) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10537312397) (lf 864785690750451728) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 7527172396562072010796) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 78074720927756) (lf 8523604055) (lf 8523604055)) (lf 3195149)) (node (node (lf 59926403964941) (lf 954848888546983964) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 8855446073854818779212) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642281) (lf 7674737325460087685134) (lf 66528037642281) (lf 66528037642281)) (lf 3162439))) (node (node (node (lf 4764917767) (lf 139646432993296) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 137998642282516) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 6789194542823244169252) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 131948912164931) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 1008905279020367912) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900407449786155080) (lf 936856485035114564) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775554793) (lf 135251742343216) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 1116991671687872528) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 9371864819434403758126) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 9002749775282748817420) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 846773498580123812) (lf 12080021544) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535120453701) (lf 9150666041026793046100) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465800) (lf 7231862348601457147924) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211601))) (node (node (node (lf 1638534) (lf 15033983072) (lf 1638534) (lf 1638534)) (node (lf 101716973740181) (lf 136353133035596) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430984) (lf 10403102742) (lf 131956429430984) (lf 131956429430984)) (node (lf 136905641074869) (lf 8560181053094384680996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136348821) (lf 85767141687312) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 112155421147176) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1130538759688732742) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 134152767569976) (lf 2056427) (lf 2056427))) (node (node (lf 88859811084653856798556166) (lf 954875276826345488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 6051198666989325418510) (lf 7315693605) (lf 7315693605)) (lf 3522861)) (node (node (lf 131403519221931) (lf 109962706092076) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638012101) (lf 1130504670935449612) (lf 15638012101) (lf 15638012101)) (node (lf 69826438324303) (lf 8781587009179482718228) (lf 69826438324303) (lf 69826438324303)) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 62125695688749) (lf 136351119769646) (lf 62125695688749) (lf 62125695688749)) (node (lf 936861435992506508) (lf 1130494775464869902) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856946225) (lf 7674638250666331865110) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112710479093893) (lf 900818886352986164) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 139652339056726) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 1130537658029604902) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672231) (lf 101166210285606) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 153935386165268) (lf 95660598951952) (lf 153935386165268) (lf 153935386165268)) (node (lf 1548443) (lf 1117024657037197352) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 1130537662861443182) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 57728186064937) (lf 100066027552796) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 1080973869248528456) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 6494001589552452780046) (lf 16040927463) (lf 16040927463)) (lf 3408193))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 62126769446929) (lf 112162400469046) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412365) (lf 1130485979774369812) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 10067214358) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9597698182) (lf 1080973869248479299) (lf 9597698182) (lf 9597698182)) (node (lf 105015642742935) (lf 1008900880973791272) (lf 105015642742935) (lf 105015642742935)) (node (lf 712789) (lf 11812429872) (lf 712789) (lf 712789)) (node (lf 9150697582724241866934) (lf 8560226095687728234544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414155484147122316) (lf 1135001672419213328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 6051207673089068548108) (lf 17114587351) (lf 17114587351)) (lf 3244303)) (node (node (lf 59926403915789) (lf 783712102304301084) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 1080980466318344270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487591464) (lf 114358739402766) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293511))) (node (node (node (lf 1368199) (lf 11544059948) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487368) (lf 1130494776001740822) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 68727597867093) (lf 8781442902787499622436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 1080980466318344259) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 918834384642424872) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1071964473856475204) (lf 778315) (lf 778315)) (node (lf 136905708437736) (lf 7674737348549831868472) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414891845003001860) (lf 100060793061392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 1116988373153202222) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 747674511205515276) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 846773498580074636) (lf 639016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 57729796874311) (lf 9150666047623862812768) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 9076536755975767752724) (lf 16040943787) (lf 16040943787)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 14362001486) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 882795697320525860) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513076) (lf 108862657576996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954862087049461892) (lf 327696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 1117004865827602472) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 138002668814416) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 134153707094086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875364007) (lf 117653516173328) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 8855446060660679245876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 6493929531958414721038) (lf 15638241477) (lf 15638241477)) (lf 3506479)) (node (node (lf 131404458762415) (lf 117659287601196) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302231115) (lf 936833944040112140) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735787) (lf 6125057705276382412822) (lf 140203907735787) (lf 140203907735787)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 35737416622097) (lf 105565196386356) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523139655) (lf 882790748645785614) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 8560117995003019984918) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891447050372) (lf 1135006070465912884) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 139653010145376) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667543) (lf 891809493645049904) (lf 7986667543) (lf 7986667543)) (node (lf 136905775440055) (lf 114360350015526) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269907) (lf 112155286634512) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 7084333445201925619756) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 5460875833932270125068) (lf 14832803997) (lf 14832803997)) (lf 3219847)) (node (node (lf 11745468587) (lf 117658213859356) (lf 11745468587) (lf 11745468587)) (node (lf 46734412128261) (lf 1008918473160114252) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 8560081961807954444302) (lf 16577847527) (lf 16577847527)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 105557613084688) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 123157516910646) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523123217) (lf 1130494775867523092) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507124760752) (lf 6494001601647080685604) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 26939175854093) (lf 112155421147203) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010591510958326464662) (lf 918829986595848232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991319) (lf 1130517868027969592) (lf 991319) (lf 991319)) (node (lf 66528440393833) (lf 114361021104176) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1835200) (lf 95662746484752) (lf 1835200) (lf 1835200)) (node (lf 8389107757) (lf 8855446056262632734764) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 6125057699778824273932) (lf 15101305041) (lf 15101305041)) (lf 3522833)) (node (node (lf 90673421238059478307651596) (lf 9298077833243826683932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 1117010363385823310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 134149948997646) (lf 136904835915977) (lf 136904835915977)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 136352864600136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461164236816) (lf 1130511268676403222) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 112434528969722038816768052) (lf 8560118002699601379364) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3557007381) (lf 1135024762163740739) (lf 3557007381) (lf 3557007381)) (node (lf 35737953542185) (lf 1144014369366392872) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 13154607172) (lf 1827037) (lf 1827037)) (node (lf 136905708339384) (lf 108863999754296) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 125906229436549) (lf 918839882200645648) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309039) (lf 9371909855430677545006) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 7231952416195958210572) (lf 1990819) (lf 1990819)) (lf 3227943)) (node (node (lf 61026184060943) (lf 16107044904) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 1130481581190922252) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 6789194534027151147028) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 42333143932939) (lf 112163272884264) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025301) (lf 16912449614) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 792724804284579878) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040562678857908) (lf 1098968476817391652) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838921751) (lf 12214255632) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261812) (lf 131948912164904) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321749) (lf 13959299099) (lf 6510321749) (lf 6510321749)) (node (lf 139104999932092) (lf 127557308317776) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1035923583015338118) (lf 139646433083408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575609) (lf 9371810780636921724982) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 8781325797102559870990) (lf 15369543845) (lf 15369543845)) (lf 3375413)) (node (node (lf 131404458746023) (lf 138550008840236) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 85221547278348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735727) (lf 8560027923010472411158) (lf 140203907735727) (lf 140203907735727)) (lf 3342701)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 26941055115281) (lf 116560312827956) (lf 26941055115281) (lf 26941055115281)) (node (lf 61028331806735) (lf 85221681496078) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510992464) (lf 107762206408726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43431850270731) (lf 918839882200670272) (lf 43431850270731) (lf 43431850270731)) (node (lf 105015777091735) (lf 138555109113976) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 1044931880975925296) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 8560118009296671146032) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164980977407000588) (lf 138546786926608) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 9371729710346070769708) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 6789041407241773760524) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 15772016811) (lf 139648446742556) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 7896161338824648720460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 8560117990604973473806) (lf 16577781927) (lf 16577781927)) (lf 3227973))) (node (node (node (lf 1543626759) (lf 5235040272) (lf 1543626759) (lf 1543626759)) (node (lf 105564995961004) (lf 139650191573046) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388905489) (lf 891797948303196180) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225005488064806924) (lf 1117004865827602499) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9076653869361651826838) (lf 1116988373152940072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991317) (lf 1130537659237564472) (lf 991317) (lf 991317)) (node (lf 8121147449) (lf 1071953475720282160) (lf 8121147449) (lf 8121147449))) (node (node (lf 352291) (lf 1135002771930857488) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 9297978763947629002798) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 7305649320498383061004) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 95119232770189) (lf 8855446047466539712540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 1144046255204073550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803273) (lf 7674521155976508391444) (lf 136905372803273) (lf 136905372803273)) (lf 3408207))) (node (node (node (lf 1097860) (lf 14227767363) (lf 1097860) (lf 1097860)) (node (lf 93091568025198314593337380) (lf 116561923440716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 137998776500246) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104933028053) (lf 8560172045895129923620) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99516339626131) (lf 10469212176) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 1116998268757737512) (lf 8120639541) (lf 8120639541)) (node (lf 1810587) (lf 108862053908550) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 114361557975096) (lf 1040507) (lf 1040507))) (node (node (lf 1026919682161262724) (lf 1144019866924613648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575599) (lf 9372080992216517935150) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 101164465455116) (lf 7047258181) (lf 7047258181)) (lf 3375405)) (node (node (lf 91277957943850287122169894) (lf 95669054717996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399367) (lf 1130493675819008012) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 42334217707533) (lf 810742495423397932) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 131955623329876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433429) (lf 1130511269750145062) (lf 7852433429) (lf 7852433429)) (node (lf 69827109511223) (lf 6789194543922755797030) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117657878806662) (lf 638992) (lf 117657878806662) (lf 117657878806662)) (node (lf 516147) (lf 1117009263874179112) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1130534363923857512) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529086) (lf 135253889826896) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 31338833174565) (lf 1144030862041055248) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953526449) (lf 8855392024062220468288) (lf 12953526449) (lf 12953526449)) (node (lf 7047274567) (lf 6493992582353198022670) (lf 7047274567) (lf 7047274567)) (lf 3506485)) (node (node (lf 8781442908838841073806) (lf 105564793733166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 1130538755796418572) (lf 59928820162573) (lf 59928820162573)) (node (lf 9372026984762366017710) (lf 9076536757075279380502) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 26941189365801) (lf 117659421818926) (lf 26941189365801) (lf 26941189365801)) (node (lf 112713566560397) (lf 1130485979371716622) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 8781397859094644441110) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093899) (lf 95662746656814) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 137999850242086) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672243) (lf 7305739406784581795878) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 188437) (lf 16643981328) (lf 188437) (lf 188437)) (node (lf 1564861) (lf 1080987063388209192) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 138005084799084) (lf 8389369885) (lf 8389369885)) (lf 1148555360443678910)) (node (node (lf 31339370061861) (lf 10469310492) (lf 31339370061861) (lf 31339370061861)) (node (lf 680003) (lf 9372062987713613070400) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 8781388847497343172622) (lf 7986798663) (lf 7986798663)) (lf 3473723))) (node (node (node (lf 1155205) (lf 3441023) (lf 1155205) (lf 1155205)) (node (lf 35737416572945) (lf 138550545711156) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465358) (lf 1130538755930636302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 9076734915458884042774) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370723237347941498886) (lf 918844280247222339) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 100617327796375) (lf 918828887084204072) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 1130537658700693552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363734) (lf 107763951239216) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12684861589) (lf 918828887084204048) (lf 12684861589) (lf 12684861589)) (node (lf 4362575917) (lf 918828887218683948) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 6051198665889813790732) (lf 8523604047) (lf 8523604047)) (lf 3244301)) (node (node (lf 26941055082509) (lf 1134992876326158364) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751488355205487820872) (lf 9076689875064563744782) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211591))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 131954281152576) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 1130534358286712852) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 7231916400593078714404) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 136347495546947) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1116991671687872552) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 136905775554745) (lf 7674728341350577111096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351717) (lf 1135006070465789968) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 963865983540903982) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 9076536751577721241612) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 792728653582860428) (lf 12214255656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4899528773) (lf 9298239993616737894484) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621449416) (lf 7305649324896429572116) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244369))) (node (node (node (lf 1638532) (lf 16107044899) (lf 1638532) (lf 1638532)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 8781541981979301953572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 810733704834072708) (lf 954848888546885648) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 954875276826345512) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 13288128539) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 9076734941847163109446) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120682653817520134) (lf 1080976068271767568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 7674512145478718750734) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 97318524477583) (lf 112161729380396) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 882790748511567884) (lf 15638077641) (lf 15638077641)) (node (lf 69826438291535) (lf 114359142055956) (lf 69826438291535) (lf 69826438291535)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 138550143057966) (lf 35737416622121) (lf 35737416622121)) (node (lf 990906280989769868) (lf 792718756098211854) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856913489) (lf 96767089967126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552966797) (lf 918833285130903604) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 131956428636256) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 16845684774) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 8560181054193896308774) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 237595) (lf 98959536488464) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 1135039055815114792) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1130538762373087342) (lf 15101304989) (lf 15101304989)) (lf 3162371)) (node (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 9150548940839411433544) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 6789149494732342476814) (lf 16577798375) (lf 16577798375)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 548880) (lf 10000375941) (lf 10000375941)) (node (lf 91880723694654925561987088) (lf 12214452278) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843434573) (lf 738675560972320788) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124957392) (lf 130851950936086) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11678113930) (lf 1117002666804314179) (lf 11678113930) (lf 11678113930)) (node (lf 135802505322663) (lf 1080958476085461032) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967255) (lf 16845766704) (lf 8120967255) (lf 8120967255)) (node (lf 9372063017957162926262) (lf 936845486764720176) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15101075613) (lf 819750793317302288) (lf 15101075613) (lf 15101075613)) (node (lf 4094074909) (lf 1008900880974069804) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 6493929530858903093260) (lf 1843297) (lf 1843297)) (lf 3408145)) (node (node (lf 90671650296583557193433100) (lf 8855220867485170778140) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 1117009263874179150) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 127552879132686) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342663))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (node (lf 16308936883) (lf 13422411848) (lf 16308936883) (lf 16308936883)) (node (lf 101553310987325458780586000) (lf 792718756635082774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727597867061) (lf 96768029491236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 1117009263874179139) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 100060793061416) (lf 3825655849) (lf 3825655849)) (node (lf 778267) (lf 1130537660042870852) (lf 778267) (lf 778267)) (node (lf 1121531563521933496) (lf 8560181064089500958776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044026257412) (lf 1116992771199516688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 8855392014166615818286) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 6789194529629104635916) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 1433647) (lf 14227767336) (lf 1433647) (lf 1433647)) (node (lf 7047028807) (lf 9298240000213807661152) (lf 7047028807) (lf 7047028807)) (node (lf 1126030764498567338) (lf 90169885884436) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391835))) (node (node (node (lf 11476787339) (lf 17046683715) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 15033172046) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 90170356236324) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618382004) (lf 114360215797796) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087519248516) (lf 11543085072) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1116998273120780468) (lf 1135019264605519912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1663131) (lf 1130534362313244752) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 135253218738246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338427527) (lf 131948912164880) (lf 127005338427527) (lf 127005338427527)) (node (lf 1441187619047702576) (lf 9150593965840568942644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 6789077437138304417806) (lf 15638241445) (lf 15638241445)) (lf 3522863)) (node (node (lf 131403519221903) (lf 123156845821996) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 1130517865075179532) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090799) (lf 6789140491931134230550) (lf 132507192090799) (lf 132507192090799)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 62126769446959) (lf 109963242962996) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806791) (lf 891797947900542990) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695729) (lf 8781478923887937257494) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 918828892453707914) (lf 918834384642531382) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957911) (lf 136355548954736) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003847) (lf 1130512369932877872) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 127554489745446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269899) (lf 5234819088) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 7527055302971760164908) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 5534662810227242549260) (lf 16980353229) (lf 16980353229)) (lf 3293443)) (node (node (lf 11611234443) (lf 131951865233436) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 1080976068271784012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 96766553096206) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 109955995164688) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192783) (lf 1130500273425743892) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367650955440) (lf 6789149506826970382372) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 44531361898509) (lf 112163272900684) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 95662746484776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 1130531062167699512) (lf 8120967253) (lf 8120967253)) (node (lf 8121147509) (lf 1044931877821808688) (lf 8121147509) (lf 8121147509))) (node (node (lf 15033958556) (lf 954858784151683088) (lf 15033958556) (lf 15033958556)) (node (lf 8389107741) (lf 9298167914032467279916) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095056) (lf 6493992581253686394892) (lf 123709958095056) (lf 123709958095056)) (lf 3408153)) (node (node (lf 90673421238059478307602444) (lf 1080949679992717340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023060679) (lf 1144031961552699470) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 135249460641806) (lf 136905372803301) (lf 136905372803301)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 13422362691) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1130512368188047382) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641320661) (lf 828752498637864996) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704491029) (lf 1144031961552699459) (lf 5704491029) (lf 5704491029)) (node (lf 4362543157) (lf 918839882200645672) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 16845930564) (lf 1810643) (lf 1810643)) (node (lf 136905574121656) (lf 936849884811231288) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 810742502000967812) (lf 105558351282192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341879) (lf 8855446057362144362542) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 7674674273965792755724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 61026049810471) (lf 16643981352) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 1130484879725854732) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 792714905525813268) (lf 62129722466349) (lf 62129722466349)) (lf 3375457))) (node (node (node (lf 42332338626565) (lf 116561319460904) (lf 42332338626565) (lf 42332338626565)) (node (lf 103915996881045) (lf 17046683726) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1130500274633703462) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 11006738468) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 12885426192) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 136347495546920) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 16846028880) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 1071971067906326608) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035927981061849222) (lf 1080980466318344208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 963870381587415094) (lf 12953575601) (lf 12953575601)) (node (lf 1099005867796758692) (lf 9076473702282449567758) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3391797)) (node (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 137998105411596) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 738672809508896790) (lf 140203773485231) (lf 140203773485231)) (lf 3244399)))) (node (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 62125695672361) (lf 117659824472116) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028197523471) (lf 137998239629326) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225344864161882050265136) (lf 7674737329858134196246) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 43431850270727) (lf 954868679756505152) (lf 43431850270727) (lf 43431850270727)) (node (lf 135802505339063) (lf 139654620758136) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 96767426002992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323415) (lf 828759095707631664) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164998020038606868) (lf 139646432772112) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 6510338127) (lf 7305550241306580729868) (lf 6510338127) (lf 6510338127)) (lf 3514795)) (node (node (lf 8633859947400709554314) (lf 810733698323644444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 9150539935839179931724) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 8781478919489890746382) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 2617368583) (lf 116553870237712) (lf 2617368583) (lf 2617368583)) (node (lf 131953275027628) (lf 112163071557696) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192781) (lf 1130512368053829652) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 747687705345048612) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090457605750796) (lf 1144026463994478659) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653868811560468630) (lf 819754091852234792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794697) (lf 1130538758749208632) (lf 794697) (lf 794697)) (node (lf 8121131113) (lf 11812044848) (lf 8121131113) (lf 8121131113))) (node (node (lf 1351843) (lf 1144009971319816208) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 8855301942174068244526) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 8560027917512914272268) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 103915728511141) (lf 9372026939125384740892) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 8855401042256591503444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 82473304375316) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457359))) (node (node (node (lf 13422870660) (lf 14362001475) (lf 13422870660) (lf 13422870660)) (node (lf 93091568025198314593337364) (lf 117661435084876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 1130534358420930582) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028021) (lf 9002893903664964468772) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117108525670547) (lf 783712100156669968) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 918844280247222312) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 138001997725766) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 127555697705016) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113556504708) (lf 109956397858832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 7084369478396991160372) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 7674737324360576057356) (lf 7047258149) (lf 7047258149)) (lf 3391789)) (node (node (lf 91277957880799342247591950) (lf 98967589650476) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012103) (lf 747682759690207244) (lf 15638012103) (lf 15638012103)) (node (lf 69826572574799) (lf 107762072190996) (lf 69826572574799) (lf 69826572574799)) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 918828892922937388) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 136353669906516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1130512369261789222) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 7231916401692590342182) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117659959222418) (lf 14227767312) (lf 117659959222418) (lf 117659959222418)) (node (lf 516139) (lf 1135023662652096552) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 1130537662458789992) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 15570141288) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241189) (lf 1117010363385823248) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 9150548936441364922432) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 6789140487533087719438) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 8781505959783715651726) (lf 109962840309806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 10403020812) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 90170020102166) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3408241))))) (node (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 123156980039726) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989769924) (lf 738675560569667598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856946281) (lf 91269531746326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835723) (lf 1135014320159031342) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1071947981182058534) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775538391) (lf 8560118003799113007142) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 466967) (lf 16912449552) (lf 466967) (lf 466967)) (node (lf 1548467) (lf 1117015860944044072) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1269868) (lf 15101305045) (lf 15101305045)) (lf 1148555360443547838)) (node (node (lf 57727649128485) (lf 94568469331996) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 918844280381472840) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 9002749776382260445198) (lf 7986798631) (lf 7986798631)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 62126769446953) (lf 139650057355316) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 9529679886) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 114359276273686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593105863934074886) (lf 109956397858883) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 135801968418983) (lf 94563234840616) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1130538758212337712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363702) (lf 7674737344151785357360) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14832345237) (lf 94563234840592) (lf 14832345237) (lf 14832345237)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 6789068428839538032652) (lf 15101321431) (lf 15101321431)) (lf 3162383)) (node (node (lf 59926672416805) (lf 7527046286976412385308) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 9298167931624653324364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 108861181181966) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227975))) (node (node (node (lf 1171591) (lf 878296495806578716) (lf 1171591) (lf 1171591)) (node (lf 3691405331) (lf 136352327729216) (lf 3691405331) (lf 3691405331)) (node (lf 62127843385361) (lf 1130537656821645332) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 8560081973902582349860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 139646433083459) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 1135006070465789992) (lf 66524279136309) (lf 66524279136309)) (node (lf 761931) (lf 107762542280772) (lf 761931) (lf 761931)) (node (lf 136905775456441) (lf 882806689282687032) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29140078370853) (lf 864791188308672528) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 1008901980485697582) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 90169349013516) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 846773498580123788) (lf 12885426216) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 57729259987013) (lf 9372062998708729348180) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 8560027921910960783380) (lf 7449976939) (lf 7449976939)) (lf 3211609))) (node (node (node (lf 1006739467) (lf 16107044931) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 139651667968076) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 747687708499165220) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 9002902910864219226148) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954848892909928580) (lf 1116978477548142608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 963882476215304232) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 16845946950) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 114362497499206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120685952352403462) (lf 1117004865827602448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 1008905279020580916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 8781316789903305113614) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 131403519221927) (lf 11543363628) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 891797947766325260) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438094895) (lf 127553281785876) (lf 69826438094895) (lf 69826438094895)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 26941189333009) (lf 139649654702126) (lf 26941189333009) (lf 26941189333009)) (node (lf 990904631520952460) (lf 1130500273023090702) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913457) (lf 7305739397988488773654) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774704907278172292) (lf 98961281540148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855654) (lf 136354475212896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667591) (lf 1130504673351368752) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672183) (lf 9076689888258703278118) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 221203) (lf 100059182333968) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 1144046255204073512) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 16846274670) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 3154485291) (lf 10469621788) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 8855446071655795523656) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 91268994875406) (lf 15638257863) (lf 15638257863)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 107213926793232) (lf 11074117765) (lf 11074117765)) (node (lf 91882494649641645491191848) (lf 116560447045686) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 44535523155985) (lf 1130493676355878932) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507124957360) (lf 134150485868566) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11678113926) (lf 1135017065582231619) (lf 11678113926) (lf 11678113926)) (node (lf 135802505322647) (lf 1135001672419213352) (lf 135802505322647) (lf 135802505322647)) (node (lf 794711) (lf 1130511270958104632) (lf 794711) (lf 794711)) (node (lf 9372058511608756486326) (lf 8781587024572645507120) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1573020) (lf 864786790262095888) (lf 1573020) (lf 1573020)) (node (lf 8389107765) (lf 9371900847131911159852) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 7674521151578461880332) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457297)) (node (node (lf 90673421238059478307651620) (lf 9371729701549977747484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 1135023662652096590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 9530343438) (lf 136905372803303) (lf 136905372803303)) (lf 3375437))) (node (node (node (lf 10134610055) (lf 11677491246) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 1130500273559961622) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66528305913909) (lf 7231952429390097743908) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 1144030862041055299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1008906378532012072) (lf 66524279136297) (lf 66524279136297)) (node (lf 614427) (lf 1130538759554515012) (lf 614427) (lf 614427)) (node (lf 136905708437688) (lf 8781541992974418231352) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99517413499013) (lf 1135007169977434128) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 9298113871936450363438) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 7305703363693911605260) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 26941189316623) (lf 14362001448) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 138004682096667) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 6494001592850987663380) (lf 68727060930667) (lf 68727060930667)) (lf 3490139))) (node (node (node (lf 7453250302387237781643) (lf 94568939094056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 16107044942) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1071946881670430756) (lf 16309215443) (lf 16309215443)) (node (lf 9150688575524852891828) (lf 8781695104366632828964) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1237015) (lf 11677319184) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1144026463994478632) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956932425629850) (lf 1130537660848177232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139105000128700) (lf 1044949470007853136) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 819750800901554310) (lf 136347495546896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047669808) (lf 7527136373262611120182) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 7305586271203111387150) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 131403384971431) (lf 131952938975276) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 1044920335097200652) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735783) (lf 7231862349700968775702) (lf 140203907735783) (lf 140203907735783)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 62125695688721) (lf 112162266251316) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523106831) (lf 1130512367651176462) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722499121) (lf 9076626829067826954262) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918828892453707908) (lf 1135007169977540662) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669491) (lf 138554572243056) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 936845489918836784) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 130853024677926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286173) (lf 131948911853584) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 6051171644292049518604) (lf 14832738461) (lf 14832738461)) (lf 3326211)) (node (node (lf 15772000427) (lf 136349911810076) (lf 15772000427) (lf 15772000427)) (node (lf 97926090784102505085681668) (lf 1117004865827618892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 7305739393590442262542) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 112155286855696) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 136351656640566) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412305) (lf 1130504671472320532) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506722107568) (lf 7231871364596804927524) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 44533509398543) (lf 954875276826345539) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925142) (lf 1008901980485435432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 138001058201656) (lf 794709) (lf 794709)) (node (lf 8121147497) (lf 8781695110963702595632) (lf 8121147497) (lf 8121147497))) (node (node (lf 303139) (lf 1080959575597105168) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 7527091332868290822190) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 6789140486433576091660) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 97318390292645) (lf 1144000075715428380) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497927) (lf 1080987063388209230) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 6051207677487115059220) (lf 132506789388489) (lf 132506789388489)) (lf 3539277))) (node (node (node (lf 13355901063) (lf 13690830915) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 139651399532616) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579145) (lf 1130517865746268182) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905641320629) (lf 101166076067876) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704687637) (lf 1135043453861691459) (lf 5704687637) (lf 5704687637)) (node (lf 3825639465) (lf 1008911876090232872) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 1130517868967493702) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 8781587028970692018232) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682631049378) (lf 1080969471201902608) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341871) (lf 9150666020136072118318) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 828739304498331660) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 61026049777679) (lf 16912449576) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 698140415009931276) (lf 13490512069) (lf 13490512069)) (node (lf 68726792233005) (lf 96766955749396) (lf 68726792233005) (lf 68726792233005)) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 783720904101576748) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 117661971955796) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433477) (lf 1130504672680280102) (lf 7852433477) (lf 7852433477)) (node (lf 69827109511283) (lf 9076870031144286797860) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 118209782145159) (lf 13422362640) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 963886874261880872) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 138004279427176) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 13959528528) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707295297670) (lf 1117009263874179088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 1080963973643878454) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 82472901722126) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 1071941932861472780) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 8781388851895389683734) (lf 140203773452463) (lf 140203773452463)) (lf 3285391)))) (node (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605713) (lf 123157382692916) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465414) (lf 1071941932995690510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 8781541974282720559126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863553039) (lf 963875879145463872) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107859607) (lf 139654889193596) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 138000521330736) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323383) (lf 9076626843361478115376) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038606860) (lf 783720896249823248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 8265006130714777223212) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 7674485122781442850828) (lf 8523620447) (lf 8523620447)) (lf 3547567)) (node (node (lf 1417261) (lf 918820090991149084) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 9298113888429124780108) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 9076626824669780443150) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))) (node (node (node (lf 4764852231) (lf 131948912074768) (lf 4764852231) (lf 4764852231)) (node (lf 131954281685166) (lf 12885540928) (lf 131954281685166) (lf 131954281685166)) (node (lf 53331750395921) (lf 1130517865612050452) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 8781397866791225835556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023082331250702) (lf 116553870327875) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1515577) (lf 864790088797028392) (lf 1515577) (lf 1515577)) (node (lf 991329) (lf 16845832248) (lf 991329) (lf 991329)) (node (lf 66528306077753) (lf 130853695766576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 819754091852234768) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 900815588220796974) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 738667311950757900) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 97318390243469) (lf 11543085096) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 9150548947436481200212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461640) (lf 6125057704176870785044) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539279))) (node (node (node (lf 13422870660) (lf 15033720928) (lf 13422870660) (lf 13422870660)) (node (lf 93091568025198314593222676) (lf 123158993305676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131955422757064) (lf 1130537656955863062) (lf 131955422757064) (lf 131955422757064)) (node (lf 136905641205973) (lf 9076680879959936892964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99516339626117) (lf 810733698323546128) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705081) (lf 954873077803057192) (lf 8120705081) (lf 8120705081)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 12348915768) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 1080973869248479248) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 114358605185036) (lf 7852630117) (lf 7852630117)) (lf 3457325)) (node (node (lf 91277957943850287122169870) (lf 100067101294636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 1130494775330652172) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 7674737328758622568468) (lf 69826572574767) (lf 69826572574767)) (lf 3539297))) (node (node (node (lf 81000833945388945089052676) (lf 918841537910636588) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 138552693194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1130517866820010022) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260727) (lf 8560081975002093977638) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870385950048390) (lf 14362001424) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 1144030862041055272) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 1130538761970434152) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544365527102) (lf 135255500439656) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31339370061863) (lf 1135043453861691408) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 7231862345302922264590) (lf 7986864231) (lf 7986864231)) (lf 3424567)) (node (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 16845471756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788374702) (lf 6789149499130388987926) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p24691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a82bc0a520ab1cac3d350538a8617f2828c5bd0aaa066c2f681fca09f009402d504d861207da825c02500b941261438164a08f0dec820426d84da098c190502ba05e40ac144c139051141162e385d8a087048c0485041824604ba81fc1e51f4940ae81587aa855b048c0168090854f1a142aa429b854e0ab41904295852a0a6c190503d827e05d2337c47f04e619ba144c587051140ee1508174a073066c1905037827216240b250358b223ea2819c1cd016140c63d5902b02c540be1c08585091e0eca816c27301d51aae35486ab0b263ef2815c7d30ea940863d590210b4940a626f8406a04f0734302823ea04b164c35790238aa2180a810c7d30fd9407e2d483b1203b1e8c3f44fd586fe159423b839a894b0e241eb8fd48947128c26e84a4a03711a425050198c7615bc2aa501788f20e6a300c3870c010aee2c2849707650ae615c830f0575403e09c900ea02b1d4c395c8070e55404e004800501f1404600280fa8aa7154c2a681e500a205ca807c57d00820592806c63b0d8a1aaa141c68d0d1e03f213fc283060e09fa7b4c0591ed1402e26c84d306c21c1a080c02500b6003c04940fd8202004407e4fa78d1e3e9a804c13d005e0552803c2e105ba2d92339c0c701c919b633985450cd9401636c850100f63f042eb81b3200720643afc8010ebd1d8e3ca8762a00315ec2d44fff8ae605727fec29d052e0c827fdc35f05653fe606380fa9e471ec440a87ba972710e4224844117253abe0ef86db1e451ab613480e4829304dc00e81ab029101a603480928d531aa42a686ac9d573ab475786071d553eee1ad8fba9fef0e1c283850907551dfe405877e832b070c0e5819501213fd623586469fe71e94401c80f10053fc603480aa9fdf05040ca801885130a240b24fed802615527f5c58907630e041d84fe9870201141d948058fee20127f3c24906413f9609f85970aa93f8e2cb804b02e53f867f089450c9625027f0c64d0c9e25e23b8c8070ee13f7e0b18fdd8bfe1fa27edc7a30f813f660c981f69faf10d42248914971710dc5c54f1f8db23c7a7eac02b07513f4e2c585bc9fa30d3c1b4439986fe0e623d1c80d0f453f3e09b81488dcf1b643734fcd8092017231ec6e10c793f2e1bf855b079e0e627e4c5fd03260c8231ec63d09dd1bc62ad83d10b5101b60c9806d0151199633286f0812f031c0734095812a001c04b4fc78a1e0e742044fc58dbe14ac35087069f8716ec22b86369f2b0d3c7ca4fc18666175c3754fbf8a5e0db43ed87dd0f211bce36f833d0a161bca7dec5291f693eee0c9823303f93ee636e85110cb61bd27dbc5010ba23c7a7dac6df06ba1c227d9c5150de503b621a85dd1df103a6074800901d9019609e80290ae209c40ad406380ca00140314713802e0044055471180061c4c3884fb18b920fca1dfc057077d3ebe29786ff0e6f3c643ea449b90161cda1dfc389093616641df4fad8ada16fa7d5c60f0af216aa7d4c13f053e05d27d3c3610e093e9609f859102e53e8e07d801701553e86099850d025d3e7e12883209f3b143c2064f9b8cc61b427ccc24905693e4e7c980a89f2f00d40754f9586520db27c9c01701f53e4606380fe8e171b7c3854f8f870e04f401b80189f1b11a42774c1f9842307c2774f8b8e921faa7c4c573006e0e9a3cfc7d30f3d3e1e07c801701511d2640787488e9f032419047198e321d3a037c11500dd1f263fb87c887730e241dc4f8587120eea792c0ab002e03e23decf250f793e0e2cd81749f03031c07c4f7f81c2037400c4f7d8a1e120a7bdc389077d3de67b2852e9eef0e242ce83be82ef04fc2ce81769eeb11a42444725900e1c923dcc8210f711fbe40387ee9ee718ec3344f718a1210227b7c50b1edb0d0c7b5c6dd0de51e6640787989ed316740ba4f678e7a1f5a3aec8150eb93d9640987d69ec71e7c3e9874c9ec314542074f5f86723d0a3e3c799101e1f1a7aec77710161cfa382c6df0e093d6e3cc880f0fd53d6608a80aa9eaf193419786e88fff1ffc30f4f558eee202c40b481f8b2617e22e2c81f10421dca2e1c5c30a8217127a9c54d0aa217e27a8c5410a8617e27a7c74310353d360388f428d4f164c3534f4b8c421ffe40f88210ff51c6e38d87fe9e5f0cc47974f498db614942ee86f89e7b0cb479e4f47862e08027a2c14102860c827a1c193038d3c5636d85dd1e293d0636e83470de91d4636c87509e7f001c0554f3d8db2141432686e89e773c9c1b54f398f161cf640a873c8e633c9c1b4471d8e3a1cc23bac8150ee93cde122825c9e3b3c743114f3581a219242424f338712165402b83ba9e63174c0d94f2f8a0a174c3754f2d84923cae0c9833f06413ca6086850502393c9e409878a8ea3141437446018ade0ea22ffc80d0ea102be2ff854b0c0102b6056800f015d1e4e41583690e3f1c7c3c9476d8e3e1db23f0c6db0a4a1bfa387c70f0fc214fa791cf230dfd3c9640088269e47209c3b4c8010ed11d9641087649e4311a42424f1f8c3e1bac78ec7fd102720544094f1b808e02aa78cc821103d3c5e19f81c29e2b0d4429286ff1e270db4788c81f10421e22787c51d14e11d0e38e87429e1b1cf440a872c9e1710d41b8c51d0a5d0dbe1b882f506dd3c2608684f9064e0472783c2150bc218825dcc3ed080d2ea65d4842b17713c16165834d06dd) (q (ReplayFast.packedGroup 6 0x1fac2d28605048204bc7d083450255431e1398480812f025c69e40c386fe019c7d5801f01861e5a862c06307ae013485e90c4818b431c01e813900c60f5c02683c11cda432c868904f1a7a025c0628df2812f0fe400f8067016a0dfc86480c308ea11e43908dc700fe009c08b8096a1930dfc03383f901864322868c1831cad433e010806707f2000a866c7850e75432e72d81831c9d431e03183d7078239b4026904f007a04e485e90c5218e37cc69e80c580ce007c1fc800320b2371a001c37f018a11e400190c98f2e0e5a863c04d0afa1bc435c87eb0f323eac82c8d24a18b416486140c38006030c07d50c39b8637ba860c1071be542fe7d58d24a17b0134834d06900b5399e28384828cdf399c33790bb820a3712816c6191c9939766f78e5f205a397283bd0050c3217fc2d64755807a41dc3aa87ab1ffe39aa71fc41b1ef6165471f4e6f88363dec2ca8e6ea137029484d8396a0ff37c46f78d2b082e00fc03383f920fe02926e1c1051b853eae00f8faaa1731c9c05050b7839e058a85ac02b0ad60e9a859c4171cd542c62be85891cc53cc60e78f30a15f00ac026805c9bf315ac2b48def1bf240760108fd48b5740742d54dfb891e37ea0bfc17f1ca638d40c08e42a15b120c2728408a157012c79250a98922124c73450a78f8a1e6a2d6c7e90b5716b429b85aaa14b12446954e658836105c732460188fe18021dcc04d0771094e0268252a1470fbc037507f8e521cac3cc87a720eb0e6429b83b0a0d3002407d5061816e02d469a50379a660fe471b50319eb63f0280cce4f07f234da80bcfc10ab600843f58799073540562bd83b0a00b00f40e7857d02c53f062ad85a69f6f15ec30c83b11fb611427d5c3f91f953e4e36a863b0da53cbe79787089f0f3d4c3524f57882e10546c24f31814a40540b14f2f8f5a1d5c0b1417f9e5e391c0bf8e3a9e5f060c0c58e329e4b079c410c59702e5094e2c78252902b164c83f480f8db23eda406c57d1f550a262be828890171604818480986664012403c04f1f0d20060278f928fef013c79247e786663cc23f2c04700b51f8e1e690748fbb182c83447db870e406215dc38105751ab606486ac8ddb1b647e046658dba199208ec10d0239053636c86ec826f04dc0a6414b826e052a08fc10d023d048608681208233043408c411b821a046a1cac37f07290e5e1bf839682cf04e40b343b387020eca0b1c13902c51bee36d86fa8e031b6c38046fd8db61bf237cc6db0df11f4e36c8f2e8fa31b647ab46e98db21ba21d7c381075d1bae36c86ea8dff1b6c37f479587a2405a3a2c7950e891cce3ca87328f071f743c147b58fba1f6a3c3c7dd0f691ce63ee873883231e1c0c847178f0e1c5a38ac7d30e291eae3e987aa8f6720043d9472f90021cba3bbc80b0eed1d6640a87588e1b205438647b1902a1ec23c2c8210f091df6410877c8f9f1fdc40447c5900e1f12391c80f0e45000e40680028a7f1f9c29f47cd8fca14fa3e5c7e30a7d13463e884d08f0b1f2c26847838f9e13423acc7cd09a10c0e3c283028e1b1e0c18141918eb20642001c70d00051c5638a80028e2f1c5c0014fff8b12011420b83b09feb00fc8304feb8092413a7d9c045206d3ec609e8ffe9f531b847fa41498ac60522384c0451fd50e2e1c58fb08e0f1b747d9464780aa3ea2067c113019d06763708646828305040ce47038dbe1c0a377c6df0e0d173636f870882e704fc0b94171827e05c21f9c38b07e504ae088812a82bb04f40ae415b827a056a0abc13d02ad056609e815882df04fc0b743ab870e0eaa239c6e30b990ef636e86ee84a70e241de41438286094a1c6c38d08e5055609e81548deb1b7437a4751866a1d421d3c387074d0ac602a82b0a06b015481a503f80a240fa7e2c3611f8905de02c81769f130e1c7c44f418a2a3d02850c03f008a35e284fc31706220ad284ec4690939426e39387968d730f4435c45398a7217a284cc63b0d5d40b62cc82a320193e0e23a902c82cb15f409c8f8302c9072e025813f03ca05ca0e2c1c50612072a84bc6070b4942560268f84a127019c05250178042405a848c04d211f16547c2508d8096016a845c05b211300ac1f35087847e3cac1204fe38092016a796c23f048207ce1af8f2c82eb012c09f8fe30b2e07bc0f98174a077012c81d47578f0e1d5a824c183209142161f7840c82eb05d47efc29306413eae0c081391f5607447ef5083808e0172840cfdd0b4d41fe1c3863b203217d435746b980421bc47ad90168513060c35c82891f073f742d442b1827e0ac47c14fa380923e8a79fcf3f00b50a8609f82a10b3605c281dc13f207519be362866ea02f0dfc2ad9016a0fb3ce41b35071870241c283dc59b0542403283cc13903ae058a1cdc37f073541de09c8164a09304e42be9048a06304e483081d7206141d62ac86bd200141ce2838534a0e312441d9405380a63dea337c63b0ade19ba81dc59b20753dde02c8f769f5f147c7d7506fa0a616fa836c11720d70d940974727901a1c9a3fac8070fe941a60d4856107fa41123c0c8210f020c0a833c37b0481419631d86a4a0c7039c1ce8090a0c3160420e83b0a0bf15442fe43bb87120eea82ec3890b1e0eee1ee83ba9ed304fc7b4448b8d2a0ae2243c48709aa122a815c0452055416e34a84a287530e1c1d45059804e) (ReplayFast.packedGroup 6 0x3ffc3d3872b007e105c00180b7039e029a001c0031c9901fe0018063078239b403f8e331c7202dc1ee804d07ae38fc71d904f1c6e186481b8d33089e429c7d5407f9cda018c0018e6b07820f7402683d7209e4184026803d014602042be807f0302186415190051e6217fc03387e91f8234e2040c1cf007a39bc72d8d3d00ce007c1fc80a50e521c9c3cc87230f820e64040844f0a6e087479840a3a0c201347238e451a6a15f47d583f90f361f1405182a3205a113a051ce471f561e643f5855b0b4a18348248e4a80ff060483b40039b12018c1e08e6d00060f741f1807f0f91025e2488dea80ff000c051806307c61ac41e08e6d0186105c2c48fff0f4a1e9c3d687990f8a1d5c03f80b5012e0de409c802700b6003c00884510c0a12fc22583f507ee410c69f44519cda3ffc3d287990d621144091904301ce0fd423a83950ac237d482381071ca911465ed8bd91a56041c2288d3682731ac42c48fff0f4a1e643d68757016a0de43d387c5082e19bc302813908960fdc6e481051be919be2c48fff0f4a1e643d68757016a0de471e8107020a37046178c2d08a30dec1788f2d05e50de601e80491fd63f8c004801b01fe3f541428d4302ce15a40eb8e651a81025e69c8feb1bde041c72790471b8501fe0618e6d082e018c1e08fff0f4a1e643d387c50e461c8403f8379097e36fc1fa8e61004a413c04b800f2085025e03183c1012d0de67f58d84827312d421f8dcd00420e5a04bc6b11cda025c228860512d612446fd8db70b1a37e42de40c380c60f747354097895a25aa001c0a30006018c7368417075a0f9c0158fe3012e37cc24881071ca625ac05a81051a7a411c6e340978d621af46b4837b05e637f40828dcd04e639e2001ce41014600f409c8063078239b40618e63009a0f5c827805b1cb634f404b801b004e019c1fc8df30006371a061ce6d018639ac151c04d06f1030e736806301861af435b8d69054637c41f3866f1cd10a8e1e0804d07ae413c02d8027218642fc3cd87250f8a360c6a340f1809a016a061c6b7007a04e40248feb1fc603c400480ff1ad20a8c0618d449ad31b0472b4d6387ee3f2a1bcc41b1cde3dec35b85990b2a39da078c0ef1cd60f5c72d86c10d6e1af472e8e4e8147018c1e08e6d01460f741f180f11af236046bf90a10b120de46b4849107661e943cc81051ac6009c02d8011020e35f46c390471a2d361e00f83f91faa0e5c7c18d8686f316240248feb1fc6345c004801b004e0fe407f8d63050a11e41cb87970bfe1e8c0b38709039a3d5c2c586270bfa08fc11e85cb06f207226dfc7091fb61132078c06301460f8c1ee83c11cda03c43e4ce391c6e105c01f87551bd612441d787a50f4e1c8c3e28d831a66041c0828e35208e36fa078c0a30f9203c26c1c0b500fd1f26736806307821f247ff87a70f8a1e9439187990b12105c1f18dc51b0602d47a9802700b6003c0088d4702460394073809108ea0fd41ca85610aca37d473984910cc62eca7a9ce6d00c60f047ff87a50f321f241f184170b12371471e81051b9939963138fd29b0739b420b8063078201fc6c1802700b6003c0088e610246039c048847507ea0e542b08e749cc342944b54e5986f634da6c1c063078239b46c18e3d9b6e008423c839707ee37d26e2c7ad0eae1e9c3e287a50e461e6401e80491fd63f8c004801b004e03fc7ea828502ce075c6c280b51a4a350c6a084790ad2189c7e9839702121b2480c4d8580fe351a3e4c06307c63982390c06307c639b420b87551b0637ba388c5690b1a1b0c2de40f180c6028c1ee80f11fd637c40838e5106f604148208dc481e3018c05183dd07c639641bf803d02720f047368d3b016a019c00f83f90eaa42f41bd80f11cca189c120823f033e073404090b90e4103c66f88e6d12d6430422687c301e21c423aac04920d11d4e1b0832080ff019c00f83f900fe113408b82638a5a04c2051c0a31b1103167a986ae8147018c06283c11cda028c71d8e39082e00fc2bd83b10f461fa46c28e3c8147018c06283e7005639b485887550146398c20b805b001e00440248df3092225ac05a8d3d020a1d4c6e340a38056018c736805b001e004402490b306f60f0473680a3016a418c862810521923ffc24887a90f461f243f484c308ea36146e480e71f2e0444091826304e62f6c6a185590b4a1814306823f210e07ac6a050c99a761d4c6e250c59be237d47ff90bb8aae184c81050639cda02d41bd852d089204d48318fff0f461fa42d285571bea04146e481231a8d418e6f88d3b024642ea051c37b007a0f0473680a31ffe1e9c39587c5204e1144302823f039a029a813c52d0265028e1bd83c11be243040828dc5014634ec3a9c12320c5028e736806712d600f407980a30e4e1cac3e0875308a2409c0b350c1895e25aa3aac0c500c60f9c01587551ca6016c02490c0a17b39440838df08eab018c06283e70056016c02490b1078239b43aa8e511ffe1e8c3f48e551b0b155c30985a48eab42c41e081831bfa0a1c3aa4d83892225aa062ce4100c60f5c02683c11cda03146c18d7f0afa156c8278d171f561e643f585a50c1a3614824c5951ef501060209048818b0314031804d078239b486290bd20b20134827803d027243246f98dc7219e34f2864c57d217e156c1bd90c8a17f1e5485f50c98f32))) (q (ReplayFast.packedGroup 6 0x4f47c78019081e32441fe887f109201dc41c484797ba2f445ec81cf034e21da2a3c113022a151a3a3c74706160c6c0e388470226045442581a703522f6409e80190352045408981a717b23e3c26d84ed081e2f7418d83131eb207dc5e88887039e175c441488797ba0c6c185831309b607dc5e881cf1ed6221a2a3c159027a151c00c484b86160c6c0e3884a90fb044c08a887d10fe006243cc87907f60fdc5f2487997d60ff4661484b82260454426884b00311d1e185831b038e211c089811517e6320c3a38019027a31b40d2817910dd1d1e185831b038e211c6418bf3022a0e1c1c48cc719b6007c2c48045183631b40d2856702f23f3c43c87469837151c0ac48798bfe42dc0b190331835211e0898115027e006468384db09da0e1c207884709b613b41c3840f034e21fc5fe838707fa334a423c547022221e40d4887f105f211c03c882e90f305645ec48778226045443c8877003143460d38bd88ccb14441a18664a19f01f408f50cb8dc6172427750c98a3e1b6c08684f90eb143162348482a187086c06050c1831e027c10483570bce3aba85fc4f9216137de1aa8df69ecf13e48588f670a5d42f639987dea17316c41da83e6a16715bc30083a90943022c09541b589ca137c25041b1836a0bdc0d850b1866201dc08f465b8a26196c854c3490de9407e28c901ea14b0d8c850c68d03ff14ac37741fb83fe0c440fd509b8be6422a7e9c42d1fa5424e294908b86c6173281bc5e703bd205e32683330ba61b9c40b88190eee1d7c81b50879e221bf283fc5db02be0d6c0fc50778b3605c283ac4f70fa141c60c782091011033e23880cea0c70cf47b5506189aa128282fc05102dd41762d1821d1d71415e2958fb48edb077c3b684249cd3034473450478a021baa320c6410719410e34786ee824340847a78120a06f08740a381af0602096a81ac5df0df540c63b08743024140b62b886f49bef147c6fb50218bae14040a6501f86923daa376c5010dd940661f58402a003197437a4fd386a217743ffc5250ffd3f2e2ed86fe9ce7148c7394fb786a21bf27c5c5e71b613e1e2e886ea9cef149473b4e35903a38d27c1c09f1b613e0619786510dd13d8e1a38f2c9eaf177c37f4f5589be1032398c7310dd13d4e79386ea9e6337b41ff4f2f87d60ffa723c32f1c8e1ba2796c50b1ed539e62cb81709cef177437f4e738cf21bf2737c593201939ae234849e9cd3192413e4e6182c20a3a72fc3eb08493976220880e9cb7015c7c047ff8ffe1bfa062c5930189394e2c986a49c9f179c37f4e4b81a60472723cf5504b9391637f87bd084938fe1408317038538f623484809c7713f432586e89c6f14946fc4e358c961d42414c783105137ee34086fc9bf30d546fbc67b0df937d66f784009be3162c2df476d8eda1efa39ac735021537be3d987409bdb1e1c40d4deb8ae2055a6e5c8190f66100a39ac73d0e69032e01980ca82ab00cc0aa4dc98ada055a6e3c567003937162b68dc380520562129c3dd04a537062c481629b7f03240a140cb81960392181c1df0ed20c0a6dbc5290ddd028e02880a29b13153482f4d87805e05626bcc5731af136160b981f32079360e019857104ee056a24cc4991ef536062b98037075501ae035838a818f031c13780ea9aff09c40ad4d79806e0ea26b4cf5b0731180601a86009a8f09bc0ad43df87be16fa6a2c3ed08e5350e12482b69a8316740b94d3f87323d6c2d3401d803a06947e74d3d8ae2056a0a5c023078e052c7c590009a7709241af82b680c300a40304d39867e3d0a69ac56d02b134ce0c090b71fba1bc2695c7490fd6169a692c4171f6d30be23c839a985b00a47f143c989220f241d94bdb80520712410c5671f9e3d8c1cd47f58ae6056a3e1c311038d1e9e31585be8e57012c82745398ae60562228c1bf02b11046026905c881700a40aa405f809a0f7402f43af8052016a061c3db00b9029e20584d7082102962c4804503a2105479740a383ea2082033c4911bf500ee8188faa8007010c83840019b12000c0258063078239b405183dd0b220f8c0b981cd209e000405a906120b2016c69d8d39014e349400d84170b023fd423c87a50f4e1e643fa83970736110429c40018006028c03183e307ba0f0473680c3185a1144025859102e607348278417007600fc03390a51a562f645ed83af0f4a1e9c3cc872b014a04140008d251faa350c0838d370d9209cc0ba837705e5019e01f841700ce007c052907f0e5612443d383ae807700fc3e1803b20aa0eba228cc2d018639b400180a30096413c2c88173039a018c1e08417007e11443d3872b014a019c7304c2d818639b400180a30096413c2c88173039a018c1f183c1206a0ac420b8c2f1ff230b401f841700ce007c05287270e5611e43d3902f1b9530be01f8d391cbe019c82b902e985b34dc4b5c1091a49030e06180a28f9312446f647c3892237ba394c37b02651c9e03383f921351c961ac837c8e47007c1fc844f0f861f043cc87a320e91c861f3802b211919be2cd8172807737bc69c803b212514de0cd85548147000c02580630146422a23fc6630cc20eaa228c03f1fea0ebc2488df686f340841d842a388fe0eaa09cc57b0ab6407a053c04b1e4a413c6a040a39eee000a040d0a91be1000e0018d8880ff164c7c340039c82018c1e0807f1cda) (q (ReplayFast.packedGroup 6 0x14481e4e69843e321a725c6490dcd37ee2dd86349b83093419045758746199c2ba4d7f9b5a1af46d94ccb867e332a6a0ca07013e29b2699cfe3057934ae1f3804d1ef53496025816e9a0f02d46a84cf98602076a66dc39d080d334e115821f1665332e0e18cc784c20c82662c0e30255330e2fb85549983084c7ca46998d321552655c09f085e02fa650c07b193b10bc80c47878bae1e1a64dc1971a89325e38f836a99270d14648c08d038d321e19486ed1012207417e871f06d911460178450990717442208f1d18dd31e6272840698e70cfc071808d025531be2e8904698db08946334c6b8a0a42c2634c39f0ae91f4e3e985051e9e42c2633c2dd06dd31362aa87bf02d60ad261dc317039130c62e98ebc985f07140e48193047d1efe34486930aa91e1e03d81b28ec31e1c3b047338e661efa60fc42f0e4701ec86145ed8bda17c42aa43c387861c8a60dc57d1a65305636d8fae8e9702dc3a5414b8ace052a01dc3cf007504e61e381388a8f198c2a34bad86ae3d5a494c513175915e62bc89288e8f084c3a348178a4a430216cc2d9102d304e1968e4a8793010c1e44821804620820c8c021185d04ee09d819097d70cc45f54bd986aa2f62592c34316492c5619a8b14854701341514c0d808a3702604c4fd1f0112662ca8498980f0ccc8104c038302401215dc043057517a620e860b0b02074c2e385e8806b15bc01a4539806e14e2600c33d1e592ff628c90a897ef0f8c85a4bf3806e3ec25f7c4f5087a14ba5f5c503219d2f9e281907d219d2f96070812a8a8f0924071854697c30cd4282873d10260474734875097bb13f406a833502392f662918dfa964f148c1a88679210e2c9a5ebc52906c21bba5e8c50908b214d25e3c5172165269e28189a6975b038c595c66309092c9e16f836e85173c6437f86fb099a0a2c3c047378e6e1bf227dc3eb09f61342592c65d07792c8e1948e3a962b141408f49a780f2047a345c3630be61c12153c68b054d0a8e1ed904a806b00d415149298aae425a492c0491f21221e0798a3690ef044c08a8876910716542fc4163a102058a405c045101521fe0288ff090fb00547f6487981ae035446f4877827a00bc00c486f8ab60e62426cf790dd5212e17280fc909310545d94847978e2eb42ee8bc29073164c2fe413f827e3f8a417c5711afd1fe618d830b022204540488095005e070a3f9c1ed01591fc66bf815b04de12123b8c505066a1baa02cc0591a811d2e1e58d248e93044409744db8e8a207437541498e9202a4024804d008e136c0a48be70166305226dcbd70166300a0a4c111025e0c4c185849106fa02a427181110262012c00284db0a6a05243a5810518611d2e0548005022204c426d84e30a6a05243a48047009213a4026849f06260c6c02581f70e960414600414982921dbe1f080628e97073c502474981520c6c271831309d2011c60680490096013462681f71926127c2488a05013e29aa227c611082a113a2a4c5490e8e248c10589568e8f081c10a89288ac704440984549926e247c110892e8a8f0b9413e44ed88ee21d2118c0350ce50526089811109b613a407390c701c902c60a781c0815332ac68380b106160c6c0e384ed09b613a40548bfd035200ac013840f090615242b182310a8e0f941ed8cc5029233022b1c1a907fa2c9c492874701663d64600454989d2136c0158027090613b42078bfd0352158c1fe8b270e8e15248478c3a8e8f044406a89a68ac713a426d802b004e120c0d482310ac621e459184b9164d158e8478cc1029233142a7c62508bd05262b18615030e15ec1e681488a9313b426d838f078a103c59141499a5605222a3c879198602e449243df8fe21e7c1cc429f8e921dba118c02b005231aa054c31b062602a47ac81fc845f1eac3fc413f853e404a054c30b0636071c058854707be20e40548bd9027e061c0bc8bef1f4a2f7209fc5630c16006c0888fcf0e961dc42a78bd103a641ac11740a989b613b4058802b081e0c2c18d81c70a8e0f7c3058839022a04fc2a481490e961fbc3b887dd046202a4609423183a602cc11845498056045463583fd162a074c0548c06827f00ac2a48c6b07fa2c540e8813f18cd1526015818702f215241fe8cc51f4a31e22a4c1790ac6009c30585c7003604444d385d90fe61c6409f813701a630c21efc83909da136c5fb8c6f0056103c66583fd154a061c0bc83de8a8f00a405843df990e3e9467c413f962a138c18981730b361c2c59585e7164902c6185831b038e151c1ef830b0636071c0898313022a1524423883910fa02c40fc813f00322ff4088882e816320e443b81150162044c08a8747027e213400c4839907243445f948478a920f7c185831b038e13b4089831309b604542078387003204fc0fc854f0e8e21dc41c884717e520e60d281a918d91d1e3a381d3039e321a3a3c4ed09c6136c2748c0903a2307a2a7c115016115261ef830b0636071c27681130626136c08a8c9d17c2328463488490356103c1c38019027e07e4639887703ae02c460643df86160c6c0e384ed0226136c08a8747193a2f8441c8c6903562124206840f070e006409f8c730a9e1524437817d193618941ef484998d206ac089811510fa0fec1fe8c9719220e1c00c854907c20e9a41ccbe1193a0c2c18d81c709da044c08884db022a) (ReplayFast.packedGroup 6 0xc3c1ac827b14660514145875b1f21057e0718f2082832a440988341024e05041ae837d04061c7432480b10666281c0c78a8d208e174c6a087050ece077c0ee835302be28cc7e28dcf100236ba382c3410eba204c3f3814d07d301c427e8269998a29e20a0c127016227b45038a91151a2a4c104818f224e0ccc2e985df1c96204440c87650ebe1c6c0ef8c070fcd049e09880b104d2049c36f835d1a8205044e88a07049243e45198161059a43f20a0c341022209f466983210a8605040079058824f1c7413480b1162e281c5488a93224e04c41a08a07031e02c44e88705049209ec13e8cd3006614e409181270ada2f1c52f80a7081e3504536842707d2179c292876c978f01ec2eb8d611aae060c8468d4a8e0b27445038a3302c20b340568d411a4906c603d85d7036109a60588131068204443828071198a40dc36f835d0e3a01ec52f8517025609a41908f81081a103c22b8bc6a06f281c38e90b715251e1e2dd86d28e3b02c44f647058e0a1e1c5038a8f13a20b846ad83751fd600948468dcf221a3a2a382c7870406281c38e86570262281c1a081110dbe0d748508f4510c6274438285eb1f4e43e407e8a3302c2444238ec0b113da063c5498d4114da02ec38e90368f0f04c4503834106fa0d643c380b113da08245478a3305a23a823c3c649016244e44f687871f86018a3c3c18f14be1e1c548513981622c5a858d0b103650a2e1ab8765051534966928d8ca26f0d441b641d586a63c643be81d50f012cb673b8b2ca26b16ec36a51339e4e0db281bc357013e40da898c2e11a3544be2878406a25b172c1904e3581aa38d2603c0b50c3d1e1e1998c0720061e1a859d0b318d544ae1ae837c835b42c40d64e7f831239fa88cc745223144a603b910ea24f0d5c54947058cc2155415385ef0e0944962698482a247139c26c84829ad30ff46b44b17962e08241078aaa962f2adc10d8b16a24310bc04f80bca23f3ce41b5511d9e1a030288ac4ff2229446e8278091804a0242722c5251c89445606a811ca207011c02581f6a06b0d4c81a510186b608cc1be50e7a0b23fb6013801101cd17ee2cb85fa9f63407c0984f298b2216f208dc079023505b6107822916a902c6058816d06b604ca73ec335134d38ce19a8f2882db04cc058837301620d64692816c8e9b11bc34386571fd905b60588359220502c60588132826f0f9403140b1826e064c1198e330e9a04c40888e7d02da02c273ec2e30466064c19f903d1e3a00547d88e7d02a2070a7d8c6e3199539f67d88fe49c6704dc1198137032607dc023819301630cfc0584dcf84920aca3a6c1370466445209bd0e7026e04cc394c2e31a4904de09990e70e520b8c09b89d10e9a28ca3cfc0471b291d365038567841e05840238d411b15053e0389100826f439c1718a330e5227440a7819f04aa04dc503414f829e016a09bc20f02c238cc82c806300b6373c1e0801b005639f42b381370e9a1e7c0c85119903a053288ac33f06f943fe10b820f16091ca639490e698e7144c63950e7a1ce445412490fea22f32fc680818918e1445669290e7a2060924159824921cd444e0568da09c6b0cd479487451c69444654182cd01e637fa881c9d11466281c8869102a21f2c5478680baa21b0584519476b86ae39ca38ec71d0ed5442e2f38bb68e6b0cd439a8f28a21309941905107815e36c2882c16122070b3474550e7867e0124873805aa2031d0c58a50ff867e4234873c14f21cd03fe02480fe816302c402d50fd815a3632036c04f00d943ee1ad837ca1f339e483b8704a1ef07f40fb859721eb012c81e40b1a09e02c286dc2cd21b53ec63708fb08123003c04850f3878216a2878c365026543be23b8ec8a1db05846928e82a1d7404c7f14cc58a2633120bbc50107f61baa0b7d07702ee05bc02a84a2a1bf027c21980bea183092486081f30dc2437a874c34d05960daa871c0d121c5439e0138278862f0c5c14050e586521ba2871c071023140d633d903483ab075437d50e18a4a1bf286fc24903e60d7c3718c4ca1bb164c3574c3b867e30ec13c50db9a4a3a2a86cc5d5174d435e038807b0256145c5d35047940e411c54650d5885e2eda869c0ad1b29434683e89a6a19f0c9c4d34e4f8a4a393a64bcc971055431e26a84e5081d0c0639e821f06013b161fe8ec49eab134c7aa50c58dc6065c19050c1867e0544330827aa16f205c536428b8516076a3c8c791017d1f9e54687e713d93e462e9818f035d3cae0468f9086031e2c1b641d98efa1d940b082c903b1075618081d5051d092e089824b1e5542d6282833521660472143ce931c4e0a1c76d4ded8dda37b465044a181be1282859cf4f0ea142c63af8740a153115c31641d99cc20c040ec509788ae18c2847c05502e5420603c87b3193941f679c836ca0a7143c66d504b873a029a650c5010bae3282823c5e114d940ce2a09052a043057c7cc5005873e34aa29bc31706120c6c29b4fed849a0672669c27b04fa00cc0ac4b298ba62ca2643ccd31746321c5994fcf9a563e3c1d54fb1867e3cac7a2824d0aa931e6287839d18f212027d7c1611b15136e199850509b631aa7c8c51702551a7e07190c48d331a7c34c4f8f805634aa3c8c71d0f213c760fc8f1d03f93e061f683ef028114de7a2853706413de60178d349eaf02b46a08d949e3b)))) (q (q (ReplayFast.packedGroup 6 0x64c6568321052607dc04c879f0e3b413c0e3470d867208cc5aa89d1045243ac70681051bae048c7a14257815e2d1c6a080ad1b6106be0958d830381068e05887e70eee0d940d18b1d064a1fd20d1c77706ca09041a887e701620c8c1b687891e32068c0d78f1502620d248a08e4d15e2051c38e41af8fce2ccc0d78e4d202637ac03b8bfd1375068e19187e706a20db43c588130f123c641b282410db602c40d141af960a051c59941a3835e1c746548c311612051c7268ebd202637ac0aa81a31d82375c12b870c835f0d9412087e701622c145998bcd028e321c6048e4d178237ac8048bf302aa06ba3bbc7770162287a3bbc7e701622ca4098877715ae09045bf8b1f1702051c82e8dc91c991dde4f6901f0fce02c43bb8d87028e435c038807b228a2e8c5d282d9174d361e5828b090ba6419c75e4777867602c45c1814716da1dda5c1cb05160e2c242e982db1dbd2ca63f38131165209045bf8b1f1d7a174c80f8b829653407c4e8914313da1f9c05881471652435c038807b228a0dec6c38ba6a28b0cec28b812b06f6055472650d786f6404a594c147067602c45af87778eee395c76f807102aa435c09585171651450e4f682e713a20cec058814722860b5c3bb8e5702aa435a8a1c9d105ce2a342e982d71dbd45066f583bca27f4164013801101d52d561ac8b549f730cf47dc50d983ae3a0a59acb2921b22cd289ec3290dd5075678c81d5099a37e289dc43b018144e62f38424a2531534811425d81a20972893c2c504b94466044812aa223204c6374e4396522e9c59a85d517992ca672185d11651390e7218b32868f0d1c38347678a1e103c3b3840ca21b1a3480d476da19620e23b3c39d08c50a46162829083bf077c3b68767099a1c32885c5430cd543fe28784ef080a12227aecf5d1825090e19081450486096619680d304b2304a782c3351e0943f6725878a8c8b19142388142a1f7094415a425b848a096a6a6c3511a99426636990990da943561158f149c8f194427e80d71c8d075612281d4a1a3084c85bc32721a1427e1978c6e81b303647a78c08a1033e943694b5585ce0df2212c3eb085e10925a3d08116aa17745a350818bbe442a0eac6db0cf607525b5c439083d2d8e23586ae8feb2d8c3fa8b6aa0a3140c64e46f5867a1bd22c7c58f0aa93e067c084fea097174c11187fea08f05a40fb5043a102206281ec1931e8640e60e19037805e40862b6815a9f53094432a8fa883c3078484f50139aa240247265003843644a27e6c56d03893e4622b904a9f1b09fc2728fc69f031d1440e8f3c96db0b5c1708b6c89ff141460940d9865a13fc06c811c9efb0d341b54e4b8e7a392a7a2c245104620943ba877f04ba041414840e5804e0392782ce7d1e9e31ba725cf4d16292b3e56182c5159d2d9e1aa8e768feb3c545b347779ab6402472b473f806e1fd212cc73f0eee09626e0d0591987009c00880e4976f08dc87d4b5f859a0b5c5af4b9390361d0c6094b898012004402d4b2d8cbe155255bc505066a446458a4863838e070c0178d3c82db43fc0b68ab690bf00bc01682788e3b2cb4599470586a239da0edc5f5198502c609881db016116b61aa87fe84d32e4c86a8ba28127003c0028092835f143c20784e50911054e0a98bb7088e2e220a9c43902a505062ff83c10b59049e8098fcc81632a440998dc105c604c409380b104921c140a04127824e3704124835f066e04c40888d4901620b8c1348705046e080c38e8333151a174c431885f14f2352c27e86eb1a1206ba721c5d7174537066e081328dcf024c09541a183421b9a6e0ca9104d228cc093823706f61c7454685d313a20b3476f426984d204ca6c3cc3117452c5e1a68f050cf61494843437781e62a0a134ca91016227b46e0826918622a32134cb1706ee0ba40988dc1151e361c760864b04d2018c0588101209e115c3cf804d1d663aa420b8a6c9b0f049c58b837705d204c41b985631b8202c44f6886313a209c41398d87195a39346a88f45209e011c02581fb1d0617c40be81411d72199c32c90509b8302c44e8821b13d92e3e234827f873a3df20a9c433171d037e06f815304fd353664b86fe962f2c5c099487f8a561c2a0d5ce9d1c8606ac6a6470586823314071870483fb07f443f81f89b5f09e41f481589b0f01c403d812b0a2e297a6b0c0471fe1352e12486610cae31326a4c6e320711ffe2ee84390ffd34962348c078a1e0e7424041afa00606ba5e3c35b066e0df258bc33721f6049a400c6e11b811f9e3f38aab04462c123f3c21b04522cca3b2c1fd03ee1d7e2cb903c8e530d0c80042478a1e3e32047d04f004a003c047410f821e091c3c044a18a2e0d042504567a0b2413c09541278162049c0988133162e0dec171834113a227b45038729146605842b39059209e04ac6a4851700f6297a3adc32506d9057e331851302bd1c161f48d8704f119761b0904287d309e42b8827c8517192436a41dd86ae027c2f38525085e0fac3b64127826604c409381db97fa1974332814194f212ec5474127824e04c41a080b102820d7411e837c835f09ec1908145031a06ba0a0ca91016204c41a0812713da05041998a070412063c5468a930ba6177c0ee81db0eb620443f383e90dd5076e89386d91e321d9414586fb03b628cc33a902083bb177c0c783330db2) (q (ReplayFast.packedGroup 6 0x18a051c1bf0a7100761e286c30d8e38f47648ee31b1a163400e8ea101463b6c1f287a681471594117848d04a63b4c2488e1905623a2c15187a50f32028c1ca42a384a63b4c7ff8fa31b4108be2b284111da6028c1ca87970f4614ec74582b10096386482c81051bb5028e1fb8ede803b0f1436386c31dc63b242b28e3d0b1a08bc76d83df1ab60fe41ca87970f361e8c3e2801d0546028c769804d0775028e05c801f07f2113c770853b1d160ac40258173014638640e68da10086105c393453b8b123fa2151c48d04a63b4c2488e19056201247458179075e395a00ec6c70d863b8c764856507be356c71e83c5045e3b6c1fc83950f421c6400e8e5700520a8a1efc6c7004a0a8e76f86c7045e3b6c1e286c31dc63b242b28e3d0d62185c1fb83950f361e743f788050546176429e865304aa0f7c8108e5687bf1b0c3638e3d1dc63b242b283c5045e3b6c1fb83950f361fbc30b82a30bb214ec3cb87a30b1a20840bc8e8b056243d470c86950792390a151c19f034e371472b422f878a1b1c3618ee31d9215946c6858d07ca16fc3128edf1dc20a8c1178d5a85470ff400f83df0fb908be01282a321063b4c6d08ff5045e17a21e2c6c71d9216341e083c49c87094c7694e3f86a2148c8438b6c9c7b43bc7714deb992e3eda1e2c3c5212a3b4a6e7c5271cd5372626e853497070cdc5c1837c973f147c5cf4d9b8a1e12026c6c5b900c5361e2838e3c955f17545574d658a1240a429a43bd867a0ef26a0c50d025533e62838f20998f08843ad4cc5886a1774785861f0e361f62656c33d0e0d32a62d983e6990f01447d2411b8a06046a3a5c03f0e95151e1ab8e4e89330d042a3431b80ae1262185c31b0616071a393c0b50e4d213627b884c99071a5424e4c31897e27c2606c3330dd12fce198811e97cf0c1415b4be58ade0eaa5e6c51f12112f067a786ec974f01547fc4ba392220b7c48c44d789ca135c2424b9f8e6e14ba5c1c30f060a09ea5c0c51f06a23efa337c0510cdd2df61a08cc495af0c9c08f45f78dda28322fac5f50bee089456b4b6d865244da2fbc5f711d519be82f866f1a85258e27a84f312c50b6616c88ec96bf15a42b6827a965b19ec3408b7c96530d443f34b23866208645f34b1d896e23f2578c8ed11b62fac47c498780f2261a56bc8ed043217d2567c4f709ea25a2561c4bf095e12f45c64aab9d8a3b52546c33f1c7d1d4e02680608e1701ec03b898c862f1a64385426b84d6331a0cac6df04921d4a016c56d0ad206540e281c3005a0c5a027c04f00a2373a2fbc21f137d07862fb81e0840b3c9c1b741e1951a07841028aa2951b2c4c558821b125d1e4e25f87928fcf0ca489990e48f2712dc53e47918f261e44109822513811e4e47788f5041a23aa3c8c9fb041e271a389cb2306523cea2fbc5f713b6084c47645f7840e087c47745f5938e278410d88f486ef060460642d98dda241a102c20504122442149c4f709ea13cc5cf425d85ba0b2c48741f18f220dba0f0c20f040a248a0d1c655165905d65f58f390eb5054e1a887931ce5040e29c9009014d033639e8b1500e20712055c64904b9001e09980b103460d74098833b02221b7c00380ab019a0bbc85080fd06ee040c54689d10452054c6b58d4103263eec0ba81f682a704c419d8007015603340d1835d05de428408181110dbe02b40c98321163a070a081c37701fa1f9c70640cd86f602ae00381a302622b3c0558d41222502ae1ae833b06fa0444055852b0dde3ed436f81e306422e244dd40ab959e03f41bb8e18800f068c1ae81310676044436f80ab019a040c0038153032605b6190829303ed054e05582e7151a2a3c098901f02a605b2003c1310676040c06680071ac23d0a003c131203e0cec0d1835d020602ac54680cd02221b7c3f38b2903c207c41908297000e1bba0f0c13102061f9c80f81a3151a2ca419d8fb5000f011c003416d8fce361c555410386f602aa066c0ab02da0dec7ab40ab834604c419d835d02062a341be80cd046604c480f80ab151e054e50f89ed05b22a42055cac317062aaa003c71309be134c0558ff1000e2e04095410382620cec0d1835d06fa03341198fc50dbe04443478fa703c217d42fb81e706420ae487d824f01f621f40818a1f05ae2742081c1a30cba137c347900b0262407c08185b915e2118c0a98e431da9040e34786d2819b02b46a080cd16da3682066c1310676068c7e2835d06fa3504056868f1f4e2b5c08182b9056a0334134c04901f5040e11e8f250b2e001402a85fd0a86172c0ad81c9011a048c13484611aca040c6b84ad78346197426f868f20163e9c098833b06ba0df411e80ad1f8a2b5c0468f2b16be0ae415a8ff9019a00145c0c76701d52d7e79280110ece3e5c2074acf96be2b3a5b6cb6d15860b6c583437786ee28ca5bfc5710cd52d1e1948c82966b12446c846e7802e00243734b338c263aca594cb3508c209a47564b1f808e3cfa58ecf43005e3fc40ad80110a8a050a584c52b0b992c166c68d7d02fa366a578c5b90ad6118c2034ad79a8211841348d989377190c0a147f58a4a027c89c42cf82c20b3c67c8e608f3f1e4c5ec41a383462a4a3bbc3451e551c36881805a8347068c09942578a260d140448be483472a340d183390262044412b835b04660df43868777045227423bbc0b105de) (ReplayFast.packedGroup 6 0x7b636f8bf507863d442284137832233541448399078633dc36f813703da02ba09bc5fb1902158412986df18323d447ff84510f4a2fc43cc8136873300a43f280030512101c1fe819107be1b7c7a88b9508a2105c1cc8bd287fb184c68443df851206441e1c0e7072b1b8c18e83150dbe17e4057859703ed0aee2bd8253183a0e5c60785970316304481d80650c8e30946118c050d6642ec15d428987863354001840704a618dc680839501ce0a245e943958ab6031c3d2879910de0e54010847518922ffc09190e6878718141ccccd507320f0a1e3c1e70b2e180a1e1c0e718510e6601f8417016a0f0a1cbcc19181e060460541919a1e000c66a8407082a06441cb83df19ee18345ca8003080e335420a839707be0fe45fa82890e560f1a1cbc003080e33543168191882a1b8c370813d0ada06442aa88b507ee34220c8c56d082a094c37086dd0b2206441ef8c850e121e941e3879908a22fd400f83f9072e2e1c1cc85b308ea15943348d04878f0c7418a81f9078d0f7e1fb860917290f1e6428c9f0c2207445a441918b2215b412986e3063a1b8418a813d0c0a16c40c883f707f232145fa8451193e07e40e88b3e83232e545c388b50b621552073c0290fc9031e01f84172029029666a8003080e0e0412986e30dc21b7436f813d01ce00840528561018e15b409c83f715ba2bb4439887115de0e642aa87970aee16cc2c5858d0b622bac57486090b9e343433b870e818f0294073802101a2000c203825309b21b7427380c70ae212240c8857b078e33bc23e8afd15ca174480b43c79ac63d6c1e3419199d233f41fb847d15c9031e052856101ce008400184070702094c37186e10dba1b7c09e80c7032233a41fb8aed10e621c4577839915d2173c2aa87970c1215dc2ff8cfb0e1e3f942c98c8119fe19fc7d94191818e0294001840702720fdc3098ae8818f029407380210006094c3028d01018e114431b40c78ac215ec2d387eb0f32358c09b8bec814b000c67a80e701a2000c1d682530dc61b8409e9123014a15c40c8847915be21d406340a581ce03448918003080e0eb412983df1a0a11f456f80a507cd0f7e068830d09b201c41fc812b15ca03544cf40e789b2139c6248d830902039a1e3c57b0c263f02144c1bf0201039e0738139800633d209bc01f07f9039e6248d83026e0fdc1fc80e7014b15b412986e30dc204f46828bf508a2327c27685550b22162c64280a51a05039e402803302722e24073413987f2360c019805b0072011c0918be317f22fc45e986bf082e04e209bc003080e2b94001840710e6094c56e83ad0dc61b8427084e7027a0f9c2b685550b661634575849d09522b9a063cca90aa9000e12980c70f8a15ec0018d8303221ac409b86f10d721fa43d180290af60f1a09bc0031b0630e4616810518a5000e3e2857b018e094c2ec81370b1e16a43f487a3000630b4629413789ce136424087c50af6031c12981370052201414487e30d7a1fa435c87a3078f000c7f18c2a851315ec62387950f2e1e8c14441378f8a031c2bd8253026e11dc65d86c1185a1bc462f87e90f46000a09bc7c509ce136424080c7026e30b41d684e109ce127c57b849118a21b0436a8afa832315c43d340c7826e094c01480c70ae2360c3d3806502b21ac40c883df0ab60f1c61b8183031630cc61a90ab037e310c6228bd50af2007c6b443df826e00a40638065032232bc0c1908d18f50f1e0638065021232fa0c8ccb51fc6041c62c40c7826e13642738481018e06441e38c2d18b10f1e0838cb4832320146208c2d020a3162063c4e709b2120401482530af617640638ccd03220a260018fe318bd064612987a50f561e643f68191188e201465d818303161b046458ca5215634142bc8d0a818f2134063828907be094c2bd80030f4a1e6427384d9090220141e343df84a615ec00187ab0fda139c1d684e101de127c35e86e1062a1b7c18c82b30d5e164c1ef8183197215e465b43df820e31da144c0c7109a1af42ec84e709b2120401482891fc6312c0c18c50851315ec01482530dc61b7c3e78c2d18b6201461587950f321fac2d285790c0a207c62e40c7909a176427384d90902094c1ef87a908ee11ec6678c531872031c14447a9909a0f7c27384d9090204dc3d447cf9fc6314a3d4c6bd075e13841d684e7093a0124630848f177d0f7e27083ad09ce127435e857b09b2120409b82530922000c3d487cf07be11dc5dfc6cb177d0f7e6678c7b0c720a341ef484d80960eba410c7a50f320f1a402c02904de2e24075428998f632bc022828886f33074664803f0ab60de22fdc6e30dbe079c2fd43c79a2233541e38c488fbb00cc6a347c5826e34023d3c6e10dba360c8918668880f13ac26c84068f433e243cec4eb09b2028c20641678eae059a1c4c13d0ada0e223cdc6190c1a328a063c033018d0f1e1e3901c8e4f1af4378458f8d7a33321c4c6e30dc20e242c74069805e06fc03443fd87fa0e6238cc03d18351b0e35b86c119791a0e63f804519ad17a637186e1027a0e1c2b985548bb3156c2ac8ccc82c700f40c081cf02c5018602580608a7b0ba45db444f887a174442643df891e1614341426584ca36fa0b1c57d02c50f162ef8c1487770ccc2e9884c862f0d7c18b43438686142c80042a386ba1bba129c3c100c5007600e822f87c6))) (q (q (ReplayFast.packedGroup 6 0xdc09b8cb301ce360c0848c3e81cf018401b80a3000617a439f825504a633bc2ac80e719da04e42bc8cea827300dc0308253000617a439f8255014633bc2ac830d026e0c6413e8cb30fd61fa440187a30ca618e467885990b36335c63f8683020e060c0b2853b18ae0a142468924826f028c01b806100061cfc12a85e90ae614e412984d909ce09c43ee8cef090a30fc6c0847b0f3a1ddc64c813719d215640738ced0c1e18c464c82bf061a1b7409c82e905ca2be45e289b916f62de410683351efa43f45a640e78b2a165c2c98cd70d06039c678413997862bec307818119da165c63f4137806e0184001873f04e233bc2b987dd187e11ec26c84e7090a35e405185e90dbe162c2d885b3108e33b2051c03700c2000c2f4873f026e32cc1388cef0d7a1ad405141378d761b04051ccf10b1a33a2030c76f000500de0518061000617a40c881390b3605ac0c880a30b4204dc001873f0dbe058c09c803703da1aa20fccad505962b2a01bc191000617a409c859b0d26166401b840682c70644051806102c61b0465b4163800617a409c869103f204da09cc191026e028c2d080030bd21cfc12984e109ce3e6c09c81630d862c0c57083b50939058e09c813700061cfc05185a103223e6c03084270bd2094c27084e70512058c3d083d719ba3c0c681849d0d6e21220b1c4e109ce1b0c0b1859d093a2e345d9839d174210bc4be416382c631d40c18c8e851306440518061000617a42cb816b990a060c65b4139891a05ac09c41f9884e094c27084d915c20e74575853515ea10ac583419186f204da0b5c003027b0f5c1dc413980c233742478f02826f028c2d08427000617a42b983870dc61b8427084e7094a35e46c0879d026e3f942cd879b212e127409c8af3160206440b5413989c2000c2b984a509ce17a409b859b093a35e405185a1084e36043ce86e3070e1b847f290970f3600dc09e8139177a07e4651818b197201943ee8d0b08f631120fcc13d032310540c8413982d610546718493027105ae66f848f1a1904f605180030ae612942138d810f3a17a409b859b0dc60e1c3708fe509c2139c24e879b1af2168484b8bb1027a1b7c5dd806103f205ac15d8b7683f32d24107896c827b32542478ca6826f109c0018d810f3a15cc6bc84a5014616842f4831d062a04dc3cd81f90b3e425c09e8289192a31d46518183082a323c5d580650fba329423d8c34827b19d436e86df161e2bcc55c813d0bce1a447b98b0b0d7a342a144c0031af2028c2d084271b021e7409b90970f3615cc252818102c631f464480650fba105464583c7186504f636b86dd0dbe2be45878b0d15e62ae458084fd0a4a179c1ab846719be2f3c3808413105104de27080030ae6129427385e90b2612742138d810f3a028c2d0806104a60c5436f8319027a0a346218d830fba04dc15a86d10512058c5818ad116220aee3408f02827b000c2b984a50bd2164c2138d810f3a028c2d080610aee1cfc12a82530dc21b7409e80650da619a2146c0030ae612942138d810f3a028c030825308f63414032828902c6337465b8c8520563c0a144cc95191e31d41fe8ca682c706040c58c76827b34142ac86bd027a18642d287e919ba321478187a3008a40ba09ecc9518ea329c02280e78c7240bc7f9865281470184001806307c633da030c3c30006028c2f48253027a01842cb80e7072a18141448c1719b2325463e855702c50a2603080030146039c1ca86050bd2164c2cb83c30aee094c14484171816309460c8397008a155c2d387e90f4640ba144c0030bd201842c98597014604f401b80e71fc60c5418e81f709c20c6427384a7057a0a2415d828d016e23ea146cc0b180a0a3461242bb96722b34107894a85130c5418c82bd18ea329c627848f051a2dd2030c0a30786109c144863100c2039c15d8a6e80c304f466f80a30786109c3188289000615cc26c84e700c20f5c66c8c9503222bcc0c58cb100ca1f746708c3d090a0f1e23d8baa8323000c03083d7006e106c0c840618ea601821e1c22f00050aee20b84151841028e21380030f420f8c21384e109b214d4001873f084e1e746c08379014607b633186d48147000c213879d1b02028c1e38379078617a415d81ed0b260f7c5d48bca878f000c01b908d084e000c2f483c70b2618b2203c4e1062a1b7c18c84e71fc60acc24f86a8878f000c213879d1b020de41e180a30e7e094c27084d91f3614d41ef83c707f62fa45f88bdf17f62f8c1fec18320550f7e3618d00878f2e944b38437172d0f0e001842707ae1e821ccc48f16010de60018573006e136427387f08577184c68042898c26182467d41ed97fe07b41fd8b9483db343c20a8ce683af02340984003827a000a0c8c7e5182d04f602683ae82733f8c62a41378d7a1b0465d40618052176c129831d062a01848418c7d182e08040eb89fc8187013406140038006339a052cfd51eb61c9a034c3db0ea5000e09c86e30dc21b7c09e8191000615b42c5887d0aaa003469a85f9063a0c34313871c8007335409b83f719ee06440018cd5026e0fe4073857b07ee07b430280a504a6327c15d818b0302105c65b8c8506f240ec0328f030d663412001c19119aa04dc1fb83f9014a000c20382530dc61b7c1e38cf717ea32140df845100d2060c8048571183a32dc1378821018d) (ReplayFast.packedGroup 6 0xe0c1c28758829f143c85a875101a2206c0a790ac961f0b141658b64960f147c5404b0386ae10dc2f38c1495fb13d42034af9864a2e0257bc493091e383a56fc033204121f61878f468323064440c47098ba22b7a0b3c04502ce1c2240ace0f091e385a005c00b10f91c9e00587268f3b002c3ce454b8016152a027c00b009d0036005800c8347002c0d146bb80161aea0edc00b03b514de00585368d33002c34c42a780160a9a35ac00b0d6917b600585ec8d67002c359468380161a0a402c00b10291f6e00587da8aab002c2aa401980160062272c80509ca09fa57ac10502123822579c3571d5d2bbe2e9843509ee3c7a575c2c906d12b9e1698b2295cb05ec74a4ae19dba3a2c0be8e5695bf14043924add8a4e2f4256ac51f15812b362e98f1e8027141c0094acb8c5236aa3f3c64d0fcd2b1627b8114958311241dd4195867e06524dcc5d10a020d4439249a7868a07224d1c033090d0aae73c90770e050a9615582a506410f561ea8600933b093c06747dd8ae61f7215bc68904a20ada4bec4df09ba3f1c871827e92cf14041f584d092bf08d47a146eb88aa44ba102c3330442081437546bb85ca1aea0ecc35303b1201628788048743145c1d041218a0604824aec003222d0a7e283829e924b009c7f145fb867244021e5c3590bf5031e1e580c6863b0c4418e458f861a163a45ac3db212121fe0018c708d7f0b1c7a2416d86be05b2167c353059d1ad61af86b4835f0d140d746bb86be1afa0ecc20d03b114de17286ba84d7000c135431d863a14da43ec52b0e4e1bba43bc251033921d621b844915e521ce27b89d690e30d7485041d18326324a0e7c20303a236c40e78e9690df074460a485f86c60c82426c7b109d905e60bc81871d290bb613982ec9093418429a4847992e39ca410c52917a11e9e294909a85f71e9c17d8e468e030c9c380480d88b218da26cc3411a81074e28c84d883a3176c2ec81d303a2363a402c45719b5200e1e78d3e834b395474e81a51aad05362828b9302991fc62a38f111fa11f3e160836e8f8b116c6fd47bf84fe048c7e342918d020a423d3c7a718111ea622a85348027116c29a400b8016004c02d4081844e3c52033c06701011e9e40e871f0a291e96295910c8f430c141594291848a0a4234ec69d0e391e761af819302220d14190824f1e86020c04480188f3710b472f44438886257c21a895c88871114221843112d91d9627b8c148ea702443b24731889210dc537472b91f610ac47c44138826269a394d0bd017d1c9e34e86970aa91c961948f5306d90c06193807706022fca151c529054508c6242823109011c7629587028e1f1cf44098e331e6a1ba2380d11f22291bd629480ae8b5710b440743cd879a1adc2d5902e8dbb0f2c2258fdb2029152e2a582e5049215342a086b48d1f1a3c5eb46d781763c3408f46d18b761b2a1d0c3a101161022361cf2708f90c5e293909c801b003418b41a3801a068a35fc00d1a95076e00681da8a6f003429b46bb801a430234cc00d0d310a9e00682a68d6b003462645ed801a17b2359c00d0f7d1a0e0068f7e8cef00347f74555801a155200cc00d0031194e295868d0e05101678c854686e30dc42028b510bba2d4a202c5e70bc22f221b8cbb5168a177c5d8424b8a821a9208ac43706e100c60958483090a00c42b78405074d013e006835f032609240f9824b022a0c2c42f8019009e411a323c35d10fd048619a807d024104de09b82db05aa2b6a09bcabf05be2b12073c13701cd02a600688770151002600490108c7318ec87d4631844a0dba315c3510c37087c3ad451586461452308c5290e050d861b085cc8b870d642e145fb85c63e622f4c449078b0d5c1e245d99b2a436475f44078a3e101a2e1c2e31a85061628c906282ff05fc2e18185030e05e474345c38b8605ec73f45cf86ae179c04f8e448b1f0c742c745c39cf605f474d44a7866e129a2d4ce71030239022d2c3551829165e665837c8b1f000c0e1416782ce1eb22bcc2f518dd15de001831d061a08cc0e1438984660e222b2c22b017d15861948c6e8a7b0cdc29e4559849236ba2abc42b0a5d14f6174837c8a7710b41f58dca8a2b0b541b544ed885a406226cc3490255129e171872484fb0cdc13e44a58a2a1ca2244c3290e6109f612482e304f911f619490e888f7092417183590565119e2dd8636882710943dc873a880f10fc29743fd83e60bca1efcc01025d0f1e28583c38a5214d21dcc2331ebd0e66293849c872f19c436a43958a4e127a116c1a5045a371a1c4c35b1fb10e1e285829f8a4e14d2116c29f045905ae0b58e3286f32f045f542bb802a39f214cc2351a710a3619b853c851308547ca42538a0a3cc43b841918e36186a0c5c4cb0a5d005603c8df4801b0054006805a82d73d3c3b841658c92034485a416387ca18ac2e1413985323f7a09bc0d701a6268a073cac101aa2672051c469224a39aa030c3330ba613dc37540378a161bd2001c4e709c21b84371825300060e1c2b985e9006e018405181371966039c23a8d791b021e7464c83c319d2062c09c859d1fca166c66b8ced212e33c424e860f073104e62528c7f0316335c341902b101a33c42c98cec81cf018401b81371966000c2f484e1062a0c6427380e719d20e242c68591093a0ad4083810918ae249461f40e780c2)) (q (ReplayFast.packedGroup 6 0x1c044548fb9115d1c061b5838507060dfc00a90c91046147c37e86750f0e0ba441845ef86fe147c00a84f9070a0e0c86487d70a5e10ac5f788c28acb0dfc00a84f9097a1a1c3a28c1306d61b3c36582e90b76222a1b5c37f0a3e005427c8385070643243eb852f0d0e1d141b58565095e12fc60984bd113e228444488990cc634942f7889a86d70dfc00a83850706432434387450f160c9c1a8836b02123c2234ec5b70c6d09f6331827c8d0f00541bf84f9021a0e141c186db0a3e1342335c6910d0e155232fc2e3178d03e600a810d070a0e0c07c42fb869e434217cc2d505f5005600a8861108a0be425b885a8acb12dc44e443b896e12bc464408b8e4e002c38e83630b2a17f2042c0850116006217cc43b05f2196c435443b897e21a2214c4b7097e233217fc4b7095e233c43888c8840b174c10242f985f213dc36c8385070610a425b84bf095e21b4434885b10ba057c438885110a6216428e852f0faa1f7c3c2871f05fe1452214c42910590e0646284af10e2230217cc4af10ba12f425b84bf0a3e13dc36c838507060e0429787d50fae1e1440982f90dd2192442d88551a4a21a428f84f70a5e1f541c183850db21e1400a843b08c233ca21dc51f09ee14bc3ea8f1907060e1436c878505fe1bf433a82f90fae204c37484238c921b421c0c5650876109c2348423086e10ac4208835107e20dc1c08d24884711a4213883b08462314453843f116612e41c0c39d0f7e195432f90b9070110ee224843a8acb159441e45ef887e20ca2b2c437117d12e645988bf1a4a229a258c8d310e2228a223c5ef0ca504d600a8134887710d441d4429886e2162211c44910cd0fce44c88a5195a22ba1bfc01510c10a2e11984a6802b005438040318c96048200ac031002a214a018c03105162de4281837f057620b21bfcc0110d50a2e018828b0eb200c4145842910690aee1bf838305750e061f685548063215c14584b90a4e2f441c084c100610e061458854806320b4096886910e23ee4018886c81f338cc28290cc80632e04422886b10ce1b6c1c28383021a14143e98b2309a2208c3dd8745175a2dac58a8885110201c41dc4015851621542608014802f149c80d4015802e0a2c42a801510ae2f4429384b110b9005e416886710d20a2c00b885507020e0c25887bd10da216442e90a10ca60d8c2ed884f013e15943998422802f111c21c88a6802b0a2c1fa8015002e10ec22f850d0785005e00a87011f8a14a436f83f5051610ec088850d105211a4277901f006217bc1c5800f002e03e2018c6df02221434294846909de3f14308869d0b9a194c34b83050062038c07080dd0cd6150c1f9800f01f303e47c2849e8cd719ac1d38d868973215425c885a8e03217414584b110a90056423828b002a1c02214c4291075211e1b2828b025e2154414886d10d6130425888690516211c45b815f10b922de42c83510db20e1429289670e3e1454428484786fe0e0467290af19a120a642d828b0972215221dc8450516005642a882d087600523acc43b10a912a636d83850706149441443ff845642da10ac215065210b42f0880e85170a2c22d8455084e0ffc416885710ce12a443583290a022e82254c3ff002a1c02145c28b095221ac380d01f108912a683683fe851720b436c83ff0952211c086850512fa231c1a88b770b761d645bd88b701aa1c0485a82bf05152dee85b82030c6d1d662dd83ff06a20e141c18bd10a361d644118fcb21512dde1ff8329170d231e416884716f60ffc5bb88bd002a10bc4634b77972618145bb4b9387fe215c43390cf0f4e1cf4427878b19812dee28483c310d925f6416897d108d2dde5bb8856908f12a441683ff0db20e141c188471726141c422886d06a22e5c42b850116f6217429188590a6a10bc26e8cf312521d64428878b0a292e5e5cb886717a2137426f87be972f0ffc3dec35110b239dc3de8b6a9727216c5c98b9697430dfc1c184410ba23cc46374b7b8a4e2dea5cbc4ab10b92e1e433822b1e2a2162423c529170d12a625488471727149c5c34847908e0a7c254484790d238d442d44a9908e21a442e886d095214a48394b87908a2dee2868534829f0e745c6814e895312a442d4847970e0ffc1a8832916f6211c4344b8790ba0ffc1a8829f07fe21a416f871310b52dee16f886887ff20b41ff8b7b170e214a5c6c64918f12e1e5bc852906fe0e0c5c385050a6a142442b80791cfa1d043d98401085e21625c3c6f310d52dee1ff8b7b10a621ac5bc886d170e216c4bec5070a6a0cd4282810d0db20e141c1851b0f0a1cec4be8e7d10ad2e1e282810d0db20e141c18bdd0e761e145c0c52510b12dde5bb886696d714941c083830bba2daa5bbc37f0706110412943ff884e115422d8b7707fe2dee600885287ff216442b837f07020e0c435886710da14042e885dd0a4a0ffc791841e96ef2ddc429845510ae116c213837f07062de4281807908021ecc40c886b10ce0cd47c34b79825a21125bbc6f310a52dd61a48f2c802b0dfc1c190cf0a0600525b2cbb90aa92d4e2ee84391c891c1e3838349025d2d26026904e968b19240a74b3f84561c223d4c5090f5120a64148e76967317443b842538ba2094a135ca09013e29ba0ddc1bb04d5173e0c98307049e070c4af802f0031131e58184c70b9d101e28084069647) (ReplayFast.packedGroup 6 0x29ac86f8a4e880b29ac6608789080a2a2a2f9c7ef0be50dc61b880d88cbb23fc52e8e6913d5005600a87168be700543e545e5802a1f3229fc0150a7d170600a871488673c442a3437186e229721c2c45b07850dc647f8a05042633043c7872f195629aa0a7cc6f14b9051652e822b065214042e88e5d0e4a176c1a585cc81b302fc2f285f31326051406c814f070a0dc411b8fc2870b036405f814f028a116447f8407046e293c5358433070a3aca203c2370672064c37c86330c6e070c2f8856d0b81053e0a280bf01b2264c2038371080e23fc410814f08b208e431986370b16180c2a185c0880f23fc03185ef029e0a9e11c8fc2829f28145358a8b102e27aa06cc0bf028a264c15380d906e2018a06cc8ff00c62a143e9814f13d629dc09a80d914390a9e0a282a7017d0dc60a78a871c6a29da153c8ff04b202b41b880af140a3e0c53542598bde018a0a2ca5d0e0202fc4c9814504b21e9c11b88ff1cfa1cec3a28f19103a2a1c5458a6b1e7a38dc50e865f1461096652e88ff1cfa1d043978079140a101c3a8414594ba1c0405f8993054e23fc73e87410f6605144f58ca114d505161468a1d046e141419c85fb032603e415f8a31048a09640a281c2854f297447f8e7d0e761df4153865c81f30ce407c465d9cfa1cec3dc8a0515161fd453542a79f7a0a8c2f582a7054619d4294865d0e521cca3a8ca05224229aa399ca051462273c50e8353058a091473047299b1a0ba433086d48e0323fc4c98a851e0a297237cc28d046e0ce40c983b9207218da345c23922551a1e3cd8b530f760bd4888462388b6119a2f9c5e5025d17be28484550785053e22a814e8bcb02fc0968a428af317442808c9d0f5e1ecc78c88190af239da2d7c5bb0c5916160468f548acb02e4691453d87ce16646954511846a07420c5c5d700f6206440d87b30f6a062c20144d78bca1be42c2841e89a30ccc5774135846604d225cd04f20b230ea258c32f089d12a621b84c6887708e429e40bf817e04ca1f9c34d14610e065c686e886ff09245f040bf95060dfc05f8381151204c447f8a8b0876080c11983f288772a1447f89cf04522a1447f84491d660fcc0e88460870302fc1bf813111fe2a2427b8a05150a2a2c224821706ba10ec1bd84b109520e02258c9cf140a28c487c91048953197428d8a6b0a5e027c39443f3950a112427b83f313d6146c19985d31f6a176c78f443b940a085c19d8381139e28145aa90ed146102fe098833b06fe02fc11b8a8b22560e0434585f3046e1b1c31740bf951223fc5028a6b015a10dc04f843b040602fc39787d9158910ee5028a6b013e3654203c20f139d0e0e1078fae86ff2a0c1bf813111fe101c21d8a89032608cc28f8a8509521f543eb8f19102612c417a832f0dfa28745e382e905c60e0a258cc6f1926297221dca8909ee10ea254c4f70a3e2b142978449176110ee50285e91509101e1bf8131067623fc11c843b03a22a2427b835b032608e428f8a5d080e10fc3ea8f19095228c46fc85a5150e176c78e85af0c5d12a611c8b55070110ee54484f711fe28145818a6a86ff2a0c47f851f06fe2a241f9c9eb15822a121bfc37f046e23fc4f58a05102e29aa1bfc37f07020a341f989eb143a273c214c147081639321f9c8ff070b27ac10d89ce87072a1c33d8a3086ff04c41bf8381897e2a1a1bfc33b16aa23fc1bf8a05146243b44e7437f93d60824502436b8b46188a15dc5c3174e0f2a103c2f3057105de1a883250a8e081c789413585d22f1a08fc4350775047606e827e81f308e45aa4015802a04d408e837f002a0dac0bb811f01f212bc25e88d5116211a415d88bd1a4a059413f42bb81f204741b581770576210a07cc36b02ee1b6400a837f09f204341c0851d16461f5c2ab836b02ee00541bf84f9021a0e0c1c286d9070214743c1881b023e13443a28b1500e203e406887510c92135c59187d70a5e109c7ce8ac5106d0e061bf84bf07010aee00a837f09f210fc15d436b823e0bfe288906282ef0d9408e837f11b212fc25784b111ad04d608b8134823f04741bf82ff085104761b5837f0a3e005427c8385070643243eb852f084e12fc25e811d085222b446285571176053c65688d6823b0dfc00a84f9097a12dc343874518260fcc42a885b002a0dfc27c86870e8a0bd408f8071023a03441b5851f070a0e0c86487d70a5e109c36d810d0f06206c7dc8f8d087609f44498177111910ee00a837f09f21a1c3a282f5023e0d5428f8385070643243eb852f021a1b6c3c1881b112e05dc44a43f386fe005427c838507061b6c086851f097a12dc1b590c90fae14bc3c1881b10461bfc1f9843b115222ac7dc86090ee222ba21dc3f30bde0e141c1837f002a4324411851f0dfe13e436d810d096e1a1c3a28c130fae12bc1b5852f0f06206c2b286090ee212a421d8fb911a512a600a837f09f2043425786870e8a304c25b85ef07e6159425484bd097222fc331888e8acb234444888b91196198c69243f38bde0e141c1837f002a4324411851f0dfe176c37e867509f21b6c08684bd0d0e1d14609836b06ca1f5c29784270f06206c2b286490ea20fcc3c385bb0e020ba431a90bf047221ea2f7c38507060dfc00a90c91046147c37e867509f21b6c08684bd096e1a1c3a28c1306d61e0c40d87d715fa17bc2b286490ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc3078ef48227182c30a8ef081f3044c3a740dba03e409c06d823901f2103e1ad81930c720ee207cd02701b6018c153887101f2057c174843b05261e1c1a586750e2a20ca07cd02701b6018c2dd8239067203e41be86d50622218a07cd02701b6018c153823901f221c4207851304ae113e23485bb1fc6016c02684a30d8a1a1431b440f82de02b42dd82930c6e109c204883307e30d5c43743d5813e29a21cbc6c70c6d0ade7c9839681af273406b89c281ef15c4335406f82221a5415b86cf0da6095c32a875b218a093c03780f7076e416a037c19700320fc403740dd93b227041e289d281b7409c06e82e9026a21c4207808d0a2e1ddc25080db015e02b464d867700c6012441a866b07a9103e81380dd02be04d4438852d0f5e11840578ef9015a36ac1358853081312dc50140dda04e0ce4227808d01ba064c1ecc233038d0376813844f015a1ddc046852d07b2095c06e867710e202bc64d87451076137c3b343d9a04e21c432243d5881e06d436786d309460f641ea8408856f1a5415b444fa04e0ce4258819304660d6c5aa844f04ae1c3231cd103209d12c681388710a5a1ebc23080af015a3be42588daa856f1b3c36985690ce2153431c908f056d191641984b70e49122e0b480f70915113e3d7902710e219142ed8293089e20ca322c35b0466064c0fe873289cf139c3228320889f147c60a85a505ea28d4515844f147112c613584b110a7027c429406f8032133c03744b1941e28344fb8a09096227fa429c5df14e9214653784a91531213e04f8a70908f091406991268e3b068c38e4845887a0f12421ca3f013e27ea420c52b213520fe07b80f50ced20f633085b50da915d61a6834f125905460a885b70ae91d063338740907711a424e805720351c7634686cb0b761c7241bc351069a28ea41ac1510cc216e463447a59e223302350c6a1057110962ed842482cb34940b28b8e898f286451384c713ed12d65388a9d098e282a08ac115096a14ba38ec4690a561a343d2871d1e6612723a2c6910e891f367f087cc906712dc54047cd8f9a25da418c97b12ea0f1449a480b93760b4a35cc17d0d71200625b8a7a8cef19dc04380188e4f21e447280d312811a5e34b84350856259234bc96d087a258232fc197038d0b4e36f819310bd0b26164865f12190b2616982c9127d050e34b86df1002050c8628726900315042a2854302863f22222c449088a2e2a300c80b0c0220045b844b59e1e12d453447018e0229f2416c22b1053084c504480b8c02202a410c0f701ea0062405c2df05aa2d82400c2db16b90b4656d82d115911fd625f89048fdf12f447b47e7868a044419090c50326180a3e6c97f0ca2250a3e5c4b7097e25da258c51f096118061688b0e857b092415e440f836a1b3c300840e8cef19dc00c47bd89ee13cc4bc468387de1a0a3ddc7bb016e02cc6af47bb9a0e3aca3dbc2810d8a09e23d7c449086e10fc5ca47839b563be4773880b1d251d8e36582730da51cde00191088e2b147c39b87148ebb027c6d5475b8b6616e42aa4759889210dc5dd47518a8219c2394c4f709e61ca23a2c469034619ac3a0c3a51b3519de33b90a28e670d147a14715822a1c52394cbaf09522d3a392ca030e2f12a453444cf8106133a38acafd096e2e42167c67b059d191e73c90770c8d1c06328864b14451a161f084808cbf0b04487461f8a5a139409845f39bca042476d45e58bda18ca2e0c12f09cb407c00644cf81120062236c68503b50476236811c88070c9422484f500f617542728bef0996100c3db871f0ec6133a272c3250fae1f7c3ae871f099f133c17e8cc6899f01ec2ea81b289831304554822316011306114821b16610fce0488ff086e30cd428285d1208631ba181c5f3208909962e085e4837b13dc2978f650dd906562228f66828b133c18140d987ca36846c781831b5903260db81bd064102fe7918c9c801b2a2430f800d06e2036447f80bf032a197c4f58145150e03245428329043e1d6c3c588131c761cf4635899314ee13045278f9102461392064c0c911fd051647f821f0cbe1d6c3c481450bb6032454284590b5e018a064c21f0cbe1d6c3c48f19019106564f58329043e06543c7871b0f4e14a484585db150a174c132419586da065434783f28cbb13f489e461f801a197406c419586de0b7c54341459e322a2c37f852514d5003647f80bf01b20dc40a2800d032a41aa2b9c5251a9910163708f9e832b197c2888329080a0db43c48f19150a0326545870514d500361b2812f06c614a436f819302220d1404687770642032430f819504a215cc0ed800c8ae714240e48571006615cc07590c70901003664d800c8c3f0d8c36f8193029d099630f843914d5053e3bb808d068a04440a781c90a8a2004019815a829f04441a2808d0eee0c8413281c8828b036405f8371028a23fc1b2814f025e051447f87010e2a044411a865f14ba14045458a8714d6163c58b87e7146207cc50e4701868a23fc3808715844a273a380c235028a197c47f832906da1e243c78f190e5e29743808f4d22751c065458a6b149e149437f85db0f89053e32f8405029d197e1a88a8a828b1e9c0a288fe829f0ca41b6878b1026053c54241458a520512202c22b150905160a28a8486e3036405f8371140a23fc20288ff042633043c7872f0bde) (q (ReplayFast.packedGroup 6 0x283a0bfc329064e26ca0b9c653088e17ac38e416f844e319a0b1c393072209920aecf89134505460de86ed0bae132c6e540f792da24cc2ef897281bb037459e82231625037610b8209164102a61a6834f1675028e3a686610aa901be1158747043e2c62017c15d006600bc0e9406d84660ce40c980dc8017409c06d800a80ab064c05440518ff20c2a005c06d001614b402887f502be04c2028c00b0fea14b4098902700da0154028806f0472002c12b85130b7623ac227817f0d0a139a037c00b0fdd01b60058b1c80b33b6c1bd8eb280a3409c02882ff001601441a386970146258c0b78fc50381014605180510a5a04c412b908c80ab01640b7905b0d2a0b9c02a908080a3002c3e580a30a5a158c0059027067221c4133815102c60d645aa869500de0144643806d01ed01be0b18695204e0d640a8800b10e2028c19c852d0262075c0e3806f094220d20b1c16f0145054681380a305ce05ba036d03f0cde257403682a481ef154c0b987510d99028e051800b204e0ce40a880f70016028c2968563204e0dcc0b180af015a045425f893882c714ac7e281ff0b9905461be835d015e02b408a88ee814714b42b180f7204e0dd40a881a300160dec19c8063015a028c0578163037e0ebc3c384df0ece073a0b1c3c108d2139c0b183e307ba183c34b827f1b36249438840a3971214ac7e2878701460ebc25c41a3801612fc48c415181ee002c3e5414f80560eaa07bc00b204e21c407b814f1f720a4a0a7d02710e202bc19c8b55001602b408a8937125a24cc49e893b06aa10d42ee876481ef409c438800b01ee0d1c0e340f78016409c43880af01ee018c0a881a3038d03de005902710e2099c057837b06ea14b42b1833900c603dc2dc83dd029e326c3ad866b035e11720a7c7bd0d2e053a133c287068e0eda07bc6d509ce03dc2b8826721890f163c3848300b50ede48b890b1226247427a8844852714b409882930d2e258c0e042938eee02344284151876a16cc0a84287922e242c48e88731fae0f120ebc7bd088607020e7c697039d071e0e386970381073e0e084f511f1071e4b18fb9159d033e2678123019d070648188ef078a24220d7c69b21f50546348859e829f12dc418414386b608cc0c9802c81bb3244098400ba04e002c06dc233081d03660c99103032618e40e0405f8bd61eea005c0ad0a5a002c0a1806300be115c0e3405f8016050c296902701b6018c0e78427068e0ce40988517011a159c025815106fa0c441ae8359035e037469280d9029e017a0a8d027067214b406d800b028604c428b856700961ddc013856300c6073c1f2834703ae0bbc89f8fc51a4a0374417815083af129c13781ff02a2415c06e41cf8a5a071e0eb8564836f05c473c85910c5d059e30a8ef6828714b409890270472002c1a3852d01b6018c056837b028603741e083390222145c3bb83750ace24941db804b036e139c0b1873102cd06de0db87371b06349489f4167815e36ac7498ef91dce0a1c135870d0b12214c2ee8166829f1ca4386414384721b7c295835d1f8a1bbc2e688390262065c0a74115839e1762051c6ef0286173202fc70d0a3e0fc429787d51e3212d2005c05f014614b4098800b01b6018c1e081c70c660f843c985130d3d028e03183c10a5a04c402f90270016036c05681c701460f9431740a3830a415c2b286351fd6048c5fb83dd01461c5408a41c7815a14b423087af0aca36ac759904f04d6013402582290f05045614984c70229054632a8229041e12fc5ab414980963e92076c84f1415017e81380ad047214b4230800b01b60dd41bd8b090f5e36ac77c8edb04d61c3442980ed156a0b845a5400b8a86409c19c81510b16002c2538fc50c06065c33b400b82a2162c2a180db204e0ce40a4800b0c7e180c0cb81c3038e00bc875805f094500b62c783390b2d002e19c835d225617ac0058fcd0ada15a41778a8d024600b20a4c14903fd05462a19027067214b40a88fc506b204c4057837d0c8e163c41d84a30d460a5c3f341518a86052406d902703fe054431f864708bb43ac2514151a04e036c2a1814903fe0ce4296835d225617ac00582ef0c6e11740a8879283ff0ce405786df06ba0df40ff82ef032e332a3ddc35d0015191e45a86368c7f1a9c2c99022898f1f5c40984c70811173e6bd8d9302fa362a2b2c7bb0c7e15946ca4543a04e08e406d852d015e11841ae8fc50c8e07fc2a18e650f5e3a4c779837b1db6060c41f41ff815e20e40ff40a982d2173c05483208f3b08cc1c481690f3905263fc81488c9f193c53f4857813e272a388c71109452156114820f16ad21467a08d83038920fe25f89d490773fac5ed8fe2906b01640b7883f094512d650084b513f238dc507405d88d2120c3c3805c890700ac01384828cbf197c2fe47878092013473544c7896a131c83a8a730e9f12a454f4745897e12d2392c46f0e491cce267812301ea2672392c69b10ed1c5621f843714b11c3653a809f141d1a162a1815a8cef40e40e3417f81ee05fa32ace831d7205f4726463f8f7636aa07bc6d301ee1b52133c63f04ce19c206dc0db04c519160158be489cf2b842738183031239020d1cd251936068a307ce6d1db63a4c0bd878289cf2b9473841c1875e0702258c8511411037643a80dc887713a427340dd90e60372089ceab0226) (ReplayFast.packedGroup 6 0x35c3c9846916fa038c12390ff07da199c3dd40a38e9a1a3422386530bd6028c2aa85b50d9513e627b84f9133118be539874f120d18ae47e87171501185627b84f314fd10d63988903086a23ea308c9f70c0609ec2528a0d0c22262425b8a03095e28140b2844e8c2318440af84088c2312bc502460f895e0992301c4bf141517de287839d08d2349485c87410cb22d921c0c457070117667068ea9092e3b0a2eac5b72009171e22b869c8b7b19f44a845778cf21a044a6456d8652203a2b4c6891f510c0e2e3830284b7385473c8dfe83430914195878b03421dd412d41a18db21e243c5878110260682289c51313d9081628082048ac73e3c5f245579b1240cc338454b93da144c50f42cfa06a08441674549860e1e822a1c3310a850f2e171824916be16f4794858d0795147635f86fc8a33066c40f4513828e27421a4c2cb0a2500be1a48519205a00ba289c3510f3d13d62168f2e859f177c4138769104a1dfc167416d847201440c983391e860fcc2bb816c869f141c24241d983b21e241a7820d15d513b619a870e89973e841e144b58d322f5a0fec1fd077106b603e81ad17d510fe28185d500fa2fac6f784ec887b0bcc2cb82f0885715b4140442982220d1416944258d1a1842201c0f314550f4611b84a6874f3ee4006437f85ca0dfa191c2d506460d9a1c9c3390d150c7e0798a2885b30ad412780fa80df01bc2a4428b81e623ca07cc0f901d509ee13180d704eb12bc27241bd851623c20cccb2d0cf22dc20c5c0f3110e19e451d40f59416179c53840df8a6e0c7c2b140198d2a0d7c088834105ca075c124874d0ad2122c6a4855501ea1aec1f480df003209ec0cc827481af14b4099818b037a21c406b8a66831706f4005818b01ae147c53089e511f22b045328fb9096e296a143c1470383086c726418b837a062c11b828d01ae002c4f288f9142e272410d8428837b035c0e041518baa08840a84175864a0c8c4904151864a05d417e854281af14b40998287087e035c2968871037a0b6403d815109410b6600580d710e230c2143c0d70a5a147409941bd830a04c206ec8710265035e06b842b01ba035c00581bd13ea242454c807b044605442018a9f149608767dc8832837b002c27a851f0a5e1f5c3ef87b10e3e06f410e828705b201ec2ea8223193a2be451f42d98a3e14bc3ef871f13c205bc4df4287948a18ac4f7421d801606f427a851f0a5e1f643978287043a01ec11180c0843b002c27a851f0a5e1f6439781bd050e13d428f852f0fb21cbc00589bf045203042a9821d198a279a10ec18507a106f627a851f0a5e1f7c38f87d71026240c47682d9037a23d41a88cc6837b3ee458e40dd81ae12d406e843f0fb21cbc3eb87b109ea06f4212807b0e4617542fb41bd8016035c3ec872f01ba10fc14340dd8fb21c6c06b800b120623b448285d5087a087447540d789ea035c1c984ca81af0374131800b031614b43eb87d90eea204c3978557026610fc11b828d06762d545db82bf037a196c5fe8649074e1c8c4e289c301ae0cac79b43a7896e27a20dec43f09ea152c28f81bd0bb21c8c1aa89f313ba2e7c25b832f0cea27a437484690a2619243658f21090216ec2da80e1074d155e3eb881305b2196c58e40dd89ea0374296813304c61f5c40981850aad17de64e89ca8aaf002c2ab41bd93ae06f44df459786be3f9a268c8db00fa23b206ec0dd179a10fc2cb40dd89ea037429784bf087e25ba1dbc5f1076d12d627a84b50b2e147c21e8a98885710ac26845d993be06f451c45cd859628da2cbc52f0a3e120a2c8c3511539015600180548ad30b9469d456385ca013a25acbef0969155e25086ed186104de09b82d7200d0dae4ea814713e1087610e836a89a310f4537420b8bc2082c268454397d601f4858428793a61c8c4f7418b83160a1c4ff446186f63682143c18b0a860a1c2968461015a29643ae88f88a87062c8138543001602b452c88f913ca299c04f8209086e14ac7da8acb1b29150e0c58a59095223e2218c5e7086230520c5c18b087e10ac47d415189ea054228ec8710fe9128625f8a9a884b002c618418b80160c2c27a9027084a14742a188710aae2d6c250818b1635155e185800b084a147457e87d7102617dc4ed45438616002c212851d13b612fc5ac8ded1695147649d891f037a147449944258ac60c2c212902710e2155c0058543153e37b44fa45638616109481388710aae12a400585428aaf242400584f50a3e0d5c60a85e7124e06f44b8455380f6261a212d02708ba147406e87d51e321ee42a385530fea14ac7da809f0849154e3a289088a972a7c37689f48a87279c8388a72899714bc263c51d0a3e29d225cca970dda27ba25ac4bf152912865ad86ed1635120e25f8a9c88bb12fc538444f897a27f2222c4bd14ad110e25b8a6887e312fc25e8a5287a317442ea89f2876f16c431a4393887e1caa1c8cf190a8e23ea1b9c9b5135a179c4de432d94021774507430ba04e0bfe831851904c50a96386890881bb13d42ab406f80de0372149c44508850a461968846850f1ebc34b427584ea1cda08fc51d023d099e1ce86ea839f0d540e742658016187a0ffc233178d075e1af854a83a7156c40141cf81e60a42027c33f009d02961e880a4838f0d3c1a68b36838312fc53141af869e282a0d1c34f06a2))) (q (q (ReplayFast.packedGroup 6 0x648138fb90289070600c800b096e286a0aac00b02a902ae53d870514d1002e13d800b038202ac04280628157018413d800b204e12fc11b85110a2e006405541c1896e409c030800b046e09ec288833b0a2e006447e89e902560a1c4e640ab93e2241419d812b13aa0dac0e0400b82ee147c005827b041602ac37284f7096e0cbc25784bd09ca099410c87310a5e1f5c40986e90c92349431c89e28433200456089e88157409c10e84bf0156091c54a40ab843a09ec81384af09ca099425e817704320a4c7dc89f3147229cc52a832b058a09140558b66852712fc13d83f1146e27c41628245094a0cac055c5c50155086610e827b204e12bc272820b0676145c030821905ce122c2b34219889209ec25784e504ca12fc0bb83f1153627c4538839d171e3494068864913aa0b5c10c87730ef21dec78c872f0e723d24861810b0cea01c407781b51ec1091e7dc8a96843b409c13d84b70a2e418c53f420b82ee147c2578265041623b448184350775082e8138b1d0fea3ee448340ab971e02ac6924177801609ec28b801900c212dc0bb8511204e0cec11b820b048e04ac10e8085088908760058b2f15fe18fc0e04177843a13dc372800b041612bc1328177098e14bc3eb88130c3e002c4fa421da04e002c54f800b043a091e00584828417002c4844195868a064c04683d882ef002c3ac41658a8e29a2030c00b02ee283c477851f0616283413d84b7140601844c484af04ca28144ed8165032a27f2030c177097e282c25b8a0304f60184042844e82ef098c0308177041612a413d8443097e29c404284bd1499082e0bb80610016091c513827b06162a7c27b84b7065e2a0453a8ac5097a1f5c52b8813070105de030800b1212091c478827b096e23f4257826511da23ec2a38177104623d440982ff120e13dc3e88431120a021447b4061801601842588061095e0994105851f05260d5c4ed8ac114190d5e00585e909ee18ba149c29306ae409c7dc860286af0a4c10580610952409c7dc845c841712bc132800b06ae082c54f435780160a4c8138fb909050a4e0308357052610221abc00b10650a4e2f484a909e629a2030c00b179a240c4778909175a20ac38f882310260d5c257826511da018414984b7120e23d447e8fb90fe90bf64a7856112910b6e17e88fc84eb236c13a8988830b0b6c483411f843e08ac4f7411d908623d2036c31f0b81002e813811f00da098c0c2800b0032047431589dc80170bfc00541fd832608cc0fe411f84f632b408f4275813e263a08fc3d50016091c0a2400b823e002c13a411f823e0f564388275895e003208fc11d094209d425f89f1023e29c213ac903152a41d440d87b5158a29ba08ec263023a21c413a43a581e637f208ec2ff0c1e04720aac01911e10476131811d108209d208ec019023a051625f8a22823b098c08e8fc520ae176c3fa81550db20cbc25f8a0b14e228dc4f8843702890556131811d0fea2a6c0aa82db874a28320aacfc5003202b416d82ef1b41047605684e504f604740aa83d51586115c6d58437095a2d2a1eac4ad01d9055613d8155095a213c6d5843714e10e9604f8a7282ab115c561411d895a2412042c5bb08ae0e7408e83e7009a02147e386831f1904ae804815502550e0e2de898086a7255449188e112a610fc4ab4145848a0d4c0a242fd87aa280a12fc217044608a455041df813e0e0a0a2c09f031e08240a281de84330cac0a382d704bd06b610c8ae7028e0bf40d64307860e2f9a1d1c3a31a5506660cc8b850cfa2dca196c3a5065a28221e5c337079506b619881ac833312340cc4655867a2eda123c255048d191e01380ea89af149426b463f96d2051c57f432d874a0cb231cca5514ae2b54528462b9442286408f8a248417082c507461f9532018454f443186ae10c230ac4931c15175670584911d4d169671284911dc912e607b85e70bba24da239c5410ba90c7618e8472894b37dc5b38a7086670ccc56642938c36331c48141d789722982071c5530e16279200cc52d0266006412a824700db09ec296806c8033006413d40d78bda092417281d70d6a0c746a24019a04e006412a8247051a098c25784e507e2115c06b40198a5a04cc13180e300320a4c2578a848527057c400401984c61294071829304ea13dc12a824710e2057c00c861513ea23b44ef84490b4a17744f346158c2a12dc583461595822c72149c293095e2a22149c90708920954123887100320a4c54f8a390b4a177453944a584f61294071c0e304f5184619890b117e5166e7b490f50b36128a071c52d0f2604c40718275171e018a2fbc67915a516a617082cd146d05e632a81790b5117960eb86610cae1aec18e85ed1a8905e60bc86548b6b389c2488ee68a1f3bfc77484971c5113e610f8aac88c7115c2e385e4888f15142a086ae848f12bc12340c9894e09e400180c91b5d0fb6706837b1c31091e123861e84172a644fa820b14e90e961d285e70bc22a621d2c3ed14e9091e8138611048e14b4098887102be12dc31542938c2a057c27c4247a04e1844149824681af035c3c985f707e10a4e3088293097e241454e84a914e10a4e06b852d06ba2c2402f87930a1e199c1d28f7501c604c2123c263048e14b406b80af015a1e4c0718b8f0526118c6d58ef9054a179c1f6c5df14dd091e29586df0222) (ReplayFast.packedGroup 6 0x109434683ef07d20b4436943ef84e21b2c054858b1f590d562e09063001901861aa84c5099a1ba4030881081ef03dc48141b590ae27020d5c7250d3618f40da83ef1041044e08981ab022618343098eba8827089420940f7897203dc2f0893c89e72aec48c8217161503b60768904882708a41078b3c819709bc06543fb8bbe26da121c4b3173507761fd8aaa8387163c12181c2832b149404f820f0bce077417b841281af179417284bf107a065406b4437803223fa15ecd5901723b6210fc4370579015e02b904882a7087c0a943f7886a354c1fb8d5489e31b0c2b0435586aa147226ac4591ac9134603c9050899343c45ba906a898f12cc2e044c38cb604ba25fc4d51b9112f62938848896f038c26888f889631b94600848a817f02fc48844af851623fa256c2d7059a2d72254cd1d092234521efc3df1f6112962b18d2a87bf407c1ef44a18d1a194c051862505d61b4a1ecc7a50a8d0ea629183d8858f186477e428f899604ca122c05b00c601341f340618cf60d5436d82c7048a3c643be80610f021bec14782fb0752063483f43ff8a0a0ffa24bc2fb013e0862245cfb104290a467ae829080f701ec143440187d610bc200448981e628b2125c5450495120e0fb851903f511c613d82d7048d06ae75a86091d6d06960d281aa88db11b42388aaf15d911c62e985d1154911b65308aad0bae2c32160c3f91f56429c160445d8b0641e2229caf51b72041c6e943819c1a04146eb41b38a06063c03e83810365113e33680e90e4e11363e68de88897112c2c085831c02041c742444b8896162470281071d11112e70f81071d9d11261a29118832306443b84409881202ba1f8c3f114c110268198e6505a302a46f8408ba196022a063c7a3018d0af620482d0840f0af4103444595ee3b42221c67d0bed10de16e82e1059a2dc221acec71daa0fe46ab4431880629720fcc1f905ba0b345b7440985be17321ffc5d10a762ce21f8c3f1168617845cc43f18bbe17745a043d985be19e41eac3511bd503ae234847101d50f1e3318cf887773af45998eb88063035401843a985f608dc003c00704c506ce198903103650e0e0588262823303047868118870304246ab412181aa04820d0c1c103410dae7488e07092e3a621b4c0f314690d9e0238f5886af0c64001827886a70ce411c81c2865717440b5432787c600ac1d441cb8b3a072a005c00b0a250c2e00586dc85ff002c3a542fb8016281a164c00b08990b0600584528527002c2614289801629e2143c00b14bd0a0e0058a3284f7002c50f426580162a3a131c00b1201096e00589ec848f002c4e8421d8016112a10cc00b14d908560058a90838f002c54941a98352071c0be8e1309223b32105cc8d1a0205f443f41e1866a0cbc46f41c79d0a12446ff41a98f9239420bfc50300f21b5a0b8c6e10dc6155205fc25d059a251a054c0bf015216e42f785bb035205fc475868f11f2241c48188f311f6058410a817111e905fe0d488ee82eb0844106895682e31a3c7de82a310e2176c3638219001902fe054868f0b7206a42f785bb06863d8c379901f03c20d4c0ba82c90aea0d9c3c5873d15e102a605483e5078d02a605485b9035217bc2dd85a1017e27045048a0d13fe27ec11484410ba214047de812d0bb6262430e8079140221343fe40bf82fe1a3c2d985b9035205c42dd80bf0352274c0b080ad04d6363a05fc17f01521a3c2d985b9035205c42f785bb042e082c0e38fbd054621c42ed86c7001a08744c289cb1392275c2828079013e14843cd85d1017d0876438800d1f7a176c151868f02c2086614180f3059a096a0e3c0ad047e271c4218fae82ff16e42dd81c703521a3c0bf89f8838f1a3c51a417f815217bc2d0868f145a1a3c0bf835d145105fe34790a1001a1484515809f0bc210e410b879b0f721fec30e85d1147102a62dc81a90b7602a441480a90b7206a42dd8365047e05fc1358d9482ff16e40d480ac8153082c34785b30b7206a40b885bb06ca08fc1158e830bde08646a880a9012a3d8c1f2822b0d1e0f0c75984f1088205fc0e3836d0f161cf456b89a902c226c210cc5b9035216ec1b2823f04561a3c294807107ca0f0c2b284d5100e0f7424f8e0d1d5212442e040a98b7617bc05489d304561684105899f012a3d8c5a389a4841714341f283c2815316e40d485bb06ca08fc34785ef041602a457482fb157102a608b822b1aa202547b1821907fe3c140544219864e2bb40e3907d1629082e2dc81a90d1e17bc10e820b00f2071c10c420b8b7206a410e868f0bde0c9c2d0820b00f208ac0e38ab306da1e3c38d8ae308723c1a105c5ef122616e40d48b39103a1c7c144890a835306a4105421d8bde16ec5748079122d08661ff807715da3d8c552420b86c636da0d4c46d2125069e18287c2834b080c0d281a7035234da0eaca29147e292c5228355209505de0bb8a48815702ac5404145869a0b040a241c18382286c3258a248383193432741b18016152a0d0c7011535001e0058006832b1a2443b4177947a28fc6f689e082ab32843b081b0828b0cbc1b4848909920682058c00b0161018616381d4803315dc1c1400b84c6002c00c8061038209ec25f84bd1446021450a40618a5a43c40a2800b003209ec030815502ee147c5108a13158206544ee41458382002c00c8a250016)) (q (ReplayFast.packedGroup 6 0x345c6e2862c828f051c0a441658472059429c814901c601ec2a980950816370c014857100c60ebc846845b00920dec23d91350b520fda0b2c1030472038c03d8553012a05fc0b28e5882ff08dc0564165820608e4071807b0aa6052411c809500c6116c000829f21ce25aa0a4c07b026104d60da85530c5204d468f4103820608e4071807b0aa6025411b8203015a06d412381471a3e10bc4d08aa70a060cc436b414788b6018a09ac42f1395040e03180e3047201ec04a85530206116c6af842f026a08dc5004135846e038c03d8239012a040c1bd8553015a04d468d818902f634840a48d18826b154c04f898f0406140c4f3818f0c22175c6008a72820708e405881b080f708e40968383036204b411c838306f6096c03d84710816040469b40e381c604b414340e38472038c52c8103013e080c4c6910f07be2992081c23713fd03361c182390157188c0314059828e05fc09a8a7f0206296c28080ab11fa273402c8a41044a0a2403181a10f8a2a0453e80cd16da2ca40e089910f1e0d04286872f0ace012c02381fb02c9051e02c8a41026a29fc19489cd0bb60b740d68147150106b602c8a41139a23f414482dd0206296c05582250f4e29a416d842f03e1068614480ab0a520d8451787030cea1e9c5018059148204d453f8329139a0b6c0ec417f8206296c09a8a7f015623f44e68059148208947348c6d13d21e3c11a872f02cb280c6558a68828f15cc534410380b229044e688fd051202ac09a8a7f044a070c540835116da1e2478c810314fa39cc56e8a76820704d453f8059148223f41448165139a08940e18a8116da1e2478c8351015611641948add14ee0d242918a2f0dfe2f4453485850bce27a450180d71436040c0a38b1f0001059602c812e826b016409a870714b504d64e6805914820a247b189e90a16407c4c881ad1eda286a055c13500b2290447e89cd18da1e2478c80aa826b04d44f482891ec60a2429480591482273447e8a7b14fe0ca4636878b102631bc0db8a5a826b016452088fd139a0a2463680630f121e3c78c872f14d202ac60f85ef14b5016602c8a7f18020a2202cc9cd11fa04d44f480590512059453d817f14ee0684540812d0f4e264416d900283430a243728a7d11fa04b44c890b318d6068439d8f190ed62f6450183d1145d05fe144816514f604d44f4852702fe175c5e88a5a82ff27a447e8289025a136c4c84165826a27a447e8301051104d61448135180229fa09ac16514f6016453e8289025a26447c08a1b11fa3c1452d81c3150227342d1822905c205fc51782cf140608cc09a41c384b20a220dbc7a900c505fe17183cb1db9059647e89cd05123d8c11c8a7f025a264419a81651f7a0a8c1c987a70bd60a8453480ad05b6280c0ef820f145e05fc25a80630b8e296a0b2c289025a26447b18a7f04720ce447e89cd00b229f45408f811436129c5178135041e280c7258a6902c3208c71b4135a1d6439c1c04059851223f414c8c0114fe016451782e7025a264409a89e90ba629ec8598649226a018a09ac289025a26443478a8105ce300453f83390bf6280c0b288230e7a0dfc27f8a1a80b3273402c82e9036e27a409a8a0302c20a1486d41b780b20a141448299180229fc2e985d714f6296c1468add015a0b6c53b80fd01e635da02cc28505120a646008a7f139a286c02c89e9028e174c2eb8a7b14b6116456e810314ee03f41d24059939a286c1618299051223f453481b7038629ec114843900c6115402c41c3854e018a0dbca69139a0b0c1428289180229fc47e8a5b0a02174453d823900a2070c50180ad036e077a0e1c23906720a24096835b0326070c4c8429985320f7c53f429985120a64517868f05ce04b454089910ee2204478c836d13d217ec0b28a0286db136c47e4299851223f414c8a81025a26443b888190f6629a4268825914b50c0609687d313210a664e68289060229ec534829911fa0a243b8881110323c643d98bd909a229dc56e8a5a860323f411485ad14d10a660968990819b0ec453f850506520d4414488fd060242dc1b689e914b61e243c584591e321cf458a8a6900e2151c0538a03046a0a6439f80cc876329ec53f83b1045623f21d8c3291e2a29a21d3c5930fb50cfe19f8c2e873735742488d2e842f34b42488d4e82eb0e6c10b891102ea24ba10bc413042e2ac21cdcad90826240a1abc3c10b4d0b261e082c886870f041cd429387820a4a193c3c107650c4e1e083b0843b0f0410e4055846a01520a9c32502a50c36313840885a3115c23942c1879e0b020bac20f02e900f601e845c85570c341ab42818ad60c9a13cc50509d901561af805482e70b7416a82cb157903761d385c081471704379800c81172cd46b5406f8146022c80f806e8117037429580a30a1a14d43478871094101be06e90a5084a01bc346806301521b2c0458556814721c4097408b81ba428418990a5084a14ac34681730a0e0c5c2349033011501be1c1868d00de1d8c05484250b16028c852906e80df09643468871214a028c850830f060a08fc188842504f20a0436983ef1e2e01ba140c0a90b1616fc330842a84f30f1c8508311060a0c3c05190a506861a3c295868d0d620b4414082790d920aac78b864507d205e423643e99baa3c0c7408eb51c923a8c2c386b885a34284182830f0146) (ReplayFast.packedGroup 6 0x168409988eb02ba02f404c82010bb6271c4e986210ffa204c4e4856113ad019e00380610b820d1428680030eee3504038844903263f8c02d8149009a080c11a81bf026201a4033415d939211044e940678222030403381338e5a204c4e489c713ae15844e94131800e0d140018d410a1a112402d8149037e01347f180610b82064c08888eb00cf139c1058ffd0a1e019c0be836a80d301a4217844114dd01a6530803388722962001c193068a00cc0348003026201848208193134d04c656f8d830da904b67ee90f2811306a40c4817b1c05000e0c983450222000c0348ffd00c241044d3882f15be1b2a001c061068a064c0019041039101a60c9834500d200ce0448033039103e62c9820080d30184179811103260d7c1a284052082257c49282b905660c6407c800700c204dc1798345185e2b7c39f8b7f1b0e1704031853d00d202c670c84911da501860968007800e098a005c20d03e5001e09980610162001c00581b703e1018658f80070266002c030813102ba125c17d8247041e36520aec58f0f390186003813301620574177839300c105760998007001604d60318117805e119a030c283016209ec13281c709160184099410d89662752066c135062502a603d812e8143028406a805881430284481832b11f1028603980a1015202ae25d80588153098c48485290026018a039c07304c600dc05080a911e612ec02c850708d209e40b088fa815323cc47f86f70d5210dc07980fd1c61028601b890480e701cc481807b094e00dc48288f11e7a206c3a180a9014223ba054c07b094e23c44828f3d07222042050c11711f202842eb816d11d9028608b816b15e2034c0de407391f223ec19a8c6f10221ee478c86d90a0604341f5842d0bba14941ff8f4909ae151c3cd8785083e01cc0318495007e028482a8326806f02ac054890311f200dc7dc823901a2034c13e88f0806f00dc47940ab84c623e405489030156045c3938c01047102ae054890311f22c9402c80d5047102a6131807b015500de13188f90a0602a4112807b006e242447d83eb039e0ba433180cd04362e0c36a815d1a69073e13188fb0a4a1b6c2838117021a23c460982910e7619243be8785039e119447f834f0462149c661901b1cd6004c3488f84844b098c01b8fb9120602a414288f9044a0ba433186d50d9e163412c80d10471096628383c716c62caa112c8f101a608e201bc059022e23e401b8b2501aa0894066890304730cac483422585d211d404a88eb059a12dc8738d26843701ec31140378436098c47c8503006e192414888f0843723c447c85030522194448340a98152098c379890700de23fc47880d3058a03cc39a40a984c602a403788ff043312ac02c40a985d23ef4294866320e61b54054854e842b38842498eec82db05b42fd4209895612cc4bb41fd8e0a17747a540bf84ba02fa0b9c17303bd05d60ba8227120505066018181028107ce19487f083bb0efc7bb82b483a315042dc83a2836310d40ee83f680c319ec326832f00c105fe30b82c681f3064c1af81f301f10556182904c81b3105420b8d9c806338342488ea8805f116c098817f006200bc207817f08b600c406c81d0805f116c22b826301b205fc1c18031005e096c143821903620552017c383042a06c40178e4c83e3102c0d88e4c83a3098c24b90d283870d6c0fe41b7848e086c12d40d988b6098c06c82fb041e091a06cc45b04c605fc101813106b60cec123821b01b2096a0bfc45b026505261af8193220503fe2938c82811b023403181c30265023609984cb044a0234827820920b2016c0978fa1089207c2046cb89044a03fc2e084cb00c6080c0028047009a052417582f1046e111c36384bf0a7a04bc49483ab036e070405c84a9011a0e5c0bf41b7840606dc0e885f4846f059405b81998b4a124c2478e1c82cb0664249848f1add0526023806304060594233814882cb08942e084cb043e0592112c5271f4214d20b2c6a902ca367c05b8ed88413087c17885c10d52059415e41999b4a12446ba416582ca08940cc41f180c6080c311817e83bf12b456482c5157d076604a81930ea5070e22d81488383368c2488d7082930524115822513a505260a48a44836f06d411288428367215427941ad8c861a920d0c82d02e9063e12f818f1632086c55c418f8412083c556417f82fe0894114821b164105fe0bf822304562a8a0bfc4f915b105962218ad10d022c420a4c229138d051e25f8394826b3f6c164412b902a12442224103963e43da03ec45b070d01ee031803180f6098c01884df00fa040c13188fd0a4e048625588fe8207116c829407d80f608e4476810300f608dc101826311de241c47c818f0bae04b403e410380f63004131403180f6098c600803080fb150c46d4031846e01ec13180ad06f604b408180130472048403e88ed046e08e403d8031012a080c47c88db0bae06ca018c93511ba24e44988031123d048689a864911fa23b448388f90242236a03ec09512fe25a449588e91236061403e9130820701ec5e8826280f7002c096807b0016116428481030472023a081cf550a69038e07e80091ff21562005c0e30472002c11c80e3026201ec28b833b06f609540958237048e0b5c05684971af9038e1c1827a80f708e4071807b012a08dc081816502fe051c2a981b5026a)))) (q (q (ReplayFast.packedGroup 6 0xb9433840d782c23f3a05ac0a90b760f7c017827b034e0b4426f812f0b0a0e8406b81c10da219c412880b506be423469941c18d121a4c15380b481af03e4098858501ae02d611d8636815302d448480a900c202d401780f9026223d41ef82d5001a241c194851b11e61a0416583d482e70a4c3e38342816b00bc05a81f305a902a60548116829f00bc15c40b5829e16ec0178237088e14f40b981a7073a045c03d82350a7202d47aa812f068241043db862d0c8617b205ac3df063e0ada045c08b07ae02d41cd80b7095102d605980b90381022e1eb85d5042e02d404541738b7600bc0a782370a7a111c13182cf000e05cc1db8f8f075624a40974173859e16ec017814f046e14f422382630632426480681711f1e05cc1d5862d026212140f581e309c609b2167c5bb005e053c11b853d022e0c7c89a88050c5908de2dd802f0da21b4c11b856f063a3e3c0b9813109be0b3c23f831f0c6d0b3e18e86d10ade16ec36982a70cae0b3a18fc07b05d50b3e2dd82cf05d50c762dd802f063317c431642378b7600bc1f380c30c59053e18e8319063e1b442b7802f04c60f7c1eb802b013205cc006813101fa02b411b85d900f6053c097431f863a16ec01783e7009a0c7c2ca82c7209e4164175820b025d0c7e2dd802f07ce013431b8f7b00f60ae218cc5bb005e0c620a7c26304760bac2c28929029d0c762dd802f0da60c660f982d5204a18b20f9c5bb005e03e4054863682a715bc0b98d3d08a2103423f409f94b2027c4ff413583461c4c5388a0b153a084c0f940df8d52164c3528643056501f6019815301be04d453880631c6a29cc03e84ab14d504d606f842714e2016405f84b314d5037e01980df00f604d206fc0df025d054e4c780df81be03e421382d481bf018451f80df09ca23ec18c8a7300ce279c53882df02a50c6619483a914e1037e272852300660f7c47d8a5914e6018c2808e6913ce037c3c4878b1e32204c7db90e50cea108a06fc32906a22db428a8cc121d2080c50c8a0101be28b214fc317053e23e2019c033062e29bc0198317088223ea019ca61006623e218bc42d085e240a187c185054a38fc08e430d88d618ec133430186d22a1217dc03711b50b6e2ee85e1135d01ce039898082870ce41b38233028640f216ac16102610b4e03183e303790b3e03d825885932e8c17082dd12b101ce473807312fd0b1e03d8634836306c44f242c59212241c03988da85470fe415142c386be120a15ec47b0e7d0ae60b082b59f4204c202ec16102ba0172135c26b12050a9e2aa85ed06390a8e05a88f8854328fc21c8a44853f10e45304299932e298c1b88a70852311a413e421b86a21c247e98970800f086c003428d9ede001a144cdcf000d051e0a38006850f1354003407d80fa001a141c395000d09f6733800681ff03fc00340d781ae001a13dcadd000d09e67b8800684cf0d3c00342658f52001a051c0a3000d098e25f800684bf12f4003425d861a001a12dd073000d09664068006849f0e1400342479e5a001a11cc3c3000d005e00b8006844b099c00340138026001a106d093000d082e26c800683f31e9c00341f18d1e001a0efc2a3000d073e18b8006838f1bd400341bf9b0e001a0decd65000d06de6a08006834f2f44003417f8d56001a0b9cff7000d05ae379800682cf3ef400341618a4e001a0aec507000d052629480068267115400341318a6a001a095c533000d0436298800681f3143400340cf8a12001a062c3bb02fe059c779405380a63ddc0fd40bf853e001a04cc399000d02064fa87d3153d01ae003850d068a000c2b3403d826e04aa001c04b000e019c0018061068a143408890eb00d6170405f823505d62e242b380050072011c02681730256202c175809900c6170409580c5088e056c040803d1c1d0206079831f06d2122451c89c5142228ec1978080807b112c0958dff1c2a35b420e83130f5a1d5c01e801d035102fe003806100d6170400190eb068a064c28682eb00c6159c0818047009a0d8c0d381fb01324104229808d017e04ac06285930b764262061c04d209102f611b81990c32240a04cc601010501ae003800321d61434293806b004e03ac24f80c30a6901ae003800321d6019c0308345032635043bb807100d6080c11a904f009a0e5421d834b000e0bac0a38427017a0264034c0691bb502f64818a3514420304397878f0f9e291204cc1df03f20b7416a8709158d01ae00383451a8214346b087770a4e000c875806700c2064c08881fb03ee01ac187831506c6033c277804d0f0e11bc25186a705d6018c003814707ca116c7a882b68107170407e86a90255006600c828b1c2d019e7b180068007001c00183450a1a3daa001c00700060184033813705e60d146a080830a1a11240888099017a208435040bd800e0d140018d410222018428684490106019c179813701320b4c12784cf0a52170405e8063029201340df853507ca06a408640bd800e0aa45eb409983260d7c20280991fc60d7c15c86a50fca03e204ccddb104201a60828e1880cf001c00183451a82020c286844900ce1ccc4108695009a128a033c0070d1e0d1400187771a8201c40c9835f00c2019c81e8203046a02640988069017904c647c890311ea241c4dc8908817b0304396872f10261e3c6368a49142628f484f8a448133) (q (ReplayFast.packedGroup 6 0x94713806307c2386c0848e190f2a1e5c3d183db1c4215ec25986b7064e38c4022903b1c0d003e0018dfd00c6009471383db1c420f8470d803b1c52009c02d908d1c0e05f400784b30d8205d470c827301d5003e011857b0ab61bc40a587eb04aa1e64075834308ea12ac27280e88007000c71780651c3204246c18dbc800700a401d8e2900c6009471383db1c4215ec1f08e1b0ab6318c63286490d7a11dc0018dbd090e00843ca81730f2e123424787a3021a04ac02d8b890fca38c400780390c8235dc18984ef083a0e2c7164003807638a435e80251c4e018c1f08e1b08ee19240148b89211a381c001864704de386436a818315f5000e01d8e290d7a00947138029211a381c03183e11c361f946bb87191c1a016c007864907b638842bd802f02ba12041568d31003e02940c18e1907da09bc0659067000608fa01dc0251c4e00bc1f2845e804b009470d803f00762fda01fc42700c6011c7109089007e035c20b87e51aed011e031802507ae386a01fc0330077018c06783f5004a386c2138113007638a4023813d1c4215ec01f8d771e363584842403f807e0332023ce29008e38b40128e1b027a388405c8d77082e00fc0bf830a81731fcc05c40479c5202f46bb80470173383405c8d611a6102f630680251c36106c10e813d0f82031c71040479c5218340128e1b015a0794703813d1c421054022830a8077009470d839d05010096012838f084e06f2012c033004a018c01d8047084e098c1ee8283071e001c82c904f1b7a09f4698847907f2090c5ce403b9aee0f74710841701ae00ca012c0bd007635dc15180251a6100ee71480bd01e2063c70681cb1c0e15f402680331ac2181469883af007605f46fe40f1817a38a4710803301ae009420a84171a6238b46bb81870fe6383205ec025084e018c1c780bc819b105c0664025804a109c031838f01e20f9a0c7ce2900c6109c0c38d31071e2d241f341878c3202e4160417f8c2638aa0bac4e5001a330c3328fec82cb17041de800c82a713a40ce4133819e05840d54131848217d42ec4083843e0bc404141138266078a044c2dd05c2291a015c1d10112054c5c48269005602b40318013000e06e40898e530261054e2e08cad001904c60b284b301d9044e04481d100c6044c0d881b902f6061a089c17b045e0702044c1d100c600ac0bd81b9019e06a41f39089073a0e7c0c78b89211a09a41c68175025e04c4089823d02a60dec1a38c9b001a1554044817f0b3d044e0898229042223fc25589348263071c0984175819e04442728061047e05d42ec8113038e1db20c7c1d100c606e40bd81a907ce0e74844802b171202b4846890304d609a40d98153031e076c1a3820f001a12ac5a64153a1120f9c11f823d06f607141a386d5001a054c04441b383a22e24134802b04d606a403181b902f6422484680ad07ce06cc0ed823f047a0dec1a3800d02ca02240bfc2bd02fd06ce48181b3041e12cc5a841db9ad636442e7830109221cfc23d85c0831f14e40c785ce838316c42db81c083a3058404b402b82f6033c16a817b05a600aa05ec1c504f100ae01580bd00c605ec0dc83e7211242340e882330a72139a0e8c1b902f6018c0c3c3e7073a056610c85c0817b05ec015837b00c6033c13282d504c6137c2e0812f0f7e0862015c15903a200ac0dc81a902f6018c846805b0fca0e7c0fd80490bda076c0f185c1017a061c2ec41e3819e0b5205ec1fb0b8202f40c3c2c321b902f605e850e82b3074401581b9035205ec1ad81e300c6423402d87e5073e118c1c481fb009205640ed8483094600040c3850f098223fa0f1c35b03a200ac0dc80cf00c6423402d87e5073e118c0fd804903b6120c25185d906a9074603181b902f60f9c0d4c2d302f704cc031409784ca018a044c1a9011206240c180971c7102260e8808902f6124474641d19cc612446f941b980c62d240dc41c589be09920e0c0cf16c906e60998f5504c906c601782c6834318547584175834205d20d3c1b51b55068e7a1865e81d703ac1414197867e090208dc44100f2447408d41678aa2442a0adc3d3013105361b982db07f626aa09cc48914d5045e259800c81af035c25d84b3022e057402c4117805e0b5453540d794e202fe0038062817712c416240b580ce2a6a017c02f00c502a60e281a50361028e07682df1085021620d8d9680fb105420e8d9880bf016406a82748027052403e85b700be028c009821880bf00bc16a8fa100be059a03ec02f0c6e01ec1474007800e07cc1274035866a0532003c007015200bc13180b5017e096c0e884e109c604bc01a91350da2099c14e82970d66035c092912c806b00bc12d812f010a02a424c84e309c202fc06e856903a216ec1ef80d70bda02b40d3834504ae091401a81b700fa056c1d386750d8a18dc0cb82030536045c1eb8001061e01c405d8b05020e022205dc9c3027202ec47541398e5e1e3c4e381a30645045e27184e1055e0aa4190407d825e0d142dd802f048a00d40db84e309c202a4369882f022e06e409c8295015a0f5c00081650332143c152807d082e07040be8e8f092638020e0c1b511d5069e11d811681af00bc2d740b581520f7c05a86d10d2a086400640b581ae150405a85bb005e3e8416a84a481af02d405485bb07be00bc7d0813101ae153434986d10da6) (ReplayFast.packedGroup 6 0x10447f4001805e002c0fc800100f60d6c00280cf001a0ce412c83b9032617ec37c84070286021c0fb83530cee118c16a805504e2098401286a902a50036002827b000202fc0028cad00220034104800100f60184017808f0031001601e80230002018400880bf00f600fc25380e90e4e0014336844c807f00f4011800b000201840fc82c50caa02fc14682ee807b002c000835b00c201ec04a8091032605b40e1875f1fe207da011c00100f600bc00ccb1f0ac90046000800b00f600bc031804500222c7c20781010ac90046005800100c2018c022800503f20b12002c4b1000304bc0318001000e0044179834101f20012008c001000e00bc00882b900160d7c7bb80191f46015c43e81dc80333ddc005835f03f2081c7fd8599035900460008f69002203e4005802f163e01342b3830904020b540614011800203e41828005809a159a000c00701f2053c0088005000200fc1794001801600bc01183b7000e053c02d8011000a011c0009069060d0006005801100b6012c027806b0b82000407c80190079013e08883411a863fe407182ab1b09011e005802f00460edc003814f00b607e41259065035a05c40238341009e334a023c007001607e40a7802f00460edc0d686a50496016c00880050b820004088806b026e055c31980471ff607d40f78405025202a40d2808b11d9011e07c800b1f4603ec7fc82b102aa1b9a011c007029e016c0088005001607e40178b1f008e0bcc09b802303ce012c83480de80970b64103404781f200fe1a08566803303ec7fc86e680230444005802f060a0c4418a835f087a087c00c81e903d6008a002c005029e001c000800b03f200bc03282350126004401f8b7d00b60bcc09b8169040e037c3f28022807f00440058065046a080c0a78007203e016c025800101261704088800b005e00fc89f8125056a08242708597031a011a008c011029e09a2032c011029e001c005802f076e0194134802f056a1384005801902d217040fc8207035a1f9c2fa80308033170400581f905e2087c07e86a90032023474f818b1c110196017863280b7002c0fc8082808f016425d8a63153620244f84001808e05840008b8904d2006a000c1a9008e05842e0802f163e2e2413480010b69010e54d8e6914c5004e0ae84690789002e00980430016018c4848007059201a2005c01300c6001c021805b0016292c0098063000e016c0058013025e019480f8063000e010c0178a9f13b204d40158a8108d60e7413f9041014d016e04489c705be2752005c00b002604bc032901f00c6001c0218749015a035c02d89c7005644a47c589fa80b7149402d807305ee28342f3821315e501ce2b985e71419016e19483d90ae61e444e080f5026a2c5c593802b00b227e403e85c08017016c009812f203e018c003804301ae0a9420c841b030a002c42180a30109002e06b8013025e010c0318007054a407c0058072810b0ca46a6407d971e03840994065808601944ec806500fa23ac056802f034d01f606b8065139210bc0328063000e004c039cba300d1019606b806500b6018c0038013011201a42178a3d0c621e2478c854713fd01a600988f50026035c3c888ef08660dba032c05b0086035c533842f1211016e03180070086004c056802f1b560ae415280ed0b821e44593811c801702240c288f5001623ba023c02f0569010e0098fa1005e08e2009c0430026018a021c04303a2011c030802f00f602b488d8564808f010c258806104f60b12021c3df00c2003402184b300c6001c104804500e5010e05f8043001a018406b84b300c60114505899713aa2a740ca8a62808b0e741434043801a12cc2558a7c80830a2c007403f836e082c1798548807300e4833403b801a01b4145843106d203cc41b8b3f147100e6035823e8053065c1754027946a07c454c4025a06e06ec7bc402381ae008c765807d1dad008e06c80851d9d007e031801b21121f94000c00f0036051c014801f00c60f9c0138023211200ec01c837b0b821244748857d020a03cc2598de10fba00042ae817d004900ee083800e8073051c0078ed30162105c27285c102ca00841ba86ad056604e200fc01f0b82041c23040298036051c0138023001e00a46d38d951b1e010c2bd861903020f241e687ad0f5636d43ab87ed00820ddc80787e31b4204541428e6f1b6500a600d814700c6009c01180290062186417f8e910afa060460181410bfe1af436087e91dd63b4c1ab80650aba0002014c01b028e00a475480b711fd00a600d8147082e035c0628bb0804f006c0078ee909221704258800c8047006c39080628037006c02690590041006e00d806307b6098c02683d707ba003c0829059209e09f40118de51bba34a40c3838106f6056200dc06307b601341eb83dd001e044c12f9059048a0ebc82780230036008481d81051bca37746e68d291ba200cc1fc857d02fa18140e940218042003a012c12d201d008e0828de68043041c034401f8922369a007c0251c4e05ec001c0251c4e00ec714806307c20f6c70d8e210ab615ec0018dfd0046003c71786bd08ee02940b9818902fa123c70c8e07207638c2007c0251c4e018c1f08e1b000637f4011803b1c520f6c710857b0ab6003c6de84790f2a04243cc8e190fd6007c378817302fa12342478e0720f638c200fc03b1c52))) (q (q (ReplayFast.packedGroup 6 0xa4097400d82220032014c001000e0184522400780520184523802d006600d4003802e806b407c0bb8004800f0184016806b164a001a019c02900c2291c019803500d631cc4e38059005612ac3a685c0806b0004002802900c2291c0168a4b147e1774150901f13c22924111833303aa13f402c85690056271a019c061005a00be0008005149627ec2ef80ad1086441a016c1f100de03f4036800e805304bc258800500062a6c01b8298800f000451f8a491496291451e80050bba14941f580070d0d003629b806a800b003447a803700c2001437b80ba800b24240048001000a00b40148fb50bb601840b5803711f2240c019897111c617440c885a312290016002896f005b00240008029005a0cdc7da85db03be164c030816b006e23e4481890711b60cd41bc83ff0b5623b40388203034500b60048001005a00a47da85db00c2077c0b58037000a23e4481803d005e19240b3863b16fe20e40e6803f120e236c2e88034807f000401b88f907d60a7c0068903128a237c2e881e1156e094c0c885ab1cea168c116403d800a2412017c06102d600bc0688907000200dc47c89030656236a017c001006e23e448189070ba214040f08c6f10321ecc27a838f090d00b6014806102d60014227802f001200040148fb5066e0d74016837d0fe605ac00281ff120a3624819825d0cd201840b580371afe061405088da805b00a4030835d006e0dec171802d005e0ee41f981d8805f00040148061006e001447c890311da00f421f84bb11c900b6004800100523ed40ef859300c200dc47c89030bfa172c01688ed087e236a016c35d00a200b2014c00d11e90016006800312b607c4002400d86ca00bc01484c3001a0162014c0291209003647d803f06ca00344848001005e00a4481870510561c7c0b7851512322c94478403f805224140378120807b000401b88f91206239c21f88ec800b01bc002402f920e0004481803711f21584017881c805302ac0148009007e11a401e8041093a1a8c4794041876a017201ec3650e92132401e8001007e240c01b82df129e0bf440c87b311f214042e886b106ca252c27a838f052206fc1768ede807b002400084c908d2057416f8fc5008600f427786e31a1217e40228d0e807b000401b82df0d620d9447c890309d6010401e80f7008a0ff44768221043608144c14045800200dc01988f912061744305860712e207f44c1403d800200dc16f890311f23c042e8897113061c14415871f007a0dba020c0010081010e0048001006e23e44818cbf1dbe13bc2e889711306177477080418b9217e201fc4c9000200dc48188f909e2241a01ec0011206089c48d40378012025a017c71f02de23aa014c4b311fd002e0058904804b00040144023800204c200fc0d714dd007600089d2803700041204019800208fa006c8f506a22422005c043148d001e2ee84410ba215e405987ff05ea203a001c009001a002c0318265000e0b9c03080fd00323ee406e8003060210c4079828b13163c1451c40198012003400582e701fa018c1328003095e0024030800b05ce0ba40318265001a03a407e80030862446c00c8007060208a41bd83808033039c694898500f223aa006c00d06b601bc0058063000e0b9c1bd90eb163e040c2cd819b090607ec44184a2801b0024006806304ca001c030801905f609ac02f81b5013e08a408d8274803302b400582e721d600240058063000e01bc057806105d200340748265003605341f880f700f2446c00c401b9ae604146b340199a2a0414689400d8012002c031825b001a406c14486c507a606fa006c00908d2096c0ae800b05d2018c030892504620a44362815a80170024006800b0032099409340198012006412d802f001a002c07e845f124a0f841484019801a43ac010806121cd0036031800d0d2a1b4c00c8263082203fa00cc00d0d2a0f94369400d8eaa002e010806121ce002412d806317120f940f680e48013058426983550002002c26e8009021a018400688db00c600dc25580591f72301c1ce8b45120d003600484b3120900260868009003200340b0800b01fa249417385f28033018c019821909be0892004c009096629c2004c00909662a52004c00b00c2007421c85dd02c2052400d8efb02c219e43408a37132e006451180d30926007c00486731bc6123c18d8dde803f058471181991b76330c824401d800200740a48a98803b0524484814914ea052400f801d1539007e3028439003e002c0a4802301b627d2011c149001610e401189d9045201844cd843f00ee0cc453381190056034406a830d00b1007e0a480ad015e0cb4386801e804710e40a480231336002c4ec8229004a0ce419e8080804b05244ec899b0016009401e82e70032289c08680d305ae37046ec403d829227640b08a8b001603f451d80f3059a04341bd8e10804b05840a48a8b00162d5407e810d0341008e030800a803f04346d4401d82c205242598a8a8033002c1ac816109c6170c15d8249066e0b8c00480c88017002c0b085c1029200642598a9c803701fc77c4019803205842634019801624145388a47025e000454a90d50652004680f8a9a801b006c2da400b8016003400d400b821a00340b085c1001600340b085c10022003c2488214802300340078107003900360b087548017007c2da400581fa) (ReplayFast.packedGroup 4 0x48c13b81c8804b0d9400d801900d60afc1b7878f0e5e0074038820b04de0092006c00f0b8200c400d8019001a01ac59280288057018c1f2802786ca009a009d06b0005002600480128003000401c4029800200ea013c0090569001659f800480473c14002401f9cd2001200ec0c10009005e1158004802b1c144ec40078006001c0028001002a047c4f780270c361e2c409801714c2075c85b901f1329005e0008005002a27bc013861b0f16204c3c48f19023e007c1b2906d132a407c0148a971532149440b8fb70dfe282433a85db002e016417c84fd144230341a086490036007401585450a9a1d3412685c100a6334c4258022802f00040148a99064a0d940168a35069217040af81cf08d2005c5108e5b04ce19240a2402d8ad200ac00e402780020d441a68026802b0d940978001002a09ac0568029065a441a014c00100de07c401440158002067c0e6800d00d6005454c806f005303f4180800e802b000451a8b25152e11f43c588130f621e243dc8f190e3e0ca436c834d003e21941b290e10fc214945ec86750afe19fc2f185c102be016427e865d21ca157c181853f07d60c5c00a8421075a026425184650fee309c27d4015800a026c09d810f000a026c04e8163002a01d4200400780022a52001c001000e00a40018a948053)) (q (ReplayFast.packedGroup 3 0x54401180b513e1003e007800114c602d40008003000e005c3848023035e01ac4cb400f8002001c0018a6313e2054400f8011132d0006000876f001b009c00140018006009c0018007002600ac213800d00021b4c3aa869521d50006024800f01de005c15f813f06de1e243c7878d1e321cbc24d801d021601c4068820b06ca0ebc0008179002a272a007c06f03e203f2006c06307b6000c0038013006e003c213802b002e0d94006806f03e21704201803101e6006c00c8067041a28e42ed856c801b003c1b2800d20b6128c144805900423a9408384771d421b14760402186ca006c00c8345032601ac01286d50042) (ReplayFast.packedGroup 2 0x8003001202aa001c00107be045a000c00102f60032000c00b0002000c0038a63146e004c1a68997000a0042005c0010006001c00b8365001e09245318013132e005454d800b0e1227c40d784290b2100560008a630026265c0078341048d004e00080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24691 : (runProg 6 (evenMask 217) (s24691,get4 s24691 0) p24691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h44 h64 h68 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1200,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1200,Z1200⟩,⟨Z1946,Z6102,Z1946,Z1946⟩,⟨(R Z2838 u103 103),Z7323,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z270,(R Z4339 u103 103),Z270,Z270⟩,⟨Z1358,(R (R Z5297 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z6428,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R Z7573 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R (R Z4779 u15 15) u72 72) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1477 29),(R Z5404 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,(R (R (R Z7845 u64 64) u118 118) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z996,(R Z4902 u72 72),Z996,Z996⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5744,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z7086,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1216,(R (R Z5243 u15 15) u79 79),Z1216,Z1216⟩,⟨Z1999,Z6156,Z1999,Z1999⟩,⟨(R Z2865 u64 64),(R (R Z7369 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z321 u15 15),Z4543,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1395,(R Z5313 u84 84),Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z6478,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3044,(R (R Z7642 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z696,(R Z4800 u72 72),Z696,Z696⟩,⟨(R u93 Z1499 93),Z5460,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),Z6895,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3372⟩,⟨⟨Z1102,(R (R Z5080 u84 84) u103 103),Z1102,Z1102⟩,⟨Z1751,Z5804,Z1751,Z1751⟩,⟨Z2628,(R (R Z7127 u64 64) u128 128),Z2628,Z2628⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4039 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5261 u15 15) u79 79),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2046,Z6212,Z2046,Z2046⟩,⟨(R u113 Z2933 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4627 u103 103),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1414,(R Z5345 u84 84),Z1414,Z1414⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6534,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u44 Z3072 44),(R (R Z7686 u64 64) u128 128),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4831 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5551 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z6955,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3455⟩,⟨⟨Z1142,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1142,Z1142⟩,⟨Z1818,Z5843,Z1818,Z1818⟩,⟨(R Z2678 u84 84),Z7204,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3689⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),(R (R Z4235 u15 15) u79 79),(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1335,(R (R Z5281 u15 15) u79 79),Z1335,Z1335⟩,⟨(R (R Z2080 u72 72) u103 103),Z6288,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2987,(R (R Z7530 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z503,(R Z4757 u72 72),Z503,Z503⟩,⟨(R u12 Z1433 12),(R Z5379 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7729 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z941,(R (R Z4868 u72 72) u103 103),Z941,Z941⟩,⟨(R u93 Z1592 93),Z5595,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R Z7022 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3533⟩,⟨⟨Z1175,(R (R Z5211 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2797,(R (R Z7264 u64 64) u128 128),Z2797,Z2797⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1204,(R (R Z5231 u15 15) u79 79),Z1204,Z1204⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨Z2843,Z7332,Z2843,Z2843⟩⟩,⟨⟨Z290,Z4427,Z290,Z290⟩,⟨Z1369,(R (R Z5301 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2187,Z6436,Z2187,Z2187⟩,⟨Z3029,Z7584,Z3029,Z3029⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1486 93),(R Z5410 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1004,(R (R Z5059 u15 15) u79 79),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5763 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1220,(R (R Z5247 u15 15) u79 79),Z1220,Z1220⟩,⟨Z2031,(R (R Z6168 u64 64) u128 128),Z2031,Z2031⟩,⟨Z2876,(R (R Z7387 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4563,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1402,(R Z5321 u84 84),Z1402,Z1402⟩,⟨(R u44 Z2245 44),(R (R Z6489 u64 64) u128 128),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3048,(R (R Z7659 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u80 Z711 80),(R Z4809 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1504 29),Z5476,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3384⟩,⟨⟨Z1111,Z5106,Z1111,Z1111⟩,⟨Z1762,Z5811,Z1762,Z1762⟩,⟨Z2652,Z7148,Z2652,Z2652⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4156,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1281 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,(R (R Z6232 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2946,(R Z7507 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4651,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R Z5352 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2301 45),(R Z6552 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3093,(R (R Z7696 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z906,(R Z4840 u72 72),Z906,Z906⟩,⟨(R u93 Z1536 93),(R Z5562 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),Z6959,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R Z1146 u118 118),(R (R (R Z5199 u15 15) u79 79) u84 84),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u44 Z1823 44),Z5859,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2719 113),(R Z7210 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4243 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z6354,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2993,Z7537,Z2993,Z2993⟩⟩,⟨⟨(R Z508 u76 76),(R Z4766 u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1452,(R Z5386 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2324 109),Z6608,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,(R Z4874 u72 72),Z979,Z979⟩,⟨(R Z1628 u64 64),Z5637,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),Z7054,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩,⟨⟨Z1182,(R (R Z5215 u15 15) u79 79),Z1182,Z1182⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨Z2810,(R (R Z7291 u64 64) u128 128),Z2810,Z2810⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1208,(R (R Z5235 u15 15) u79 79),Z1208,Z1208⟩,⟨(R Z1976 u118 118),Z6128,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2850,Z7345,Z2850,Z2850⟩⟩,⟨⟨(R Z295 u72 72),Z4455,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1383,(R (R Z5305 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u44 Z2198 44),Z6454,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3033,(R (R Z7604 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4788 u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5416 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩,⟨⟨Z1065,(R (R Z5066 u15 15) u79 79),Z1065,Z1065⟩,⟨Z1729,(R Z5789 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2605 113),Z7109,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3999 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1224,(R (R Z5252 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2035,Z6182,Z2035,Z2035⟩,⟨(R Z2889 u118 118),(R (R Z7397 u64 64) u128 128),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4587,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1406,(R Z5329 u84 84),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6500,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3052,Z7665,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4817 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1508 29),Z5495,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),(R (R Z6931 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3397⟩,⟨⟨Z1118,Z5129,Z1118,Z1118⟩,⟨Z1788,(R Z5824 u103 103),Z1788,Z1788⟩,⟨Z2660,(R (R Z7169 u64 64) u128 128),Z2660,Z2660⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4203 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R Z5273 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2055,Z6252,Z2055,Z2055⟩,⟨Z2965,Z7513,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4679,Z459,Z459⟩,⟨(R u12 Z1423 12),(R Z5360 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2312 45),(R (R Z6565 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3102 u108 108),Z7703,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z927,(R Z4848 u72 72),Z927,Z927⟩,⟨(R u29 Z1557 29),Z5573,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨Z1155,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1155,Z1155⟩,⟨(R u44 Z1832 44),Z6030,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2748,(R (R Z7226 u64 64) u128 128),Z2748,Z2748⟩,Z3741⟩⟩,⟨⟨⟨Z247,(R Z4277 u84 84),Z247,Z247⟩,⟨Z1348,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2997,(R (R Z7556 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5392 u84 84) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2329,Z6624,Z2329,Z2329⟩,⟨(R Z3207 u128 128),Z7804,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4881 u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5660,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z7060,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨Z1190,(R (R Z5219 u15 15) u79 79),Z1190,Z1190⟩,⟨(R u109 Z1917 109),Z6080,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2820,Z7311,Z2820,Z2820⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1212,Z1212⟩,⟨Z1986,Z6148,Z1986,Z1986⟩,⟨Z2859,(R (R Z7352 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4515,Z300,Z300⟩,⟨Z1391,(R (R Z5309 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2233,Z6464,Z2233,Z2233⟩,⟨Z3038,(R (R Z7632 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4796 u72 72) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),Z5427,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6888,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3328⟩,⟨⟨(R u93 Z1082 93),(R (R Z5071 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,(R Z5795 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z7120,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3633⟩⟩,⟨⟨⟨Z88,(R Z4016 u72 72),Z88,Z88⟩,⟨Z1242,(R (R Z5256 u15 15) u79 79),Z1242,Z1242⟩,⟨Z2040,Z6196,Z2040,Z2040⟩,⟨(R u49 Z2895 49),Z7492,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z369,Z4607,Z369,Z369⟩,⟨Z1410,(R Z5336 u84 84),Z1410,Z1410⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6520,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3061,(R (R Z7677 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4823 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5524 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6949,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3437⟩,⟨⟨Z1124,Z5174,Z1124,Z1124⟩,⟨(R Z1813 u103 103),(R Z5832 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,Z7176,Z2668,Z2668⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1328,Z1328⟩,⟨Z2070,Z6272,Z2070,Z2070⟩,⟨Z2982,Z7522,Z2982,Z2982⟩⟩,⟨⟨Z478,Z4731,Z478,Z478⟩,⟨Z1428,(R Z5369 u84 84),Z1428,Z1428⟩,⟨(R u109 Z2316 109),Z6580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7710,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4856 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),Z5584,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3525⟩,⟨⟨Z1169,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1169,Z1169⟩,⟨Z1850,Z6046,Z1850,Z1850⟩,⟨Z2757,Z7240,Z2757,Z2757⟩,Z3761⟩⟩,⟨⟨⟨Z262,Z4316,Z262,Z262⟩,⟨Z1354,(R (R Z5293 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u44 Z2151 44),Z6410,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3005,(R (R Z7565 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R Z4775 u15 15) u72 72) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1471 29),(R Z5399 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3232 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z990,(R Z4887 u72 72),Z990,Z990⟩,⟨(R u80 Z1646 80),Z5689,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2576 49),Z7082,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3568⟩,⟨⟨Z1196,(R (R Z5223 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨(R Z2834 u103 103),Z7317,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,(R (R Z5228 u15 15) u79 79),Z1201,Z1201⟩,⟨Z1948,Z6106,Z1948,Z1948⟩,⟨(R Z2839 u103 103),Z7326,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z281,Z4388,Z281,Z281⟩,⟨Z1359,(R (R Z5298 u15 15) u79 79),Z1359,Z1359⟩,⟨(R Z2184 u108 108),(R Z6430 u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3023,(R (R Z7577 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1483 29),(R Z5405 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R Z6676 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3258 u128 128),(R (R (R Z7848 u64 64) u118 118) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z998,(R Z4903 u72 72),Z998,Z998⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5745,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z7089,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1217,(R (R Z5244 u15 15) u79 79),Z1217,Z1217⟩,⟨Z2000,Z6160,Z2000,Z2000⟩,⟨(R Z2866 u64 64),Z7373,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z322 u15 15),Z4547,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1396,(R Z5316 u84 84),Z1396,Z1396⟩,⟨(R Z2239 u108 108),Z6480,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3045,(R Z7647 u118 118),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z708 80),(R Z4802 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),Z5464,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3373⟩,⟨⟨Z1105,(R Z5081 u84 84),Z1105,Z1105⟩,⟨Z1752,Z5807,Z1752,Z1752⟩,⟨Z2646,Z7137,Z2646,Z2646⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4047 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,(R (R Z5262 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2047,(R Z6216 u118 118),Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z7501,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,(R Z4635 u103 103),Z406,Z406⟩,⟨Z1415,(R Z5347 u84 84),Z1415,Z1415⟩,⟨(R u44 Z2263 44),Z6538,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3080,(R (R Z7687 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4835 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5558,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6956,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3456⟩,⟨⟨(R Z1143 u118 118),(R (R (R Z5195 u15 15) u79 79) u84 84),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1819,Z5847,Z1819,Z1819⟩,⟨(R Z2679 u84 84),Z7205,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3690⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84),(R (R Z4236 u15 15) u79 79),(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84)⟩,⟨Z1336,(R (R Z5282 u15 15) u79 79),Z1336,Z1336⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6290 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2988,Z7533,Z2988,Z2988⟩⟩,⟨⟨Z504,(R (R Z4760 u72 72) u103 103),Z504,Z504⟩,⟨Z1440,(R (R Z5382 u84 84) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2321 109),Z6596,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7731 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z959,(R Z4869 u72 72),Z959,Z959⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z7039,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3534⟩,⟨⟨Z1178,(R (R Z5212 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u68 Z1860 68),Z6060,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2801,Z7268,Z2801,Z2801⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1205,(R (R Z5232 u15 15) u79 79),Z1205,Z1205⟩,⟨(R Z1973 u118 118),Z6120,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2844,Z7335,Z2844,Z2844⟩⟩,⟨⟨Z291,Z4431,Z291,Z291⟩,⟨Z1375,(R (R Z5302 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z6440,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3030,(R (R Z7587 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R Z4785 u72 72) u84 84),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1487 93),(R Z5412 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6692,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨Z1007,(R (R Z5061 u15 15) u79 79),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5764 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z7095,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1221,(R (R Z5249 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2032,Z6172,Z2032,Z2032⟩,⟨Z2885,(R (R (R Z7391 u64 64) u118 118) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4575,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1403,(R Z5322 u84 84),Z1403,Z1403⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z6490 u64 64) u128 128),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3049,Z7661,Z3049,Z3049⟩⟩,⟨⟨Z722,(R Z4811 u72 72),Z722,Z722⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6918,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3385⟩,⟨⟨Z1114,(R Z5107 u103 103),Z1114,Z1114⟩,⟨Z1763,(R Z5819 u103 103),Z1763,Z1763⟩,⟨Z2653,(R (R Z7151 u64 64) u128 128),Z2653,Z2653⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4194 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1286 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2051,Z6244,Z2051,Z2051⟩,⟨Z2958,Z7508,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z441 65),Z4659,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),(R Z5354 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2303 45),Z6554,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7697,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z907,(R (R Z4841 u72 72) u103 103),Z907,Z907⟩,⟨Z1553,(R Z5563 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z6966 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩,⟨⟨(R Z1147 u118 118),(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1824,Z5863,Z1824,Z1824⟩,⟨(R u113 Z2720 113),Z7213,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4247 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6362,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2994,(R (R Z7538 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5387 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),(R Z6612 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R (R Z7795 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z980,(R (R Z4877 u72 72) u103 103),Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),Z5643,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z7056,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3542⟩,⟨⟨Z1183,(R (R Z5216 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u45 Z1873 45),Z6070,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2815,Z7307,Z2815,Z2815⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1209,(R (R Z5236 u15 15) u79 79),Z1209,Z1209⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,⟨Z2852,Z7347,Z2852,Z2852⟩⟩,⟨⟨(R Z296 u72 72),Z4463,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,(R (R Z5306 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u44 Z2199 44),Z6458,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3034,(R (R Z7611 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4790 u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5420,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6884,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3320⟩,⟨⟨(R u93 Z1070 93),(R (R Z5067 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1730,(R Z5791 u103 103),Z1730,Z1730⟩,⟨(R u113 Z2612 113),Z7112,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4007 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1229,(R (R Z5253 u15 15) u79 79),Z1229,Z1229⟩,⟨Z2037,Z6184,Z2037,Z2037⟩,⟨(R (R Z2890 u118 118) u128 128),Z7489,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z356,(R Z4591 u103 103),Z356,Z356⟩,⟨Z1407,(R Z5331 u84 84),Z1407,Z1407⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6504,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3054,(R (R Z7666 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4818 u72 72) u103 103),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1509 29),Z5499,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),Z6946,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3399⟩,⟨⟨Z1119,Z5163,Z1119,Z1119⟩,⟨Z1789,(R Z5825 u103 103),Z1789,Z1789⟩,⟨Z2662,(R (R Z7171 u64 64) u128 128),Z2662,Z2662⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4211 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R (R Z5274 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2056,Z6256,Z2056,Z2056⟩,⟨Z2970,Z7516,Z2970,Z2970⟩⟩,⟨⟨(R u12 Z471 12),Z4687,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1424,(R Z5362 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7704 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z929,(R Z4850 u72 72),Z929,Z929⟩,⟨(R u29 Z1564 29),Z5576,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6982,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3501⟩,⟨⟨Z1158,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1158,Z1158⟩,⟨Z1845,Z6032,Z1845,Z1845⟩,⟨Z2749,Z7227,Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨Z256,(R Z4280 u84 84),Z256,Z256⟩,⟨Z1349,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1349,Z1349⟩,⟨Z2133,Z6402,Z2133,Z2133⟩,⟨Z2998,(R Z7558 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5393 u84 84) u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2330 45),(R (R Z6625 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4882 u72 72) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u80 Z1638 80),Z5662,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),Z7064,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3563⟩,⟨⟨Z1192,(R (R Z5220 u15 15) u79 79),Z1192,Z1192⟩,⟨(R Z1920 u103 103),(R Z6082 u118 118),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2822,Z7314,Z2822,Z2822⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z1213,(R (R Z5240 u15 15) u79 79),Z1213,Z1213⟩,⟨Z1987,(R Z6150 u118 118),Z1987,Z1987⟩,⟨(R Z2861 u64 64),(R (R Z7361 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z304,Z4519,Z304,Z304⟩,⟨Z1392,(R (R Z5310 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,⟨Z3041,Z7637,Z3041,Z3041⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4797 u72 72) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),Z5430,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6890,Z2382,Z2382⟩,Z3335⟩,⟨⟨(R u93 Z1083 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1736,Z5796,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z7122,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4019 u72 72) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5257 u15 15) u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2043,Z6198,Z2043,Z2043⟩,⟨(R u113 Z2921 113),Z7495,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4611,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1411,(R Z5337 u84 84),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6524,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u44 Z3062 44),(R Z7678 u118 118),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5530,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2495 49),Z6950,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3451⟩,⟨⟨Z1127,Z5183,Z1127,Z1127⟩,⟨(R Z1814 u103 103),(R Z5834 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2671,Z7180,Z2671,Z2671⟩,Z3682⟩⟩,⟨⟨⟨(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84),(R (R Z4227 u15 15) u79 79),(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84)⟩,⟨Z1329,(R (R Z5278 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2073,(R Z6276 u118 118),Z2073,Z2073⟩,⟨Z2984,Z7525,Z2984,Z2984⟩⟩,⟨⟨Z491,(R (R (R Z4751 u15 15) u72 72) u79 79),Z491,Z491⟩,⟨(R u12 Z1429 12),(R Z5370 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2317 109),(R Z6582 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7711 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4858 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),Z5586,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3527⟩,⟨⟨Z1170,(R (R Z5208 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u68 Z1851 68),Z6048,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2787,(R (R Z7247 u64 64) u128 128),Z2787,Z2787⟩,Z3762⟩⟩,⟨⟨⟨Z263,Z4319,Z263,Z263⟩,⟨Z1355,(R (R Z5294 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u44 Z2152 44),Z6412,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3006,Z7567,Z3006,Z3006⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R Z5400 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3233 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z991,(R Z4888 u72 72),Z991,Z991⟩,⟨(R u80 Z1649 80),Z5734,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2578 49),Z7083,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3569⟩,⟨⟨Z1197,(R (R Z5224 u15 15) u79 79),Z1197,Z1197⟩,⟨Z1940,Z6096,Z1940,Z1940⟩,⟨Z2835,Z7318,Z2835,Z2835⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1202,(R (R Z5229 u15 15) u79 79),Z1202,Z1202⟩,⟨Z1957,Z6108,Z1957,Z1957⟩,⟨Z2840,Z7328,Z2840,Z2840⟩⟩,⟨⟨Z282,(R Z4391 u103 103),Z282,Z282⟩,⟨Z1360,(R (R Z5299 u15 15) u79 79),Z1360,Z1360⟩,⟨(R Z2185 u108 108),(R Z6432 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3026,Z7579,Z3026,Z3026⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R (R Z4781 u15 15) u72 72) u79 79),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1484 93),(R Z5408 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z6680 u118 118),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1000,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5751,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z7091,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1218,(R (R Z5245 u15 15) u79 79),Z1218,Z1218⟩,⟨Z2001,Z6164,Z2001,Z2001⟩,⟨Z2872,Z7375,Z2872,Z2872⟩⟩,⟨⟨Z323,Z4555,Z323,Z323⟩,⟨Z1400,(R Z5318 u84 84),Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z6484,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3046,(R (R Z7651 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u80 Z709 80),(R Z4804 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1502 29),(R Z5473 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),Z6903,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3375⟩,⟨⟨Z1107,(R Z5086 u84 84),Z1107,Z1107⟩,⟨Z1755,Z5808,Z1755,Z1755⟩,⟨Z2649,Z7143,Z2649,Z2649⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4123 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),(R (R Z5264 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2048,Z6220,Z2048,Z2048⟩,⟨(R u113 Z2939 113),Z7502,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4639 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),(R Z5349 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3082,Z7689,Z3082,Z3082⟩⟩,⟨⟨Z883,(R Z4836 u72 72),Z883,Z883⟩,⟨(R u93 Z1534 93),(R Z5560 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z6957,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩,⟨⟨(R Z1144 u118 118),(R (R (R Z5196 u15 15) u79 79) u84 84),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u44 Z1820 44),Z5848,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2680 u84 84),Z7206,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3691⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84),(R (R Z4237 u15 15) u79 79),(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84)⟩,⟨Z1341,(R (R Z5283 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2083,(R (R Z6292 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2991,Z7535,Z2991,Z2991⟩⟩,⟨⟨(R Z506 u76 76),(R Z4761 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1443,(R Z5383 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2322 109),(R (R Z6597 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7774,Z3158,Z3158⟩⟩,⟨⟨Z960,(R Z4872 u72 72),Z960,Z960⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z7045,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩,⟨⟨Z1180,(R (R Z5213 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u68 Z1863 68),Z6062,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2804,(R (R Z7271 u64 64) u128 128),Z2804,Z2804⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1206,(R (R Z5233 u15 15) u79 79),Z1206,Z1206⟩,⟨(R Z1974 u118 118),Z6122,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2846,(R (R Z7342 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z293,Z4435,Z293,Z293⟩,⟨Z1380,(R (R Z5303 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2189,(R (R Z6448 u64 64) u128 128),Z2189,Z2189⟩,⟨Z3031,Z7599,Z3031,Z3031⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4786 u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5413 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6696,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3317⟩,⟨⟨Z1042,(R (R Z5064 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5776,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z7096,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1222,Z1222⟩,⟨Z2033,Z6178,Z2033,Z2033⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z7394 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4579,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1404,(R Z5323 u84 84),Z1404,Z1404⟩,⟨(R u44 Z2248 44),(R (R Z6492 u64 64) u128 128),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3050,(R Z7662 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R u80 Z819 80),(R Z4814 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1506 29),(R Z5483 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,Z3393⟩,⟨⟨Z1116,Z5111,Z1116,Z1116⟩,⟨Z1765,(R Z5820 u103 103),Z1765,Z1765⟩,⟨Z2654,(R (R Z7162 u64 64) u128 128),Z2654,Z2654⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4196 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1287 93),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2052,Z6246,Z2052,Z2052⟩,⟨Z2959,(R (R Z7511 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),Z4663,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1421 12),(R (R Z5355 u84 84) u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2305 45),Z6560,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3100 u128 128),Z7699,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z908,(R Z4846 u72 72),Z908,Z908⟩,⟨(R u29 Z1554 29),Z5568,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z6971,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨Z1148,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1148,Z1148⟩,⟨(R u44 Z1826 44),Z5864,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2731 u118 118),(R (R Z7214 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4251 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1345,Z1345⟩,⟨(R u109 Z2116 109),(R Z6382 u118 118),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2995,(R (R Z7545 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4769 u15 15) u72 72) u79 79),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1462 u76 76),(R Z5388 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2326 109),Z6616,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R (R Z7796 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z981,(R (R Z4879 u72 72) u103 103),Z981,Z981⟩,⟨(R (R Z1630 u16 16) u64 64),Z5644,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z7057,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3543⟩,⟨⟨Z1184,(R (R Z5217 u15 15) u79 79),Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z6072,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2817,Z7309,Z2817,Z2817⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1210,(R (R Z5237 u15 15) u79 79),Z1210,Z1210⟩,⟨Z1983,Z6134,Z1983,Z1983⟩,⟨Z2853,Z7349,Z2853,Z2853⟩⟩,⟨⟨(R Z297 u72 72),Z4479,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1389,(R (R Z5307 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2203,Z6460,Z2203,Z2203⟩,⟨Z3035,(R (R Z7622 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4791 u72 72) u84 84) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5422,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6885,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3325⟩,⟨⟨(R u93 Z1076 93),(R (R Z5069 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1733,(R Z5792 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2613 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4011 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1231,(R (R Z5254 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2038,Z6188,Z2038,Z2038⟩,⟨(R Z2891 u128 128),Z7490,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z357,(R Z4592 u103 103),Z357,Z357⟩,⟨Z1408,(R (R Z5332 u84 84) u103 103),Z1408,Z1408⟩,⟨(R u44 Z2254 44),Z6512,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3055 44),(R Z7673 u118 118),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4819 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),Z5501,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6947,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3433⟩,⟨⟨Z1121,(R Z5168 u103 103),Z1121,Z1121⟩,⟨Z1799,(R Z5827 u103 103),Z1799,Z1799⟩,⟨Z2665,(R (R Z7172 u64 64) u128 128),Z2665,Z2665⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4215 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R (R Z5275 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2067,Z6260,Z2067,Z2067⟩,⟨Z2975,(R Z7517 u118 118),Z2975,Z2975⟩⟩,⟨⟨(R u12 Z472 12),Z4691,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1425 12),(R Z5364 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7707 u118 118),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4851 u72 72) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1566 29),Z5577,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z6984,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩,⟨⟨Z1161,(R (R (R Z5205 u15 15) u79 79) u84 84),Z1161,Z1161⟩,⟨Z1847,Z6036,Z1847,Z1847⟩,⟨Z2750,(R Z7233 u118 118),Z2750,Z2750⟩,Z3758⟩⟩,⟨⟨⟨Z260,(R Z4288 u84 84),Z260,Z260⟩,⟨Z1350,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1350,Z1350⟩,⟨Z2136,Z6404,Z2136,Z2136⟩,⟨Z2999,(R (R (R Z7560 u64 64) u118 118) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z554,(R (R (R Z4773 u15 15) u72 72) u79 79),Z554,Z554⟩,⟨(R u29 Z1468 29),(R (R Z5394 u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3209 u118 118),(R Z7808 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4885 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5681 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2574 u118 118),Z7066,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3564⟩,⟨⟨Z1193,(R (R Z5221 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1924,(R Z6084 u118 118),Z1924,Z1924⟩,⟨Z2828,(R Z7315 u118 118),Z2828,Z2828⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1214,(R (R Z5241 u15 15) u79 79),Z1214,Z1214⟩,⟨Z1996,(R Z6152 u118 118),Z1996,Z1996⟩,⟨Z2863,Z7362,Z2863,Z2863⟩⟩,⟨⟨Z307,Z4527,Z307,Z307⟩,⟨Z1393,(R (R Z5311 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2236 u108 108),(R Z6474 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3042,(R Z7638 u118 118),Z3042,Z3042⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4798 u72 72) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2384 45),Z6892,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3337⟩,⟨⟨Z1091,(R Z5075 u84 84),Z1091,Z1091⟩,⟨Z1749,Z5799,Z1749,Z1749⟩,⟨(R u113 Z2617 113),Z7124,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4023 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5259 u15 15) u79 79),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2044,Z6200,Z2044,Z2044⟩,⟨(R u113 Z2927 113),(R Z7496 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4619,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1412,(R Z5340 u84 84),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6528,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u44 Z3066 44),(R (R (R Z7681 u64 64) u118 118) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4825 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5538,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2499 49),Z6953,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3452⟩,⟨⟨Z1132,Z5189,Z1132,Z1132⟩,⟨Z1815,Z5839,Z1815,Z1815⟩,⟨(R Z2676 u84 84),(R (R Z7187 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3684⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),(R (R Z4231 u15 15) u79 79),(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨Z1330,(R (R Z5279 u15 15) u79 79),Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),Z6280,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2985,Z7528,Z2985,Z2985⟩⟩,⟨⟨Z492,(R Z4754 u72 72),Z492,Z492⟩,⟨(R u12 Z1430 12),(R Z5373 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2318 109),(R Z6584 u118 118),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7722 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z934,(R (R Z4860 u72 72) u103 103),Z934,Z934⟩,⟨(R u93 Z1583 93),Z5587,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z7001,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3528⟩,⟨⟨Z1171,(R (R Z5209 u15 15) u79 79),Z1171,Z1171⟩,⟨(R u68 Z1854 68),Z6050,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2795,(R (R Z7256 u64 64) u128 128),Z2795,Z2795⟩,Z3763⟩⟩,⟨⟨⟨Z267,Z4334,Z267,Z267⟩,⟨Z1356,(R (R Z5295 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2156,Z6416,Z2156,Z2156⟩,⟨Z3009,Z7568,Z3009,Z3009⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R (R Z4777 u15 15) u72 72) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),(R Z5401 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z6664,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7836 u64 64) u118 118) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z993,(R Z4891 u72 72),Z993,Z993⟩,⟨(R Z1654 u128 128),Z5740,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2579 49),Z7084,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3572⟩,⟨⟨Z1198,(R (R Z5225 u15 15) u79 79),Z1198,Z1198⟩,⟨Z1943,(R (R Z6098 u64 64) u128 128),Z1943,Z1943⟩,⟨(R Z2836 u103 103),(R (R Z7319 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,(R (R Z5230 u15 15) u79 79),Z1203,Z1203⟩,⟨(R Z1971 u118 118),Z6114,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2841,(R (R Z7331 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z283,Z4416,Z283,Z283⟩,⟨Z1368,(R (R Z5300 u15 15) u79 79),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6434,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3028,Z7582,Z3028,Z3028⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1485 93),(R Z5409 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1002,(R (R Z5058 u15 15) u79 79),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5753 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z7092,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1219,(R (R Z5246 u15 15) u79 79),Z1219,Z1219⟩,⟨Z2030,(R (R Z6165 u64 64) u128 128),Z2030,Z2030⟩,⟨Z2873,(R (R Z7376 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z325 u15 15),(R Z4559 u103 103),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1401,(R (R Z5319 u84 84) u103 103),Z1401,Z1401⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,⟨Z3047,Z7652,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4805 u72 72) u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1503 29),Z5474,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6906,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3382⟩,⟨⟨Z1108,Z5093,Z1108,Z1108⟩,⟨Z1761,Z5809,Z1761,Z1761⟩,⟨Z2651,(R (R Z7144 u64 64) u128 128),Z2651,Z2651⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4132,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u29 Z1266 29),(R (R Z5265 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2049,Z6224,Z2049,Z2049⟩,⟨Z2942,Z7506,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),(R Z4647 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,(R Z5350 u84 84),Z1417,Z1417⟩,⟨(R u45 Z2299 45),(R Z6550 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3087,(R Z7692 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z894,(R Z4838 u72 72),Z894,Z894⟩,⟨(R u93 Z1535 93),(R Z5561 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R Z1145 u118 118),(R (R (R Z5197 u15 15) u79 79) u84 84),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1821,Z5851,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z7209,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4239 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,(R (R Z5284 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z6350,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,Z7536,Z2992,Z2992⟩⟩,⟨⟨(R Z507 u76 76),(R Z4765 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1446,(R Z5384 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2323 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z962,(R Z4873 u72 72),Z962,Z962⟩,⟨(R Z1627 u16 16),(R Z5627 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),Z7049,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3538⟩,⟨⟨Z1181,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1181,Z1181⟩,⟨(R Z1865 u108 108),Z6066,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2807,(R (R Z7282 u64 64) u128 128),Z2807,Z2807⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1207,(R (R Z5234 u15 15) u79 79),Z1207,Z1207⟩,⟨(R Z1975 u118 118),Z6124,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2847,Z7344,Z2847,Z2847⟩⟩,⟨⟨(R Z294 u72 72),(R Z4439 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1382,(R (R Z5304 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u44 Z2197 44),Z6452,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3032,Z7603,Z3032,Z3032⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4787 u72 72) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5414 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z5779,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,(R (R Z5251 u15 15) u79 79),Z1223,Z1223⟩,⟨Z2034,Z6180,Z2034,Z2034⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z7396 u64 64) u128 128),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4583,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1405,(R Z5325 u84 84),Z1405,Z1405⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6496,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3051,Z7663,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4815 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1507 29),Z5493,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6924,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3395⟩,⟨⟨Z1117,Z5114,Z1117,Z1117⟩,⟨Z1787,(R Z5821 u103 103),Z1787,Z1787⟩,⟨Z2659,(R (R (R Z7166 u64 64) u118 118) u128 128),Z2659,Z2659⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4199 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2053,Z6248,Z2053,Z2053⟩,⟨Z2962,Z7512,Z2962,Z2962⟩⟩,⟨⟨Z455,Z4671,Z455,Z455⟩,⟨Z1422,(R Z5358 u84 84),Z1422,Z1422⟩,⟨(R u45 Z2310 45),Z6564,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7701,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z926,(R Z4847 u72 72),Z926,Z926⟩,⟨(R u29 Z1555 29),Z5570,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6973,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩,⟨⟨Z1154,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1154,Z1154⟩,⟨Z1830,Z5938,Z1830,Z1830⟩,⟨Z2736,Z7215,Z2736,Z2736⟩,Z3739⟩⟩,⟨⟨⟨Z244,(R Z4254 u84 84),Z244,Z244⟩,⟨Z1347,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6386,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2996,Z7553,Z2996,Z2996⟩⟩,⟨⟨Z512,(R (R (R Z4770 u15 15) u72 72) u79 79),Z512,Z512⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5389 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2328 109),Z6620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7803 u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4880 u72 72) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5654,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z7059,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨Z1187,(R (R Z5218 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z6078,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2818,Z7310,Z2818,Z2818⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1211,(R (R Z5238 u15 15) u79 79),Z1211,Z1211⟩,⟨Z1984,Z6136,Z1984,Z1984⟩,⟨Z2856,Z7351,Z2856,Z2856⟩⟩,⟨⟨(R Z299 u72 72),Z4507,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1390,(R (R Z5308 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2209,Z6462,Z2209,Z2209⟩,⟨Z3037,(R (R Z7629 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z671,(R (R Z4795 u72 72) u84 84),Z671,Z671⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6887,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3327⟩,⟨⟨(R u93 Z1077 93),(R (R Z5070 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1734,(R Z5793 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2614 113),Z7119,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4015 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1236,(R (R Z5255 u15 15) u79 79),Z1236,Z1236⟩,⟨Z2039,Z6192,Z2039,Z2039⟩,⟨(R (R Z2892 u118 118) u128 128),Z7491,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z363,Z4595,Z363,Z363⟩,⟨Z1409,(R Z5335 u84 84),Z1409,Z1409⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6516 u118 118),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u44 Z3060 44),Z7674,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4822 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5523,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6948,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩,⟨⟨Z1122,(R Z5171 u103 103),Z1122,Z1122⟩,⟨Z1800,(R Z5828 u103 103),Z1800,Z1800⟩,⟨Z2666,Z7174,Z2666,Z2666⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4219 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1317,(R (R Z5276 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2068,Z6264,Z2068,Z2068⟩,⟨Z2976,(R (R Z7521 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z475 12),Z4723,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1427 12),(R Z5368 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2315 109),Z6572,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7708,Z3105,Z3105⟩⟩,⟨⟨(R Z931 u84 84),(R Z4855 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1568 29),Z5581,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),(R Z6987 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨Z1167,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1167,Z1167⟩,⟨(R u68 Z1848 68),Z6038,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2754,(R (R Z7237 u64 64) u128 128),Z2754,Z2754⟩,Z3759⟩⟩,⟨⟨⟨Z261,Z4314,Z261,Z261⟩,⟨Z1353,(R (R Z5292 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u44 Z2150 44),Z6408,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3000,Z7562,Z3000,Z3000⟩⟩,⟨⟨Z558,(R (R (R Z4774 u15 15) u72 72) u79 79),Z558,Z558⟩,⟨(R u29 Z1470 29),(R Z5397 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z6656 u118 118),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,(R (R (R Z7811 u64 64) u118 118) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z988,(R Z4886 u72 72),Z988,Z988⟩,⟨(R u80 Z1644 80),(R Z5683 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2575,(R (R Z7067 u64 64) u128 128),Z2575,Z2575⟩,Z3566⟩,⟨⟨Z1195,(R (R Z5222 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1936,Z6086,Z1936,Z1936⟩,⟨Z2831,Z7316,Z2831,Z2831⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1215,(R (R Z5242 u15 15) u79 79),Z1215,Z1215⟩,⟨Z1998,Z6154,Z1998,Z1998⟩,⟨(R Z2864 u64 64),Z7366,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z310,Z4531,Z310,Z310⟩,⟨Z1394,(R (R Z5312 u15 15) u79 79),Z1394,Z1394⟩,⟨(R Z2237 u108 108),(R Z6476 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3043,Z7641,Z3043,Z3043⟩⟩,⟨⟨(R Z695 u16 16),(R Z4799 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z5459,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6893,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3339⟩,⟨⟨Z1095,(R Z5079 u84 84),Z1095,Z1095⟩,⟨Z1750,Z5800,Z1750,Z1750⟩,⟨Z2626,Z7126,Z2626,Z2626⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4035 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5260 u15 15) u79 79) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2045,Z6204,Z2045,Z2045⟩,⟨(R u113 Z2928 113),Z7497,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4623 u103 103),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1413,(R Z5341 u84 84),Z1413,Z1413⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z6532 u64 64) u128 128),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3067,(R (R Z7684 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4826 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5543 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6954 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3454⟩,⟨⟨Z1133,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1133,Z1133⟩,⟨(R Z1817 u103 103),Z5840,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u84 84),Z7202,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3688⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),(R (R Z4234 u15 15) u79 79),(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1333,(R (R Z5280 u15 15) u79 79),Z1333,Z1333⟩,⟨(R (R Z2079 u72 72) u103 103),Z6284,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2986,Z7529,Z2986,Z2986⟩⟩,⟨⟨Z502,(R Z4755 u72 72),Z502,Z502⟩,⟨(R u12 Z1432 12),(R Z5375 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7726 u64 64) u118 118) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,(R Z4864 u72 72),Z936,Z936⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3531⟩,⟨⟨Z1172,(R (R Z5210 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1856,Z6052,Z1856,Z1856⟩,⟨Z2796,Z7257,Z2796,Z2796⟩,Z3764⟩⟩,⟨⟨⟨Z269,Z4336,Z269,Z269⟩,⟨Z1357,(R (R Z5296 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2182,Z6420,Z2182,Z2182⟩,⟨Z3012,Z7572,Z3012,Z3012⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4778 u15 15) u72 72) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5402 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z6668,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3235 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z994,(R Z4901 u72 72),Z994,Z994⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5743,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z7085,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3575⟩,⟨⟨Z1199,(R (R Z5226 u15 15) u79 79),Z1199,Z1199⟩,⟨Z1945,(R (R Z6100 u64 64) u128 128),Z1945,Z1945⟩,⟨(R Z2837 u103 103),Z7321,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24691 ok24691)
