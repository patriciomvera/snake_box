import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 139653010145376) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 1108015258960576620) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930605) (lf 1062946276331290672) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 100067638165556) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1071941932861472780) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 6789077436038792790028) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 118209782210711) (lf 9298239962830412316700) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 891797948437413910) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687688) (lf 891790798524825614) (lf 123159866687688) (lf 123159866687688)) (lf 17114783983)) (node (node (lf 15369347237) (lf 7896107282434980642868) (lf 15369347237) (lf 15369347237)) (node (lf 12819226783) (lf 1130533260654116912) (lf 12819226783) (lf 12819226783)) (node (lf 1843417) (lf 9076897045045469675542) (lf 1843417) (lf 1843417)) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 34637770711055) (lf 738675560167014408) (lf 34637770711055) (lf 34637770711055)) (node (lf 128656552321162) (lf 7969660047360073564168) (lf 128656552321162) (lf 128656552321162)) (node (lf 130307497500845) (lf 9076770962947600744504) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95668115988618) (lf 112163608428616) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702859460773) (lf 1130504671069667342) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 891789699013197836) (lf 134705007206597) (lf 134705007206597)) (lf 139104664461493)) (node (node (lf 1261038683465875464) (lf 123155906297886) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564843) (lf 828752501791981604) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 738671709728833556) (lf 2056403) (lf 2056403)) (lf 139654889996480)) (node (node (lf 15503581351) (lf 105565330604086) (lf 15503581351) (lf 15503581351)) (node (lf 1581233) (lf 1071957876786708536) (lf 1581233) (lf 1581233)) (node (lf 7047258149) (lf 9076590807967389319204) (lf 7047258149) (lf 7047258149)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 1062934733338279944) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062962225558880396) (lf 7305739390291907379208) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 1062957271447568452) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 139654083887216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 738675560972320788) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 6789077437138304417806) (lf 119311441748167) (lf 119311441748167)) (lf 140204310421719)) (node (node (lf 12684861589) (lf 8855355984270085161004) (lf 12684861589) (lf 12684861589)) (node (lf 4094074909) (lf 1107975678689460260) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 9076897043945958047764) (lf 15101305037) (lf 15101305037)) (lf 3227913)) (node (node (lf 101166211170440) (lf 9371900858127027437632) (lf 101166211170440) (lf 101166211170440)) (node (lf 1026932878649892996) (lf 1130537660042870852) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986815079) (lf 8781541981979301953572) (lf 7986815079) (lf 7986815079)) (lf 3342663))) (node (node (node (lf 9597722763) (lf 105564659515436) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849709) (lf 747682759690207244) (lf 132503030849709) (lf 132503030849709)) (node (lf 794697) (lf 1098953083654569992) (lf 794697) (lf 794697)) (node (lf 62129856946225) (lf 1108004263508639832) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 1062934734143586324) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 7231916388498450808846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007731)) (node (node (lf 12953313437) (lf 9371846805035894243374) (lf 12953313437) (lf 12953313437)) (node (lf 4362592303) (lf 1130534359494672422) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 9076590800270807924758) (lf 6376054815) (lf 6376054815)) (lf 3440927)) (node (node (lf 26941055082509) (lf 9372081006510169096264) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 1130533263338471512) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 7305739412282139934768) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457)))) (node (node (node (node (lf 1161938600137375748) (lf 3424627) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8707709976289488486564) (lf 137998641618964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502109321) (lf 1108016360619688046) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 7969876246530466807864) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 774704907278172292) (lf 139650057355316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 1130538755796418572) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 6789140486433576091660) (lf 64327403610133) (lf 64327403610133)) (lf 16577880243)) (node (node (lf 117659959279767) (lf 94568603549726) (lf 117659959279767) (lf 117659959279767)) (node (lf 12953526455) (lf 137998776467478) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 1071934784022577166) (lf 778323) (lf 778323)) (lf 9408965512754617893054)) (node (node (lf 99517413499013) (lf 112162266251316) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1130537658700693552) (lf 1581121) (lf 1581121)) (node (lf 1594336947366314084) (lf 7305658340891777351716) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 97318524477583) (lf 792718755695558664) (lf 97318524477583) (lf 97318524477583)) (node (lf 5167947789) (lf 7305586267904576503816) (lf 5167947789) (lf 5167947789)) (node (lf 8855504637150434525356) (lf 1107986671322595384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988618) (lf 138551887888456) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759972) (lf 1130512367651176462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 8707836057283482812428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513980596)) (node (node (lf 237595) (lf 7527055302971760164908) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 891802896575283236) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 9002758786880050085908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075)) (node (node (lf 11879637157) (lf 9371846809433940754486) (lf 11879637157) (lf 11879637157)) (node (lf 11953940561512800755716) (lf 1130538758749208632) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852564549) (lf 828752498369429540) (lf 7852564549) (lf 7852564549)) (lf 3522881))) (node (node (node (lf 2617368583) (lf 1277980) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 1098963530357309448) (lf 1450033) (lf 1450033)) (node (lf 614471) (lf 7305793433487435923464) (lf 614471) (lf 614471)) (node (lf 140203907735727) (lf 972886378143219782) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190509587) (lf 7379409283991684235292) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104703966975552176150) (lf 792718756500865044) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 6493992582353198022670) (lf 135804250415303) (lf 135804250415303)) (lf 140204310323383)) (node (node (lf 121506572181645) (lf 138550008840236) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 1130504672680280102) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 7231862349700968775702) (lf 16980353237) (lf 16980353237)) (lf 3195149)) (node (node (lf 3154485291) (lf 7822338331533634011208) (lf 3154485291) (lf 3154485291)) (node (lf 5839069255) (lf 108862053875782) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 8707836070477622345764) (lf 7986798663) (lf 7986798663)) (lf 3375445))) (node (node (node (lf 13624270987) (lf 117659287601196) (lf 13624270987) (lf 13624270987)) (node (lf 12953460909) (lf 828747552983023628) (lf 12953460909) (lf 12953460909)) (node (lf 7583932489) (lf 6493893502061884063756) (lf 7583932489) (lf 7583932489)) (node (lf 7584194665) (lf 1071986461069115496) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087049461892) (lf 9298023790048298139676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322647) (lf 1130537656821645332) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 8781442890692871716878) (lf 5973401685) (lf 5973401685)) (lf 2056427)) (node (node (lf 12886196380) (lf 139649654702126) (lf 12886196380) (lf 12886196380)) (node (lf 4228309023) (lf 1130538757541249062) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 828744801788035094) (lf 15101321431) (lf 15101321431)) (lf 3195173)) (node (node (lf 59926403915789) (lf 138552156323916) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 1130538760896692312) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 9002839867066505691184) (lf 7449976939) (lf 7449976939)) (lf 3514795)))) (node (node (node (node (lf 9799024772) (lf 3162487) (lf 9799024772) (lf 9799024772)) (node (lf 8707709976289488437388) (lf 698134917183275016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972888033719779464) (lf 5460866824533992112136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307900154029) (lf 7969885253729721565240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980775231620) (lf 138550679928886) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 738668406630473742) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 7305703363693911605260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329415221)) (node (node (lf 5972877333) (lf 98966650126366) (lf 5972877333) (lf 5972877333)) (node (lf 516147) (lf 1130534358420930582) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 6789077440436839301140) (lf 1810635) (lf 1810635)) (lf 17114734817)) (node (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 1130511270958104632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 6789194542823244169252) (lf 1925351) (lf 1925351)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 882790748243132424) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 6789140484234552836104) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 9076870042139403075640) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 1736788) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 137998239596558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 6493920524759159963662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135041811574325428)) (node (node (lf 1302683) (lf 9297969755648862617644) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 90170356203556) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 792714905257377812) (lf 6510321693) (lf 6510321693)) (lf 3326211)) (node (node (lf 11879637129) (lf 9372026953419035902006) (lf 11879637129) (lf 11879637129)) (node (lf 125907840344261) (lf 1130522266879852612) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 7969876235535350530084) (lf 15906676933) (lf 15906676933)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 698136016963354636) (lf 62126769446957) (lf 62126769446957)) (node (lf 909327) (lf 7969885227341442498568) (lf 909327) (lf 909327)) (node (lf 9372026984762366017710) (lf 9076770970644182138950) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5704687637) (lf 7895981168451274506268) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 882790749048438804) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 7969732108252646506510) (lf 118211661586583) (lf 118211661586583)) (lf 1144050111280365750)) (node (node (lf 10551960982613777399830) (lf 7379517380278345973806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 1130512369261789222) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 6494001593950499291158) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 11611234443) (lf 117661166649416) (lf 11611234443) (lf 11611234443)) (node (lf 14362935495) (lf 1071965573368102982) (lf 14362935495) (lf 14362935495)) (node (lf 16040911047) (lf 9076861023945032040484) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 24740957888523) (lf 98967723868206) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 891797947766325260) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 6051198665889813790732) (lf 7718232147) (lf 7718232147)) (lf 16175194349)) (node (node (lf 3691241495) (lf 112160655638556) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 747682760361295894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 7969822180245194080270) (lf 6510288969) (lf 6510288969)) (lf 114852565098911132447113276)) (node (node (lf 15033958556) (lf 8855256909476329340980) (lf 15033958556) (lf 15033958556)) (node (lf 8523341855) (lf 1130511270421233712) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 891795196571336726) (lf 14967038111) (lf 14967038111)) (lf 3326245)) (node (node (lf 95119232770189) (lf 131955623329876) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 138005084799080) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 891809490222497840) (lf 15906726059) (lf 15906726059)) (lf 3178857)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 698139315229851656) (lf 61026184060967) (lf 61026184060967)) (node (lf 630859) (lf 8707493781512778776584) (lf 630859) (lf 630859)) (node (lf 139104396091565) (lf 972878681561825336) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154239499) (lf 116561118134336) (lf 3154239499) (lf 3154239499)) (node (lf 101716973625493) (lf 1130494775464869902) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 828739304229896204) (lf 121510599237781) (lf 121510599237781)) (lf 139104664576213)) (node (node (lf 3825377289) (lf 105563719991326) (lf 3825377289) (lf 3825377289)) (node (lf 1548459) (lf 747687708499165220) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 6789140490831622602772) (lf 1827019) (lf 1827019)) (lf 16980517057)) (node (node (lf 1324114368627269638) (lf 139650057355316) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1581247) (lf 101165472481336) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 792723701350400036) (lf 1876069) (lf 1876069)) (lf 3277113))) (node (node (node (lf 13221666949) (lf 94568469331996) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 972862740790706184) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 8707610875103090622472) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 9076689904751377694788) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 1753174) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1130537656418992142) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 8781316789903305113614) (lf 48934106488855) (lf 48934106488855)) (lf 13798732086116386390102)) (node (node (lf 10478020865789331144716) (lf 7527172396562072010796) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 1071946881670430756) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 9002983966861419020308) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 12416491657) (lf 9371846814931498893376) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 1130533261996294212) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 9002893903664964468772) (lf 15369543845) (lf 15369543845)) (lf 3162439))) (node (node (node (lf 13422895236) (lf 1294366) (lf 13422895236) (lf 13422895236)) (node (lf 1369155863667154990) (lf 698140415009931276) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12322920488879004368910) (lf 8707836055084459556872) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144045712696983726) (lf 9076897071433748742214) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 95667980976156) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 972862741596012564) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 9002749776382260445198) (lf 135804116066455) (lf 135804116066455)) (lf 9372058511608756486326)) (node (node (lf 14966579351) (lf 105564793733166) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 137999850209318) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 7231916392896497319958) (lf 8523620447) (lf 8523620447)) (lf 3473693)) (node (node (lf 15771984011) (lf 9298239987019668127816) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 1130538759688732742) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8781541983078813581350) (lf 15503777959) (lf 15503777959)) (lf 3440987))) (node (node (node (lf 9887797121270128132100) (lf 112161863598126) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 85221547245580) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 666609717644263436) (lf 16309215443) (lf 16309215443)) (lf 132507124990128)) (node (node (lf 47832446984211) (lf 9371900838335818137628) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515577) (lf 828747553654112278) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 882783599270068238) (lf 123709622509769) (lf 123709622509769)) (lf 69826975227967)) (node (node (lf 1315106069726666756) (lf 7822284277342989189172) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17114341567) (lf 1130522265537675312) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 1062931982680129558) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309863)) (node (node (lf 130304007577765) (lf 139652204838996) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 1099008061853302892) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 972874283515314224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 139654083887216) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 1130538762238869612) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 1071953475720249392) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093893) (lf 112162266251316) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 1130534357749841932) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 7969669056758351577100) (lf 46734814781461) (lf 46734814781461)) (lf 16443662547)) (node (node (lf 100066162565266) (lf 138548935098396) (lf 100066162565266) (lf 100066162565266)) (node (lf 1405158271937331252) (lf 1130512368188047382) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123159866671304) (lf 8781541969884674048014) (lf 123159866671304) (lf 123159866671304)) (lf 17114783935)) (node (node (lf 12148056197) (lf 8855337974269622157364) (lf 12148056197) (lf 12148056197)) (node (lf 17114325167) (lf 1071953478740197424) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 6494001601647080685604) (lf 843877) (lf 843877)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 1130493675550572552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 6124994647185017716744) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1062950674377801784) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10604372106) (lf 123158724870216) (lf 10604372106) (lf 10604372106)) (node (lf 134702859460757) (lf 882790748645785614) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 8707754992490189996044) (lf 121510330671253) (lf 121510330671253)) (lf 139104664330421)) (node (node (lf 1261056277933637652) (lf 138549069316126) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564827) (lf 1130504672546062372) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 9076536755975767752724) (lf 1728667) (lf 1728667)) (lf 139654084690112)) (node (node (lf 15503646887) (lf 9371810780636921724982) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 1130534360702631992) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 7231952429390097743908) (lf 7852630117) (lf 7852630117)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 1130533257969762312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097464460) (lf 7969822176946659196936) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332567834670) (lf 1098986069003403332) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220629) (lf 2064508) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1130493676355878932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 7969669057857863204878) (lf 119311441748119) (lf 119311441748119)) (lf 140204310421687)) (node (node (lf 14832345237) (lf 112161729380396) (lf 14832345237) (lf 14832345237)) (node (lf 8389107765) (lf 1130538757407031332) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 6125057705276382412822) (lf 16980386013) (lf 16980386013)) (lf 3293449)) (node (node (lf 101166882275464) (lf 138551351017536) (lf 101166882275464) (lf 101166882275464)) (node (lf 1026937276696404100) (lf 1107993270875504708) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274567) (lf 9002902910864219226148) (lf 7047274567) (lf 7047274567)) (lf 3457359))) (node (node (node (lf 11476770955) (lf 109962706092076) (lf 11476770955) (lf 11476770955)) (node (lf 12953460911) (lf 1130494775330652172) (lf 12953460911) (lf 12953460911)) (node (lf 925769) (lf 9003074032256896827400) (lf 925769) (lf 925769)) (node (lf 7584211049) (lf 8781713147352444665944) (lf 7584211049) (lf 7584211049))) (node (node (lf 810733704834072708) (lf 9297978754052024352796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 1130533258775068692) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 7305703364793423233038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072827)) (node (node (lf 15100797085) (lf 117659421818926) (lf 15100797085) (lf 15100797085)) (node (lf 4362592287) (lf 1098969578946330662) (lf 4362592287) (lf 4362592287)) (node (lf 1040479) (lf 7231952421693516349462) (lf 1040479) (lf 1040479)) (lf 3473695)) (node (node (lf 59926672416805) (lf 116561923440716) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973286983) (lf 1071975468972752984) (lf 5973286983) (lf 5973286983)) (node (lf 1621353597059760200) (lf 7969822198936891752496) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 96767426125872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118760746303684) (lf 1130538762373087342) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507057873069) (lf 882806689014251576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918820095354028164) (lf 109963377180726) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 698139315632504846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 7305649320498383061004) (lf 51132995510293) (lf 51132995510293)) (lf 16309182643)) (node (node (lf 963870386419851410) (lf 9297933719155262193694) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526453) (lf 1062934734277804054) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 1098956382189453326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114833137)) (node (node (lf 125906229502117) (lf 8265096207105371308084) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 1107982275759226928) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 7969741127546529169444) (lf 1892581) (lf 1892581)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221927) (lf 1130500272620437512) (lf 131403519221927) (lf 131403519221927)) (node (lf 7315496973) (lf 7969669054559328321544) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007368015970476) (lf 8781713129760258621496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 1671244) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 972862741193359374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 9076861010750892507148) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513849524)) (node (node (lf 253979) (lf 7527082324569524437036) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 1130512369127571492) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 6789194534027151147028) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 12416508069) (lf 112162400469046) (lf 12416508069) (lf 12416508069)) (node (lf 11953940565910847266820) (lf 891820488761327684) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852564517) (lf 8707691955289546227748) (lf 7852564517) (lf 7852564517)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 1130537656016338952) (lf 35737416622125) (lf 35737416622125)) (node (lf 778311) (lf 7969876220142187741192) (lf 778311) (lf 778311)) (node (lf 140203773485231) (lf 8707836089169320017990) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3557007381) (lf 6641602571436743295004) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 1130500273425743892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 6789140487533087719438) (lf 119311441649815) (lf 119311441649815)) (lf 140204310192311)) (node (node (lf 8117414155484147122316) (lf 139649520484396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 882796796832153638) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 7305649325995941199894) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 7181017131) (lf 8855355999663247949896) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504451858438) (lf 138001997692998) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798631) (lf 8781623046772594769956) (lf 7986798631) (lf 7986798631)) (lf 3391829))) (node (node (node (lf 13624500363) (lf 1409068) (lf 13624500363) (lf 13624500363)) (node (lf 16174686381) (lf 1130504670935449612) (lf 16174686381) (lf 16174686381)) (node (lf 1513271053890715720) (lf 8781289767206029213708) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 62129722695729) (lf 1108015258624950376) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957683957892) (lf 7527172387765978988572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 1130538756333289492) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 9002803819577788989454) (lf 6510288983) (lf 6510288983)) (lf 14020088513050675347516)) (node (node (lf 15033680028) (lf 7084369478396991160372) (lf 15033680028) (lf 15033680028)) (node (lf 8523341879) (lf 828759098861748272) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 8707691947592964833302) (lf 17114603743) (lf 17114603743)) (lf 3227941)) (node (node (lf 90671650296583557193433100) (lf 117661971955796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 129752774836328) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960491) (lf 7969876242132420296752) (lf 7449960491) (lf 7449960491)) (lf 3162467)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1130480481410842632) (lf 1433647) (lf 1433647)) (node (lf 118760746303624) (lf 5534653800828964536328) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057823949) (lf 891813888269008952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828892453707908) (lf 139650191573046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573461) (lf 738675560569667598) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 7969786150348663422988) (lf 119311307530389) (lf 119311307530389)) (lf 64329148440629)) (node (node (lf 3825393673) (lf 7379517371482252951582) (lf 3825393673) (lf 3825393673)) (node (lf 94905178124558540946620442) (lf 1098963531296833558) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 7969669061156398088212) (lf 2056413) (lf 2056413)) (lf 17114734785)) (node (node (lf 30239724199943) (lf 9298239976024551850036) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047669808) (lf 891813891691561016) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 7231916400593078714404) (lf 1990887) (lf 1990887)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 1130511267736879112) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 7969732104954111623176) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929839) (lf 9076897063737167347768) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 82814444134824463330082835) (lf 138552693194836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 1062934733740933134) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 6789068429939049660430) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023543)) (node (node (lf 1269907) (lf 9371756731943835041836) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 137999715991588) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 7969822183543728963604) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 12416508041) (lf 138550679928886) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 107762542248004) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 882795693897973796) (lf 15906676901) (lf 15906676901)) (lf 3260741))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430828) (lf 1130481581190922252) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449698375) (lf 891787499989942280) (lf 7449698375) (lf 7449698375)) (node (lf 1080995317913796782) (lf 1071965570348154950) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 1130511268542185492) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 738668411193950222) (lf 135804116164759) (lf 135804116164759)) (lf 1144050111280234678)) (node (node (lf 10551960982613777399822) (lf 7896026214343152943150) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 972868789379727398) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 7305658333195195957270) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 15772000427) (lf 9298122893429356281928) (lf 15772000427) (lf 15772000427)) (node (lf 15436677319) (lf 1130534361642156102) (lf 15436677319) (lf 15436677319)) (node (lf 16040911015) (lf 7969786164642314584102) (lf 16040911015) (lf 16040911015)) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 100067235512366) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 1130512367516958732) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 6493920523659648335884) (lf 14430150867) (lf 14430150867)) (lf 132507192107185)) (node (node (lf 5838725143) (lf 8265096193911231774748) (lf 5838725143) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 1130494776001740822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 8781478919489890746382) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 16980549869)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 891809493645049904) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 9002902903167637831702) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 130303739125925) (lf 9298239993616737894484) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899512329) (lf 138005219033192) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 8707755012281399296048) (lf 16040943819) (lf 16040943819)) (lf 3211625)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 1130484879457419272) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 5534689829625983565832) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 8707836081472738623544) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3154370575) (lf 1572928) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 792718756098211854) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 8707691942095406694412) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576181)) (node (node (lf 5972860937) (lf 8265042151815214858270) (lf 5972860937) (lf 5972860937)) (node (lf 1548443) (lf 1130494776941264932) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415)) (lf 16175079617)) (node (node (lf 1324114369164140550) (lf 9372080995515052818484) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953526449) (lf 138001058168888) (lf 12953526449) (lf 12953526449)) (node (lf 7315726437) (lf 8707655926492527198244) (lf 7315726437) (lf 7315726437)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 95667980976156) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 1130522262853320712) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 6789194527430081380360) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735147) (lf 972885278631592004) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013723795) (lf 1835104) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 1107970730014720014) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 6051207674188580175886) (lf 65426915254295) (lf 65426915254295)) (lf 13798732086116386258998)) (node (node (lf 10478164998020038606868) (lf 8855337969871575646252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 1130534359360454692) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1062930883168501780) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 12416589961) (lf 112163071557696) (lf 12416589961) (lf 12416589961)) (node (lf 117111747289221) (lf 1071964473856475204) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 7969885242734605287460) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211591))) (node (node (node (lf 1138699) (lf 139648580960286) (lf 1138699) (lf 1138699)) (node (lf 1369155863667154988) (lf 1130485979237498892) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 630857) (lf 8781623031379431981064) (lf 630857) (lf 630857)) (node (lf 1974385) (lf 1062968266563846232) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 7084360458003596869660) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 1130522263658627092) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 9076536752677232869390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056315)) (node (node (lf 12819095695) (lf 9371810776238875213870) (lf 12819095695) (lf 12819095695)) (node (lf 16980091037) (lf 1062940781927301158) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 7305703369191469744150) (lf 6510338079) (lf 6510338079)) (lf 3490077)) (node (node (lf 1053937981860438154) (lf 9372026963314640552008) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4899528773) (lf 118757658525784) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720617126) (lf 8781623047872106397734) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473755))) (node (node (node (lf 95118293049483) (lf 116559910174766) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 137998105378828) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9002677717688710758412) (lf 14430134419) (lf 14430134419)) (lf 7986913395)) (node (node (lf 100615985488019) (lf 8855401011470265925660) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 1130504671606538262) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 8781532962685419290638) (lf 123709622493385) (lf 123709622493385)) (lf 14093884496544902529118)) (node (node (lf 1315106070263537668) (lf 8855301945472603127860) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12819292335) (lf 96767425970224) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 1107967979624923158) (lf 15101321433) (lf 15101321433)) (lf 3326247)) (node (node (lf 103915728511117) (lf 9372081013107238862932) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 1130537662727225452) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 8707836077074692112432) (lf 1941613) (lf 1941613)) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 139654889193596) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1099009161364930670) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630988) (lf 8781713125362212110384) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112711552835717) (lf 116560312827956) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 1130537656284774412) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 6125057699778824273932) (lf 64327403610181) (lf 64327403610181)) (lf 16443662515)) (node (node (lf 117658348609682) (lf 139648446742556) (lf 117658348609682) (lf 117658348609682)) (node (lf 106115288719541) (lf 1130522263792844822) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 972855591817641998) (lf 761939) (lf 761939)) (lf 17114718431)) (node (node (lf 15369412773) (lf 109963242962996) (lf 15369412773) (lf 15369412773)) (node (lf 17114325151) (lf 1130534360165761072) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 6789149506826970382372) (lf 942181) (lf 942181)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 747682759421771784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710733) (lf 6493929528659879837704) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167116) (lf 1071957873766760504) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11678113930) (lf 131954818023496) (lf 11678113930) (lf 11678113930)) (node (lf 134702322458773) (lf 1130511268139532302) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 8781541968785162420236) (lf 134705007206549) (lf 134705007206549)) (lf 134705544077493)) (node (node (lf 1261056277933621256) (lf 139648580960286) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056383) (lf 882795697320525860) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 7231871355800711905300) (lf 2056395) (lf 2056395)) (lf 138554573062336)) (node (node (lf 127005875364007) (lf 8265042165009354391606) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115726917) (lf 1130537659237564472) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7315693637) (lf 7305739405685070168100) (lf 7315693637) (lf 7315693637)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 1071941932593037320) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 828737105206640648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 1107993268392362052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1946329107) (lf 2080894) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407855654) (lf 747682760227078164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 8781325797102559870990) (lf 122610110881991) (lf 122610110881991)) (lf 135805995245751)) (node (node (lf 12684861581) (lf 116559775957036) (lf 12684861581) (lf 12684861581)) (node (lf 4094009373) (lf 792724804284579878) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 6493992586751244533782) (lf 15101304989) (lf 15101304989)) (lf 3326217)) (node (node (lf 101166882259080) (lf 139650862661696) (lf 101166882259080) (lf 101166882259080)) (node (lf 1026937276964839556) (lf 1130538759554515012) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274535) (lf 9076689887159191650340) (lf 7047274535) (lf 7047274535)) (lf 3244369))) (node (node (node (lf 13624254603) (lf 112161729380396) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 792718755963994124) (lf 16174686383) (lf 16174686383)) (node (lf 925793) (lf 9076861008551869251592) (lf 925793) (lf 925793)) (node (lf 62129856913457) (lf 9076861052532334362712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954848892909928580) (lf 7822284264148849655836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 1071941933398343700) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 7969786151448175050766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089211)) (node (node (lf 15101075615) (lf 123156980039726) (lf 15101075615) (lf 15101075615)) (node (lf 8523358271) (lf 1130537658029604902) (lf 8523358271) (lf 8523358271)) (node (lf 778271) (lf 7305739397988488773654) (lf 778271) (lf 778271)) (lf 3490079)) (node (node (lf 59926672416781) (lf 123158993305676) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028807) (lf 1130534362850115672) (lf 7047028807) (lf 7047028807)) (node (lf 1621357445551800392) (lf 828759095439196208) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 138004682096667) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 972888033719779464) (lf 1108019659154571380) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639757) (lf 8707746009480191049784) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891447050372) (lf 116560447045686) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 1130484879860072462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 7969732107153134878732) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 1543675913) (lf 95668115193886) (lf 1543675913) (lf 1543675913)) (node (lf 105565532897460) (lf 1130533258909286422) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 9076861011850404134926) (lf 1827037) (lf 1827037)) (lf 17114833121)) (node (node (lf 125906229436549) (lf 8855401024664405458996) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 1130538758212337712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 8781397866791225835556) (lf 1925349) (lf 1925349)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 828747552714588168) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 8707538817509052563464) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 9076861034940148318264) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 138552156323916) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1130522263255973902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 5534689832924518449166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1103514964915290292)) (node (node (lf 221203) (lf 8264952087519248678956) (lf 221203) (lf 221203)) (node (lf 1400987) (lf 972867689868099620) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 7231916391796985692180) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 11208532105) (lf 123157516910646) (lf 11208532105) (lf 11208532105)) (node (lf 11953940565911115702276) (lf 1130512371275055172) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6778560549) (lf 9076626836764408348708) (lf 6778560549) (lf 6778560549)) (lf 3178821))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688749) (lf 1107970729612066824) (lf 62125695688749) (lf 62125695688749)) (node (lf 909383) (lf 882780300735184904) (lf 909383) (lf 909383)) (node (lf 140203773452463) (lf 8781623065464292442182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704491029) (lf 7527046286976412385308) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730988573316399126) (lf 828747553519894548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 7231862345302922264590) (lf 135804250415255) (lf 135804250415255)) (lf 135805189939383)) (node (node (lf 1302559) (lf 98967723868206) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1130511269750145062) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 738672809240461334) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 7181033515) (lf 112163608428616) (lf 7181033515) (lf 7181033515)) (node (lf 127008023060679) (lf 1062958374113345606) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1062939679261524004) (lf 6912794663) (lf 6912794663)) (lf 3424597))) (node (node (node (lf 7453250302387237781643) (lf 138550008840236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 882790748511567884) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 9002650696090946486284) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 9076870070726705397868) (lf 7584194609) (lf 7584194609))) (node (node (lf 954862087519248516) (lf 109961632350236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 738675561106538518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 7231952417295469838350) (lf 5973401673) (lf 5973401673)) (lf 14020088513050675216444)) (node (node (lf 123158188507292) (lf 7379517383576880857140) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 1130504673351368752) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 9076626829067826954262) (lf 15101321375) (lf 15101321375)) (lf 3260709)) (node (node (lf 90673421238059478307651596) (lf 9298122900026426048596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 138004547862632) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 882802290967740464) (lf 16040960235) (lf 16040960235)) (lf 3195235)))) (node (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 26941189349415) (lf 698136016694919176) (lf 26941189349415) (lf 26941189349415)) (node (lf 118760746287240) (lf 6789032397843495747592) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507057823917) (lf 8781541992974418231352) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 109964048269376) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 738668412469018638) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 7231952416195958210572) (lf 134704470319301) (lf 134704470319301)) (lf 68727329169461)) (node (node (lf 5972877321) (lf 100066161770526) (lf 5972877321) (lf 5972877321)) (node (lf 1564861) (lf 1130537656955863062) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 6125057704176870785044) (lf 1810587) (lf 1810587)) (lf 17114603713)) (node (node (lf 1324087980348203014) (lf 9372026952319524274228) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1441187618913452080) (lf 1130512370469748792) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 7305703376888051138596) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 891797947497889800) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 8707601867903835865096) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751535) (lf 7969885260326791331908) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 1071941932995690510) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 7969660050658608447502) (lf 1761367) (lf 1761367)) (lf 69826975260727)) (node (node (lf 1269899) (lf 100067101294636) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1062939682415673380) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 9002839851673342902292) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 12416589989) (lf 139650191573046) (lf 12416589989) (lf 12416589989)) (node (lf 125908377215173) (lf 138001863475268) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 8707745998485074772004) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 1188989884648439812) (lf 105563719991326) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11216124835161333678124) (lf 698139315498287116) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6375923727) (lf 8707754990291166740488) (lf 6375923727) (lf 6375923727)) (node (lf 1144046262788374702) (lf 1107994367903989830) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626131) (lf 9297933718055750565916) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 891797948303196180) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 8707601871202370748430) (lf 135804653068487) (lf 135804653068487)) (lf 1112522164304265398)) (node (node (lf 10671546511) (lf 100067235512366) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 1130522264866586662) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 8781397859094644441110) (lf 6510338135) (lf 6510338135)) (lf 3391773)) (node (node (lf 11745452171) (lf 9371909869724328706120) (lf 11745452171) (lf 11745452171)) (node (lf 126458200129735) (lf 1130537660177088582) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781959) (lf 9002839861568947552294) (lf 16577781959) (lf 16577781959)) (lf 3277145))) (node (node (node (lf 9887652997285959254020) (lf 105564793733166) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 972862741059141644) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 6789068428839538032652) (lf 16309199059) (lf 16309199059)) (lf 16175194289)) (node (node (lf 5838921751) (lf 116558702215196) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 792718756635082774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 9002839848374808018958) (lf 123709622509781) (lf 123709622509781)) (lf 9335178535360133824700)) (node (node (lf 1315079681447600132) (lf 9297978767246163886132) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953575599) (lf 1130512369932877872) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621446814) (lf 972859989864153110) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211559)) (node (node (lf 130303739125901) (lf 9372026969911710318676) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 1071986464089030764) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 8781541988576371720240) (lf 16040943787) (lf 16040943787)) (lf 3228009)))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 698140414741495816) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 6493920521460625080328) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 8781623057767711047736) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448981879698046982) (lf 138551351017536) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 1130500273023090702) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 7969876222341210996748) (lf 119311307415701) (lf 119311307415701)) (lf 134706483601589)) (node (node (lf 5973155861) (lf 112160789856286) (lf 5973155861) (lf 5973155861)) (node (lf 2056381) (lf 792723704772952100) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 7305649324896429572116) (lf 1826971) (lf 1826971)) (lf 139654890127584)) (node (node (lf 10847144912193109417990) (lf 7379562420672666271798) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953526449) (lf 1062950677531951160) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 8781442902787499622436) (lf 7852597349) (lf 7852597349)) (lf 3473723))) (node (node (node (lf 7231862348606289805445) (lf 98966515908636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010555477762724118670) (lf 85221278810120) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062970472097464516) (lf 7969786148149640167432) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438324271) (lf 8707836088069808390212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 1130538755930636302) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 6124994650483552600078) (lf 65426780905495) (lf 65426780905495)) (lf 13798700558169410289718)) (node (node (lf 10478164998020038606860) (lf 109962706092076) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 1098968479434702884) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1071938082557460500) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 101166882275492) (lf 9371864829330008408128) (lf 101166882275492) (lf 101166882275492)) (node (lf 1026937276964864197) (lf 1130534361507938372) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892455) (lf 891802893152731172) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 1006739467) (lf 98967589650476) (lf 1006739467) (lf 1006739467)) (node (lf 11879702701) (lf 738675560435449868) (lf 11879702701) (lf 11879702701)) (node (lf 794701) (lf 9002983960264349253640) (lf 794701) (lf 794701)) (node (lf 62129856946281) (lf 1071975465952804952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 8264952078723155656732) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 85222084116500) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 7969741115451901263886) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1024123)) (node (node (lf 14966579343) (lf 7896107279136445759534) (lf 14966579343) (lf 14966579343)) (node (lf 1564735) (lf 1130533259983028262) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 7969786155846221561878) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 138003205652568) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 9076861025044543668262) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539291))) (node (node (node (lf 112710479093899) (lf 1425454) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 1062934733606715404) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 9076464693983683182604) (lf 16309182611) (lf 16309182611)) (lf 7986896947)) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 882790749182656534) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687700) (lf 9002893891570336563214) (lf 123159866687700) (lf 123159866687700)) (lf 14093884496544902398014)) (node (node (lf 12148121765) (lf 105565196386356) (lf 12148121765) (lf 12148121765)) (node (lf 12819292319) (lf 138000521297968) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 8781713111068560949270) (lf 1843423) (lf 1843423)) (lf 3375405)) (node (node (lf 130304812916909) (lf 123159664394326) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286921) (lf 1108015258624950299) (lf 5973286921) (lf 5973286921)) (node (lf 68726792478797) (lf 8781623053369664536624) (lf 68726792478797) (lf 68726792478797)) (lf 3195245))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 6936768500368374268044) (lf 137997836312584) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 1130537662861443182) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 9076861030542101807152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552966797) (lf 1474612) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 1107970729880502284) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 6493992581253686394892) (lf 48933972254741) (lf 48933972254741)) (lf 16577880275)) (node (node (lf 117659959222418) (lf 7527046288075924013086) (lf 117659959222418) (lf 117659959222418)) (node (lf 12416639157) (lf 85222218334230) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 8781623034677966864398) (lf 761883) (lf 761883)) (lf 17114718399)) (node (node (lf 15369281669) (lf 9371846808334429126708) (lf 15369281669) (lf 15369281669)) (node (lf 9371810785588483047582) (lf 1098975076504469552) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942183) (lf 7231871364596804927524) (lf 942183) (lf 942183)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510351) (lf 1130494775062216712) (lf 97318524510351) (lf 97318524510351)) (node (lf 7315497029) (lf 6789077433839769534472) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167084) (lf 1098979471933636664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11678236815) (lf 1638472) (lf 11678236815) (lf 11678236815)) (node (lf 6936804533563976614036) (lf 891797947900542990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 972854492306014220) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980628)) (node (node (lf 1269787) (lf 7379481350381815316524) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 1130511269615927332) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 7969741118750436147220) (lf 1663131) (lf 1663131)) (lf 3162371)) (node (node (lf 126456052433063) (lf 109963377180726) (lf 126456052433063) (lf 126456052433063)) (node (lf 11953868503918762827780) (lf 1107986673805738040) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7315693605) (lf 7969822192339821985828) (lf 7315693605) (lf 7315693605)) (lf 3506497))) (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 1130534357481406472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097415308) (lf 8707691939896383438856) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 9076861041537218084932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704425491) (lf 139654889193596) (lf 5704425491) (lf 5704425491)) (node (lf 93696104730989123407855638) (lf 1130494775867523092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 6125057700878335901710) (lf 122610110881943) (lf 122610110881943)) (lf 140204310323415)) (node (node (lf 14832345229) (lf 9298113870836938735660) (lf 14832345229) (lf 14832345229)) (node (lf 8389107757) (lf 1130500274633703462) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 6789140491931134230550) (lf 14832804045) (lf 14832804045)) (lf 3457291)) (node (node (lf 1400875) (lf 9372081002112122585152) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1130522267014070342) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 972867686445547556) (lf 7449927719) (lf 7449927719)) (lf 3293521))) (node (node (node (lf 11476787339) (lf 116559775957036) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607919) (lf 1130500272888872972) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510190665) (lf 6051171644292049518604) (lf 6510190665) (lf 6510190665)) (node (lf 7584210993) (lf 9076897081329353392216) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087519248530) (lf 105563585773596) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322663) (lf 1130534358286712852) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 792711606722494478) (lf 1777753) (lf 1777753)) (lf 2056435)) (node (node (lf 15101075613) (lf 138550143057966) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 1107976778201088038) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 7969822184643240591382) (lf 8523603999) (lf 8523603999)) (lf 3178789)) (node (node (lf 33538124849165) (lf 131955086458956) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528713) (lf 1130537661385048152) (lf 4899528713) (lf 4899528713)) (node (lf 1621357445551784008) (lf 8707691961886615994416) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 138005084799003) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514207752328) (lf 1130538762775740532) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639725) (lf 9002893914660080746552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828892453707914) (lf 1490998) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740181) (lf 698140415144149006) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 6789194529629104635916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157)) (node (node (lf 3825393685) (lf 9371729702649489375262) (lf 3825393685) (lf 3825393685)) (node (lf 516157) (lf 1071941933532561430) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 6493929535256949604372) (lf 1810643) (lf 1810643)) (lf 17114833089)) (node (node (lf 1026919682631049348) (lf 123157382692916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1441187619047702584) (lf 882806692436803640) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9002758795676143108132) (lf 1990885) (lf 1990885)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 1130504670667014152) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 6493992579054663139336) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 9003083065844430651448) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3422724115) (lf 139651667968076) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 85221681463310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 6051198666989325418510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298262528114529304756)) (node (node (lf 1286299) (lf 98967589650476) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 1130522264732368932) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 7969786154746709934100) (lf 8389402717) (lf 8389402717)) (lf 3293443)) (node (node (lf 12416589991) (lf 131953610063926) (lf 12416589991) (lf 12416589991)) (node (lf 117111747322053) (lf 972885282054144068) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 7305793448880598712356) (lf 16443613413) (lf 16443613413)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 94568603549726) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446959) (lf 1130538755527983112) (lf 62126769446959) (lf 62126769446959)) (node (lf 581647) (lf 8707745983091911983112) (lf 581647) (lf 581647)) (node (lf 1144046262788374758) (lf 9002983994349209714758) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704425477) (lf 7822194192156302082076) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957927) (lf 1130504671472320532) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 7305649321597894688782) (lf 135804116164807) (lf 135804116164807)) (lf 1144050111280365782)) (node (node (lf 10551816850382935736334) (lf 7084369475098456277038) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 891803996086911014) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 9076536757075279380502) (lf 14832738461) (lf 14832738461)) (lf 3522835)) (node (node (lf 11745468587) (lf 116561655005256) (lf 11745468587) (lf 11745468587)) (node (lf 126458200129735) (lf 1130533262130511942) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577847527) (lf 1071946878650482724) (lf 16577847527) (lf 16577847527)) (lf 3359063))) (node (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 1130511268005314572) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 5534689831825006821388) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 9076897092324469669996) (lf 7584161841) (lf 7584161841))) (node (node (lf 1237015) (lf 9371846795140289593372) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1130493676490096662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 7305739393590442262542) (lf 6510288981) (lf 6510288981)) (lf 14020088513050138345532)) (node (node (lf 15033958558) (lf 8264961099116549947444) (lf 15033958558) (lf 15033958558)) (node (lf 8523341871) (lf 882802294390292528) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 7969885235038023893014) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 138004682096744) (lf 5973286981) (lf 5973286981)) (node (lf 15906726091) (lf 7969885249331675054128) (lf 15906726091) (lf 15906726091)) (lf 3342691)))) (node (node (node (node (lf 1409359877) (lf 3342711) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 1130481580922486792) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 7969624018563054534664) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 9076689898154307928120) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25840603750411) (lf 112163071557696) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859493557) (lf 1130493675953225742) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 7969822179145682452492) (lf 117112149942421) (lf 117112149942421)) (lf 13724904574675183108148)) (node (node (lf 5973155863) (lf 7379562407478526738462) (lf 5973155863) (lf 5973155863)) (node (lf 1548467) (lf 1130538756467507222) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 6493992585651732906004) (lf 1827027) (lf 1827027)) (lf 16980517089)) (node (node (lf 1324114369164197927) (lf 138550545711156) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12953575601) (lf 1130522266074546232) (lf 12953575601) (lf 12953575601)) (node (lf 133056612319460) (lf 7969786163542802956324) (lf 133056612319460) (lf 133056612319460)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 1130512367248523272) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 7305658325498614562824) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 891820485338775620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1130534357884059662) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 666610817155891214) (lf 65426915254343) (lf 65426915254343)) (lf 69826975031351)) (node (node (lf 1286173) (lf 9298023798844391161900) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 1130533259848810532) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 882786897804951572) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 11879620745) (lf 109964048269376) (lf 11879620745) (lf 11879620745)) (node (lf 125907571875973) (lf 1062957274601717828) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 8781532974780047196196) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 13490004101) (lf 131951999451166) (lf 13490004101) (lf 13490004101)) (node (lf 1369155862660497452) (lf 1130484879725854732) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7449665551) (lf 972852293282758664) (lf 7449665551) (lf 7449665551)) (node (lf 1144046262788341934) (lf 9076861042636729712710) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108525670547) (lf 7822203199355556839452) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 1130512368053829652) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 8781388847497343172622) (lf 122609976533143) (lf 122609976533143)) (lf 1144050110474928310)) (node (node (lf 12819095703) (lf 9371765740242601426990) (lf 12819095703) (lf 12819095703)) (node (lf 12684992669) (lf 91269867831334) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 6789194535126662774806) (lf 794719) (lf 794719)) (lf 3440925)) (node (node (lf 15772016811) (lf 9371954905720602493000) (lf 15772016811) (lf 15772016811)) (node (lf 15436792007) (lf 1107994370387132486) (lf 15436792007) (lf 15436792007)) (node (lf 16577781927) (lf 9076626837863919976486) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 9887797112474035109892) (lf 109962840309806) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 1130522263121756172) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 7969660049559096819724) (lf 14295916691) (lf 14295916691)) (lf 16175177905)) (node (node (lf 30238650327059) (lf 9298113862040845713436) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 1130500273559961622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 7305793436785970806798) (lf 119311441764553) (lf 119311441764553)) (lf 2089087)) (node (node (lf 1315106070263595045) (lf 9371765743541136310324) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12953575583) (lf 972874286937866288) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 9002983967960930648086) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 97318390243469) (lf 138552693194836) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 1130534364192292972) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 9076689893756261417008) (lf 15772246187) (lf 15772246187)) (lf 3260777)))) (node (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 1130485978969063432) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772246155) (lf 6789068426640514777096) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 9002983986652628320312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 139650862661696) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 828747553117241358) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 882782499758440460) (lf 134704738771093) (lf 134704738771093)) (lf 139104664461525)) (node (node (lf 5973155849) (lf 116558836432926) (lf 5973155849) (lf 5973155849)) (node (lf 1564851) (lf 1130500274499485732) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 7969732111551181389844) (lf 1728715) (lf 1728715)) (lf 139654890127552)) (node (node (lf 12282355879) (lf 8855301946572114755638) (lf 12282355879) (lf 12282355879)) (node (lf 1581241) (lf 1130533261190987832) (lf 1581241) (lf 1581241)) (node (lf 7047258181) (lf 9002803831672416895012) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 137997836943368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990904631520952460) (lf 7231952413996934955016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960495) (lf 9002983993249698086980) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161436819) (lf 1966192) (lf 14161436819) (lf 14161436819)) (node (lf 65425170161703) (lf 698140415546802196) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 6493929531958414721038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13798732086115580952630)) (node (node (lf 10537312397) (lf 9371846803936382615596) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 1130537657895387172) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 9076861015148939018260) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 96768164659336) (lf 116561118134336) (lf 96768164659336) (lf 96768164659336)) (node (lf 954875284611965060) (lf 1098986071620747332) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449944167) (lf 8707755005684329529380) (lf 7449944167) (lf 7449944167)) (lf 3293511))) (node (node (node (lf 80396297311661228071944203) (lf 100067101294636) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 106114751783085) (lf 1130493675819008012) (lf 106114751783085) (lf 106114751783085)) (node (lf 925773) (lf 1062924286098735112) (lf 925773) (lf 925773)) (node (lf 7584211053) (lf 1098997064119681112) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136348821) (lf 7379517370382741323804) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 137998642249748) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 8781397854696597929998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1040507)) (node (node (lf 8191210140077751713934) (lf 109962840309806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 1071947981182058534) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 8781442895090918227990) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 24741897609229) (lf 139651399532616) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 1062968269717995608) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800420) (lf 7231952435987167510576) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3318163))) (node (node (node (lf 112711552835723) (lf 139649654702126) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177462849682) (lf 1130533258238197772) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1089988771796639890) (lf 6493929530858903093260) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 111830139851395719213236274)) (node (node (lf 118209782145171) (lf 131951865233436) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 1130511268676403222) (lf 4362543159) (lf 4362543159)) (node (lf 119311374647496) (lf 7969885230639977381902) (lf 119311374647496) (lf 119311374647496)) (lf 14093884496544365527102)) (node (node (lf 11611185285) (lf 7527172400960118521908) (lf 11611185285) (lf 11611185285)) (node (lf 17114325175) (lf 1062946279485440048) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 9076861016248450646038) (lf 1843421) (lf 1843421)) (lf 3391789)) (node (node (lf 130304007577741) (lf 138553498501216) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028745) (lf 1108015261108060268) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 9076770958549554233392) (lf 68726792478765) (lf 68726792478765)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p32483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb640e87ed0b11204640d8810a00f129c14e86aca00b018405241ef806204fc03181ef0111400e1d0816ea003010c7bac5cb1ee93ffe00d83aa9ffb17b43294ffb896a3fe615981069fef1a0437986a69ed3075c19946bf9ed21eba35dc6bf0b0e1aea7fac01b1f993fce2e582c103353fc62e6819a9fdf085c0cc4fed8e0217347c186d30b2a12d432883cb04263fae3df8fdf03313fa609f8fe78062024a7f2c5c9096e0f2a3fdc7fb0ef507ee0fd81ef06653f8e2c085009fc303d41e54fdf8fbe1de27eec5cf0e023e0c2ca86509fb707fc21c808c9fb3166c2f14fd78b9e1b647eac5950cb1131e26384c30a513f4e7a887f09fa308640cc4fcf8c4e16543534fcd8b5212141d54fcb82aa0422271c8bf0c6a2312270c4e10a2e138a7e4c47309bd3f1e34085b50b2d3f1624383aa9eb316d424d8f589f8700c409f8f7e9f830b047dc47fb8f3e1fec2ef4fbf8b9212f41e5474382b23e8217ac7df0e850bce179831f05e93e460148f909f7b0ae40cd8f610bc93eee00681029f731714026819a8563060c07082ad85620c5c15646b189920f3a355c0b501c518be358858f0d5518ae317858d0c553ede2a084468f03201c3c04fb58b86178a7d9c5b9031d3ec617582dd03793ebe24b85289f5b01840444fab8d021aa27d4c6810b6a1aa27d3c37d0702069a7d2c5b9031e035406f801100fa0f127d1c37b05d93e8605a81049f3f16c421c862e9d13089436f8e889f3b1e7c3fd4f9b8526038a7ccc01f03d205e27cbc0b501d13e5606f82aa9f2701840504f9180c202327c7c0b51f1b01840084f8b8dca1b8c39046d78d021ab2369c6d30b261b5a7c4c5d7034d03b61ba80ec9f0f02940e88061041d3e1629f8541078920c6418879590321e527c1c5cf0e021b427c0c6d10d9e0bac26e4f7f80c2022a7bec135025e022a7bdc4750d19202e40e880a9ef301840514f7783a200427bac2b903353dce02883ca901b20144064f7184e60cca7b7c03901c93db62e985969ed71ea439e47058e0a19523b4c0550ed23da640e873e9ecf1fd43c5c8130f153d962f08f6383323d863d487f08f8f1f7c3e3478790361e1a7afc81b0e793d761ff83e5146d3d6e5d2828315d11f3640c87cc9eb3102401783c29eaf165c37386870a513d561b0838c9ea70cf43754f5190361ee27a7c5150a4e10fa375c6dd0dd53d263738f489e9b167c1f883a89e971d2c3b54f498d0614a27a3c2830b42008c0bd4f458b3e0fd42f14f43839e019c0504093816a0392047c08f0016024a79bcf370af13d062a383af087d3cfe095836901e2054279ec12b06da026c0a94f3b8d3e1a642cb4f39868e180c3774f3787221cd63f387e90f4d03b60e7825f0485039e25f87350ec1001e073800d01d9000e00380030e5b10a403b472b80121cb43954f358be61082799c82b0fc11d4640c87509e63136476b4f2f87061c22796c6651e5716fc2f24f298b4205e2250ced30bb2029c08083d6892b125425085289e4f019c11780a09e4b05540828f23801e028a790c16f0a8a05a277bc0011ded3c7e13d83329e3b09cc1774f1782aa3c5c0504f1b807203a278cc4a701d13c5e00781049e2b206c3f84ef1825e3bc2789c0b5020d1c2637287088f3320143cc4f1180760042787c4730a51200e40d8802956b2adc55a85289e1b3c0c3f94f0b8b7200ec1e047b58fbe1ed2784c15502063c1e00780a09e0b05841374f03903a1da2780c155014d3bfe34086d49dfb0a041864efb816e0cca77cc0b51d1700dc15280e88ee3055474547338e661dc2036c13500d93bde2cf85e31deb3aec1d547d5900a1f52779c06901453bc6294831d02953bbe2e885d9047d3b7e0bf80108ebf3b7c3af4eed8c62090a3b1c7370ec53a2e051800f02051f0e74587c29dd717b43274ee98dca069c2e985d70e113b9e2ec83d29dcb02ec0814ee3816a040a770c1cf04ba090a76fc82d0fc13b7606e80d700213b6e0e782429db3151c2554ed78baa0f5a76ac5d907ad3b4e2ec81a69da311cc258474b90261d2a3ffc8130ffd3b3e34086a69d9b150421f4ecb903a1eba3e7c82d0f9d3b263aa87e28e6f1cdc3e1477f90461dfa3e9c7e90fa51cd639a87d09d8f1f4c3f487969d8b1ed43ef876e9d8715342224ec1869a3a9275fc0011d7b167c1d485e31d771ebc40e87f29d7304c409a80a29d6f1e4c40c88249d6b073c11f4eb3839e18840c082089d63162c3684eaf8b2616543274ead8b1616343274eab8e72209a754c5cf0da13a9e17b8327048d3a960e7820c9cf31b7c31a8e789d4710742944ea18dc60d6431186f49d1f1b747474e9f9d220e3a74ec7a30eab208c3aa4e9b82fa0d4410347918f46208c3c84e9981861a3c2564e9784e63a560e7835106653a4e094853d02753a4641087a29d1f14f43764e8d8b6a0f0a3d4c81b0ee5195e3ad83928cab19542c886568e771cec3d447eb8dbe158c37f47298e521fac2c44e899d121bfa745c80710653a264198783900e1e0a743c0b500213a1623984ac9043208c4104e7f8dbe39fa741c7a11d0320b43af4e7f8aca04ac31a83710dfe054c73ec8350ecb1fa43b2482b905a20aa73dc351041139e61b285630dfe39de1c8875b905620b43d047398e721d6a1cac86b00e622aa1c9c395061e0e4a73ac41b087939ce232845d13cd39c617f835f0725) (ReplayFast.packedGroup 6 0x42e42278daf0042432a252c3d9003a015c20484a4990b113c64544a5894a1d0e2278d88894b01242278b291656404c05a8743020e0acc10885990b3a166c6e18dbf094e12941e2842f20ed31c62278da4803b113c6de4003837642841ec8407080a432400180b5020e0acc00e80c588a20f5c2e88dce803b00748688c84803b167c8128ecb0fe6178c2de83d68007000c63890cc8007362c68f8c8d1b8e012400e805d204a1eb43d880090e9603140014c71823a34546388d210b8a3af2868c049219f167c10850cd9b0a34666d485c51a31432e81287ad0f5200240cd80ab1ff1432622883d70ba236da863c577084611aa862c0d90181430e2ce85e2a04b008481250c18b520eaa7efc19b1fbe0f2a85fc49d0785352e2278d4aa17b365c25d8da0a1770c5417b50b98b8a17346de50b7822e36ea6d3cfd30bcd34666d18d191b521ebc6d34d4f84ea03026a6c4871de93526255851f087d351e3ce87b09a8735346a38d491a9e350c2cf8049101139e61288e78a16b1fc42f3c5e70b061792859c451089e3702746c4a71d1942c62b9815ea15f107403650ad96522cac2944ea786f63a9a855c32705ed42a621483a8a14f058c42150a180b200bc85088a6a14b3aec83e50a39ec241f2850c3d11b6736cc6de83f11b5d15ee2bd8528a13f01942188f349deb41f42cf80251de9422e1598f12a0cf0124833507f8b8a066283ec59f0bc141e633786671b9d40f67ef8ff0a05f1a04838502588523d3280cc11d195d404e6dd811d1a3936ce1f283db1b653fb62d883c09b9b19bc3368dcc9fd73e0466784511b813ef610b8fea9f373abc8384ebd8852008475e4f81889e113466b4f639b2a19bc6de4f398bb20f3a759c5cf1fd920b62eb8f80903b17147de481b8062422a40cc5c520fd20562cd9012902717147b148098b8a41f2403c3e920c5201601f90668fdf198481247e980863fba3f3c04d205d1f7e02890188fbb014481e47db816e3e6a3ecc6dd1e7104ee094813a829f04ac0a741538256054a378c6dd0de104f6094813c827304a409c41518256054237ec6df0df91bee36f86fa8faf097475946ed8dba1bb2377c6dd0ddd1bfe36f86fe8f570fd483c40b38f5602ca3aec7ab0eb91e7e3f487e68e631e7c39847458f3e1d12397c7df0e5d1efe3ef87be80bf201c02f467f903219fa3c9c8190f251c9e41687268f8b201440a479d90261f123a4c81d0e91002640d80088cff202433f45898fde1622285c7dd0a151d3e3ec850a8e8f1f6c28547278fae142a189c79d062502ce3a780b280bf1d1c02f40098e4e0022397c72f00111cc639880089f9f1bcc2d78fcea13b1654313509b8ba20f3a7f8c0511fe10b9e1f582e69ef71b9c7bd4f998b4e3e6279ec5651e79030609980c08d1b1b9c346414b825e052a2fcc6e90bf1057e098815e8deb1b8c37a4e8f86923a3a1eac5d507a93a862a68ea0a133012c0288cc6a12f0c9c19082eea12b04040cf80a6a12711cc26d5091880e208a252c143094a024a83dc67b0d2d1ebe1fa87ae8423171483d819a8417082c18c8210a11f10141e9508d8cba177283cc02520f1422e09f80e3001e022280ac5d107a53fee2e0907b1f811ac620386b085d30ba40ab81029e2b170c7fd8f151f693f862d890148f73170c7da87738fe2206c3b987b91fc2066a74bc37b1d2d421605a9084a1130a04074477b8f3e1dea843c7010da53fee3b987b903363fec1e5508585d6041a841c41d08853d8e79682191ec5420600580a4a0e3173c838507f843219947b246b98b0a1ae23d7c0251e8a3aec83c4483804a1dd43bd881d0f3e1ebc3e084828fa300943f987f1103a206c3d787b909070ea41d583cb0916120c2ae84190a161f4425f507d9eea41ee7b085e29fc710541e9482389963f8a358c5d50d611f2e41187caa0f3167c7e24eff8bae0b6c77f50779e9214a483ac0bd08fd3e7e0ff8f9e9f5f0e840b844a389463eba839c5c5205941c638086cea0df0bac7c44ff78b5e3fda836c13f01c541ae25c83ca89ff127427f47d18fa220643ec506988060f4a833c5c51fdd41962cf85bf0cca1782803c6810b6a401a831c59d1f6941862f6905f8e02193a7afc5ef0a511d367af874ca0bb3aec7da50398bda40e27cec7451f3a178282dcf9d0e89404e33585e089ab135480950598ef616243cf87ee8927124c29443d589b20f5282bc547095941561ec83d2a0a70e240b447fd903a1ff2828c81b0e9940960f285a5085a4092827c78704ad4136054821304ad412e1ec8058a093075411e480f8ef61a5c3cf880ea08f05540825045805e01623cdc82d0f360c4a821c351055d410634086cea07f1654329503d856e3fc281dc02b00b140e63798624902f1af440b877a8967127c28144af895e143c259502780a2409a81bc58d0ca540d628f851909b51e1e3c38772a0670c6411e503180520162817c583205b0adc0cd5015806a4052815c30b02d140a624f86ac851f0a541478332a04f3f947ef8f74a04b17a43035023853a001a810c13f0115407e25a86d2a03b04fc0b4501b82aa028a80cc2c11f7e3fc47efcfdf0f7d405e0aa8f78a02b10e41e04437886e10c42945013899e14a2808c2130149403e09f8031011540360cf86d285cf01147f242e185c20b9c199500b8bda1bcc313500982aa3e8240bc79f102d)) (q (ReplayFast.packedGroup 6 0x22de3f985e68b0f32ec1ec81b30362015c6698ccb1992045c3378cd10bce10243f987f5199a3b2c3ce859f204a319c45b810f195e04fc072800f2042108c2c3846a902702ac6388ccf000642841ec81b30362015c6698cc90cde179c3f987f51d961e2c4098cd1081233342cf902518ce3e0445b8fe9195e00947a68423084e335466b8213033e095c08381dd001e023266bc5d30ce23ff2409cccf19ae204c66d4cd79996421480c41f583ea17c454848698cde179a055c44f0155204e25b88b8860719bc3318d9c83ff09cc15340ab800606cc85080ab09ce204c0ff840700060f6468a85d3036236547b185e70fe63b2c8128c8b00520f642f387f31d961fd43c58da50b3e22dc18182b3034e084c3ccc2ff04b10c0e1ec85e70fe63b2c8128c8b0fee1e643fa879d10d2347409f800701ca0a04007830320420e246a548b787b2120427d83a508ba22ea434c3d90b02179c3f98ecb0b3e00941d5848109f902ae00181b319ae000c85083d9015634542e983d71b7a102c7b185e70fea1e2c3ce85d307ae365401783d9116e084c12b825903ba0e246a18869027e023c6a5d0c702e121a60ee8d95191621a40f2846b1b7e108c2d885ed0ce218a26a1d0131b4922de2e983d71b4a069c80988b7027e348c23584232042023c00780e301ca09cc1a884a70551348e27588b8916f322c434846b084610ac6df85b10bda0f1432c8597094e1b0c13d8f7a90d3322c6ca88b70ce236fc10581e509d621a268dc1d70b2d346675d85e6916f13ac45b4d159daa42ca66bc1b10005331e25383c4990b16443124c719daa000a54ac5f51523018c0ed48139b7a101c6e345dd9d7617723dccd450f67045c6c847478aee05ba3a1c4a901d1161e2bb84fc815702ac6dd448b884e3d320ffc48b080e07fa245cdbb080a36c2241c37f0665112e2bb816a88930ebc07242a38ba20f5a10ac04d20e502ae22883d70ba2372a001c0030155031629f84aa8157334c2278dbd018a334a00ec53f0a51000e00190a1015600720ffc4091b5d02ae1ec80ab0b0e331c6648ccf009a171433785e70fe23d440ff87b881570f6420384050156331c6648ccd009a204c2cf8cd71ff608442418cda8157362402385c50546365c6c9859f1e8a3fec10887f11b420acc3d481990446421c6ce401d80060074850405fa0ce19bc851401d837a0f6400e8587152a2a4465d8cc71992333c2e2866f2132179c40987f30fe23b2c3d48f511fe206641e582b304260854224844b1e26041c65780ab0e8633442048ccd204a009477a872b091611bc02f87468e870acc66b8fe50f66336a2c3c7430546113c6ca401d80ae0f642038405003a32ec6638cd1199a17142cf87af195e02d478982b3060e084407484811ded00766c482a31b2e00746c942a3a0ce19bc3d490b4803b1714024859f1e8a1ebc10887f105661ea48338d451e26345a001d0a100060074669844f1b7a06ec2038dc7022e36a200ec003037642841ec801d198e332c02685c520e60adc3bc87bf042207fe1ec859d0b3e33646668f59080a33448358cce803b000c850801d0e8606ec6c28407022e362a00ec01d03fe0a8a241c2b3210d0a8e0dd8da30b3e0f647fd8dad089e3b5c6d241ff808e0f6415b844f022e07fc20390cf1b5d07fe8678db0803b06ec202840918e2113c85b40038376428402b83d900062a545488a931976331c6698ccb0b8a007466790990b0e319c151840b199a139c2cf880904220acc0838109001e02ec05a8caf09061f440cc85e7042607fa2c3c1bb1996007466785c507b20a8c666859f204a20243d68ecb19b61ea43f981990bce084c7c0865b0cd2173c7fe8cd4854706ec665801d199e17141ec840919a2409c66d82a30b0e1fc43d4819904263e043d9c7011fad161e8138cdb0bce196c3318eb319ad0a8e15982111f0216742cd85cf19b233542f68fc6803b17141ec8407080a334466687af1e8a32bc3f980b51d96041c81282b318ce433c77b84811fd1000e85080031a9606ec1ec84051dae350a001c1bb21420f641518003003a1d0c85c8c710092161c0cd81991eea0acc111844f0f6507fe32d866903fe1b4c372838503f632120ffcdd103fe321678280888f6737148438dc08b0f1ea43f8844f1b5e167c2f140038546000c850801d0e8642e41ec858705661ecc0834587809208440cd85870b3a1ea43f8844f0bce370c32d86f31f3d1ece02b83d9001e04cc05d80bd1fb6161c1598109089e2cac0ab815903f602240468147086242b22c3c0490422166c2278dbe8547000c0dd90a100ae0f642038405054636146d48da30092167c68c80b5020e1296159821085470a8c6e3811d1a4202d47d0813f01c6041c0ab82731e620bba151c4a516322c6c6c58d87023a167c68a80b51f423fa409f80e303de041c0ab8481050209cc19981fb0546023c6c78423074a1ecc765880d0fe61a5c2c38f44894b01242e284a51b62167c86782b3020e178c00780b50fe6348c68f8ecb004a3d32252c049023a12942cf8c85219d1296252908b1a3536362a0843c9b1311441eb85d11b19348e2118427011a07fc6e44c8590120acc08380b51e62348a252c211094a16746dc44a58b8a08440cd85990b361ea46da87f103fe179c32d8663201636da001c1bb2142000c00e8c71094a32143a1805d0092) (ReplayFast.packedGroup 6 0x6c72380191ba216e473684511a1a018478880b7014a3de41c08e6b0cc6004c2df8c0317fe17842ce8e6f094e0a94317818f06b207c4199505d808e319400d8e47000239ac3f887a920fe377408a85d920d23992825c13f016a0a64071502d889a39b2810cecb0fe63d1280cc0391d193f462e38fd0a02704fc7d65011896a0f5a805c3f31c8d3f6e1428fda9ff716b41d44ebd8b8e005475e4fdb8b5605ea7e9c5ad21513f1620d85f89f7b09cc1784f9f82aa35fa7b1c5c700863af611180551ed606626a5c11b1cc9333e08f8e648fa304346bf40f9808e3194089810d1c5a0a6469f4047808e03e43e88e57080e40c23e8c7d10b8639aa3e8ce6b01f200a402c8ebd01f2011c6a58e070812391c7b38ccf0fe237743d48051089e06646868213200903e63e88e2d008e352c7038cab1ec635fc0dc81b31ba239ac6ee81e1003e17140268f290ece1ea47f78d0d1f3e0f6420380f91cad3e7e3e88e2d036637746a58e071ec635fc0268e6b0b8a06e46e88cab003e078479487670f523fbc686819904263e0684080589ecf19bc1f285e09ec732ac3e88e2d008e352c70381b9036637447358ddd0b4207842e28db70ed63c0c3c587f30cde178412b83d907ca086472b8e6d0996426a2eec5dd0751333e1f88cce8fa31f447354db7803e07840bc4daf804a0a0c0bd4c71809a40b23e8cd4b1c0e36bc6ee80470b8a1f4472b840718e23af42ef87f10f5236dc02688231afd3af6023859f0b3a391c7ac8e6e9b6f17140cc82191b6d1f4602387d11c8e102482247d19b5e377402885c5008e139c5fe8c010b3e0f7c7da8211056e35fc3e88f15016a34fa6d7c0471cd636bc1ec84070812395c7238ccf999e32ac6a58e070cde170c2278d0d1b0e3af2782c7cd0e9d36be0d68dd11b5e0a0c81d8d3e9b5f39ac02c802f005a391c6d78dd09d7b06b46e84daf8b3e3acc6d78ee71cad3ace01383df02f63c347da4daf808e0f6420384091cae391c7da80271b5e1fca6e7c2571ece179a6dec58b07a536a61a88ea49b4b3c0c3f985e099a7009c2d68fc50506121e3db873302f5011e732804719a6395c6d484871cd5345602885cd1fa1121e6e88d4b1c0e170c1f485a1090e369471685e30fe63b2c7818f471a7e02d42238e4700223454140828501d2129c7374d1582ee078465580611b59121e6a58e07002600bc01580291c8e34fc655848703c234526d2c1b31b4a37726d4ccd31cae011c7328e6b1b4a06b46ee4da587d201442e18d4b1c0e19bc22785e71a1a36263f88d439ea2335c25a83ca99a739946a58e0719a6004c017802d005600a47238dd11a7e32ac24381e11cd634561fa8dc499b70f646e24cd3808e39946698d0d00b2352c70383d9080a391c735866f0bce1fcc76587ab204a34fc7c78caa99a7011c7328d4b1c0e025402c83d9080a391c735859f1a2a19bc6ee85e70fe63b2c78187ab1a7e02d40d68cda98e319946db40479cd6011c72b8c711b1232ac0148cd31bba016468ac3d91a29334e6bf8dbd1cc9011e6bf8c711a1a011c73284b919a6377473581ad0b860fa46e883cb0b42350a669c0471a96381c2e68fbd1b8531c66c48cab1afe39946d28dd11b520f646698ddd036639ac2d08c711cae013c25c85c30796350e7e98fb498e30f640308029080a350c7238d870b7e39b4666823918e1334e1ec8da51ba2334c72b84051c8e39ac6a185c51b0d334e0268061097217341e587c10ef6334a6e1c4b907c60f2a6d2c1b91b4936266bf8e651b8636226e5c02d00b137162d681791d8a0eaa6e1ce6507b235fc6a58e071b7a377408b8e2d03723744735801f03c216842e28f291e061fcc6e0c66f0bc136f60d98da49b7717147354da99afe39946c4c0590056044469f4d85864208326a5cd4b1b0934562028d149a9736a46c48d3f037606dc7358e2d1ba217147a38f0d1a9536e60bd8dd09b6f40547364da987b239ac1f890451c8d36266c48e571b523994203903a9b6b0adc1084d899b1236b62278d0c9b5300ac6c48d0d1b5235fc05a8dad1cae012c02c83d9036206dc7358ddd1ba2168478a4dad89ce36b26d7cf0302f536b66c481b100b237741ec84051a2a39aa6d4c1bb1b4b045c7164d899cd6369472383f11b4a36247234da5836e374473585a11b4a06ec71681b11bba41141ec84051cae352c02882110fe20adc66a8d7f001e3c526d2c5c51b0936266c48e6a9b471fcc6c7cecb204936266c48cab036237742e290251d961fcc6a54d8b801e03a26c4c02900c2350c0d881b71bba37442e28d891c8e0fc46c34d89a09616842e285e10fe2335472b840500b1361e01385a10bc21fcc7658f03075205e421181dd1f2136160d88ddc9a9706dc6e885a10bc5350e331866f1cda381c68ec22d2009345602b8e471cca343402f8e070092167c2e281bb1c5a433c3d785e3056e34fc3f98d7f1d963c0c05a81b719b73744223c027075605ec240908880bf171402f4441888214442234cd78f5233547f8800f1ff103e62e680510f523d4466a8ff10796016c07c800899ab173402887a919a740440cc4cd18c3619e2667c59f20ba4092666c2390ba6069a65dc01101f60282657d0a5204931c600880a104f2319e1be82f0893311f434480c08927126424948138902161e14080068157013c83540038156000c85088130b0d))) (q (q (ReplayFast.packedGroup 6 0x16840bd80f900ee381c1168173012a18c45fe8c01032217140e083130f521fc42f0865b073609ba189c5c5008641fc0cd827106ce08943c183128e5b17142d08dc08443132c3e8414982aa042a058c48d2181026625a82b31fbd01de11080b1008e3194686803f00ee391c00d80550e7a1ea40a48ddd0e5a3fbc0cd8e07056639ac2cf809907360c3204cc2210162011c6328d0d007e01dc723801b00aa1cfc781809905020a646dc472d829236ec6ee45a98b8a3d12110ce2d044202c40238c651a1a00fc03b8e470036015439f8749013204dc09f8cab00ba1cb2110c0b1008e3194686803f00ee391c00d80550e7e3c0c7658099044200dc6e885ad0756204c0bd42218162011c6328d0d007e01dc723801b00aa1cfc7818ecb013208840898d7f016a024c22384811ba20eac15285a91cdd0886058804718ca343401f80771c8e006c02a873d0f521cfc76580990292377400386ab090235fc3f383aa8163011c632900b00ef05246ee804718ca343401f8bfd180201dc73580b11ba200646d6821d8b4200642e2803f0e7e1cf478187a91e5205ec402907f033609c419f821d04421df63cd877d03d902c604c80390162399468685b9216e113c72b40b19cd6011c6328401016201dc65580990072011c6328d0d007e015408a811f003235fc716904b1ba13a3673782a5094e063c1e28087000d02c60a48ddd008e3194686803f0e7a0bd43d487f91cd6171420088051d1a066c70380b11e3238b2746c2f50ff205246ee804718ca171420085e280ef026401c81491bba34340238c651cd617147638e8d1cde167403b8e65080242a203bce6b013200e47638e8d1cde16740238c651a1a017400a803f093a0f0c1df85b90846374403b873f1b5901de0238c65002a1d24781807702f604dc2c34ec7829237740238c651cd6171468683d921461cf43d4803f03360bd43fc8f191d8e38b2795c593207d3c660a48ddd0b8a026401c82b71afe178c05a85a10b3a374473782a51e313b1e0a48ddd008e31946868e6b0b8a428c39e87a90fd2381c17a87f90162178a04cc04718ca34fc04c8f2a9a9719d407c4175850605d204cc0991a7d115673280470236319204cc04718ca02646a542c79dfa05ea04cc04718ca043404c40b18b4206d46e840af8b72426204ccd0d1cd6011c6328017007e05246ee906b00aa1cf43d4907f05f21714273819b0442026472b80f90ba235fc056c4cb07ad026600b803f00aa1cf47a8873f0796115404c872b015a02c405782c71d8e12fa6d6c3ff00a917961c4830c8293052473544478b5a111a262c33303df1a1413f4149808e31940f78e47003603e42e98dad1cae41542cf8d0d007e015439f8ecb0752108c1d584811e06300c5ff842919560f5c1e98f35082a13142658d7f021a17940a48d3e8bcb011c632810d022634fc716800703560a046dc41ef9b5a395c0238c651a1a1794703803f03dd431e01a83be83df03e42e99055008e31940f78055217f0bd43fc886883df03e42e99055008e31940098019002e374469f85b90cde07bc85bc403217d40a626b83d683df3994814804718ca015400c811f03de374285ac5a11b6d42262dc803b07893cd60328f34a0530bd43fc85e69d7b170c1f680191cdb16847ce4ccf8bea076a2f2ce6b01f2174c686804718ca179466783d907da0f4c72b4ccf808e319401f81a91ba2006402a45e58bca06a46e845e581f219d407c822b008e31942e985a100321cfc781817b050206bc7168fdb1cde3d1c69f80f9008e3194250c6530b2a16348148cce845316542c686ac81f342d42f28d7f1cda39ac07c8cab21123af46e890b91c0e42dc6ee804718ca00fc0228d0d1cae08a425050b98b4216fc3328da51b6d42de0238c65008642d60238c651cda39ac07c8cab21123af48458dd0a153421c851c015007e0152795c1191c593af62f28d7f008e31947368f2b1bba010c84480f919563af468690a30e7a1ea4735907f04263c02795ce6b1cda3cac33281a91c0d3cae85182f50ff242247368f2b1cd5428e2f28d7f211203e46558e6d1cd616fc0238c652146010c01f80451bba343472b8663195e391c8598e6502aa42a2859c4cb08063ce2854c04718ca046c08f8d3f1c5a429616c8ee2a14742240238c6501f232ac850c01500a91796844804718ca03e46558015008201548448e6d1cd616fc17a87f90cc6179284cc03b0785422e2d080150b7e198c7cecf9d00a94226735906b808e0ffc63244c5898a130429440f99cd6011c63283ff01f140b621183a881f339ac07c8dd10b4239b42df906b205a421e17a87f90bc541ae0238c65008200fc6bf90171a1940b68169069808e01546324f9f822a39921cbc031027e3fa435584810502121c1d540f981f234342288e6c81f303e469f8f7903ef011c632810d1f3d03e60238c65006603e46868061002202d46bf8041205a015439e87a91cd60294109907f022637740f7c1ab1c5903e6019902d03de03e470341ef808e319401f8e6d1cd616fc332821b00aa1d0417a878b0ff2095c83e85e103ba391c2ce8fb3054a39ba07ccc0317fe07dc09f81ef10360a7c14880f9066635fc1cb815702d14176111907ea05b40b472b804718ca006c72380191ba2005c69f8e6d08a2343403080a51e22084c05a8d7f20ba011c63280171a7e) (ReplayFast.packedGroup 6 0x2cc416c8aed0082241c02a83f9021a2c9401c8ac0920f16fc2cd86610a4e147428a852305ea1fe42f083d907da0f4c85648cd8b7a17645948b31008a166c1f68f9c9003416c02a47ef8fde0c6c196820d21d60eb404b85e921d219842d38f990ed61ffc21586068fdf095418d832d041a43ac1d6809721d2004c52e8a110b4e05e43b387a90fde29840218fd08fdf198452e85a7002605e478187f314f216fc2f083f907da10045368a7114ea00e48598a55021a296212ac31b065a083487583ad012e43a43f78a5d0b4e1984009812f026205e43b5878b21ea294410d905304a91fbe28a852721d600bc222831b065a08341d680970cc243a409a813110023e643b587ff0f161fbc46680a11545233610d8256900300bc09a8131164a10b4494821b01422a4a04bd0e916722a0400985270a2a3e643b5874b088610ac293851d0a2a148c09a81311252241c03c809701522ad21d6d0eb06360cb41068527026604bc28a81351e2200dc22283ad17762a04572842d03ca23340c180cb12550eb628a8527026a04cc788844521d60c6c196820d0cc200dc016813502663c44009818321ee07941d68a3115a220045a587878432171c02182570f0e0662400c13502663c440d58119171d0eb60f2812f085a16943f788cd125620043da83a9075a034c50c83f915b943de09a81310152114452850e9a1ee43a453e50f783c2079459a50f5826a04c405450f39696085c55150f186c60e3a877c405037d421e84380549b4b369479450ed8856109c53650eb826604d400850e983c62972873c0730279439630486130b2d438e2d885af09510b0e1af82c3071e43863ca87a4a1bf1ba42f98528a1bb14c461150db8766105286cc0fd0021435e30b854d08e613dc1d790a9095239d479d50d589c213942398502a1a711cc27b84aaa1a30a9412250cd83aa090a865c69b0d42165a864c5930b161ab2860c36f0c823a22854c3cd08154266041814aa12b147c28c84dea0e7054c3afc75f0af141ae132819f048141a62c585910c5a19e282ac5ef0841412e23784e9092140fe79a852883db0ce412581ec848b16dc0c74241848a0c8412041ed839207b2805c19f05e5402684b823e8eb71d6c37e4e8d88f60302412ce8d10493f7e31b8f9f86e2159c37f4d0d81863432776c68708fd201634488048f0b02547764225844a1d943c24f198b6e16cc37a47d98a721f62763c69518053ade2b587089d1b1f342484e6f8c2a182c2cb4e6b86ca1bf26a9c5631aa539961a186950dd91f4e3e984be9caf05f413a82a69c8f05f41534e2d8c6e1bfa703c2730555377628c84429ba316c41e14dc19d221bba6ddc51f088520c641886fc98070d0c60186ec9b731e543b04db78b6a0f026bfc82b0dfd354e31a86fe9a971bcc1044d3f82fa0aa268ec47309b9343634782aa99570a743174c6586e21bf461bce7d02a530a632086fe9847032c09d4c039d6e0a2a600c37504852ffe35b86fc8fa71f4c41a4bfd8baa0f4a3e8c4210a511c1624f862e88ab03bc35982f08737067c11e422184420e6c028804f18450e6e1108c37009a30a2110c041008601146a941e78b5a36da0efc0271fb63b147e640f9816a3c4203bc5cd0331011e0238c6503be374403b8043008a37741cd8e5680ef079c72b80771a7e03e42e8804718ca0f5c110807708aa34fa03bc1e71cae03e42e89055008e31943e88cab002a01dc17a906880ef39ac03b8e470b3e079c72b80f90ba241540ef8dd10ff2178c2e28ddd073706ac1cd8e2c80ef011c63281e71cae1f44655801503be374401b8e6b01f2174403b905518062ffc02a873d05ea1ea43fc85e70cb619bc703822d036a06a432987051c5a37742f99073094635fc84480930a9e110a3e8c1df1ba200dc07c8077202a011c6328061002202d46bf87d11c8e100c7cf47d183be374401b807700c2004405a8d7f01f234747038e6b0ba241540238c65003642fc3e84805816e09fa0f3c04718ca2014009801b002e00547238d3f19562ff473585c3008e31941f688050026006c72380171a7e00546558c0107961fc43d481e697fb011c6328e6b07da170c5fe4c01808e319473583ed0b861efc3fc8bfd83be37442dc8e6b21863a32402c04718ca39ac1f685c320d21cf43d48f5103ce0f2a0fbc1551e0e042a0f3c4b503be374403b804718ca07dc6bf81e7035638b408c90091a7d079e03b8ddd1fe20acc0848f1303cd07de0238c65022603d47168ff1035637720f3c1f71a7d077e0238c651cd6079c72b83ed0b86011403b88051956204c5fe8ddd03be1d9c3d48f511fe20f2c25a80f519ae35fa5fec04718ca01141f688131c0e01dc07c8ccd047206bc71681131afe425478b481380321da485a4805808e05cc03b880501f1079e0b9807701f2011c0f38cab100b018468e81bf047202923f3cccd0472040405447d1808e31943c1c04100a9079e73580f90ba201dc82a804718ca00640b981e7049242d40e281bf0ede333417a82d900aa01046bf41e781f2174482a804718ca006470381e70ede0bd41cd8e2d035e3774250c04300a90e6e07c85d107ae011c632811f022639942658d7e83cf03e403b8e07045a39ac2e890550b42011c632801902f60a040ef8ddd035e38b47ed82831cde34fc6a584a083bf39ac0238c6500323ca40ef81e703ba)) (q (ReplayFast.packedGroup 6 0x81c51081e1217229142f68671007909562648efe807b16c409981350c5219bc49d83b3002100160858133026a00f40028a1114623c4451090b51e061fcc43440058216025c0028a6d04aa179c796865b177617b43f3873d1ea2204454f8bab0ba20f5c830864f096a2f0c37b85c10d7240aa54fc5c305ce201c5168bc3177e12d481747e7a1461d2e75c8aa284ab00543f987f91e060bd485a8055164a047c0218b8f03562d2a002c10b012e0cb4099831b025e04d47888207000a29742d0801910d21fcc781817b0502045408d8a5914aa00e435540058b6209543a5800484ab04d40998f11217e0054099813100aa047c08a804316422bb412a8b188e97168485a8f0d2055001600a81e1216a204c85c876b0ede3c0c002804500861d2c17a87f300f2179c211865b0c521f9c2f68bd0950f2a1c5a088132172010c01f8c0916ce233455d403d821600f404b47e78fce17442ea8c08945b01141e5403d807a1cfc17a8ecb0ff2179c57a8f44807b28b45b5859f007a3b2c3f985e720ca3d148158fb50cb616f42e28a9f0fce29c45e88bd7169e428c16d8ccd154d1f9e273851d0a4604d41eb8af916ce137c6048a870fce428c55d4af99e62418408a8b0e953f2e848308ba6807b006c2cf83a3026a1eac1d58fcd090200f453490a3022a2a7c80d8af8807b015401e8043025e2d8c8118ac4807b0454099813503562c4c01e8010962704bc09890a5000e0a745894a2d96d628445168b7b0b7a17042e28a4d144a0b6c0d381ab042628840f090b51b9e1dbc3da8af496f700842cf8133025e178c3d787f314323b2c78183ab1f9a079c2408a4914420a7401b80ea96d7167c099812f16d6178c3d787f31d963c0c08f8a11143200840f383ab1f9a28842408a49006e0a940754b6b8b7a16fc2e08b7b0fe62dac08f85e70bda293432d905e96f704cc09a8ecb1e061eac08f8a111432079c5108b77806e00425b5c11f14892bd62e085bf0b7a167c32d8af5148a41845264af580363fd41d483ab0846120457a8c0520c2303257ac5af1fee40e46044a658bda3db2085c10b14ca2dac87e8b7b021629945b583fb21d600bc016802b16de2c746698ac894cb042c5bd813302622bd408182b305b20b745a28b8b21d62ddc36b82112056010c3f98a291d96299257ad0eb15ea042a5bbc40107ea28a40178b6e95eb2bd45bb802b02222b225bbcaf5022a28a2532c02f00562dbc3d58ac882172dec875810b14ca0ffc5144a65805e0fc45b74587826604c4265810482172dec87586d700262994293812f0a2a042c017802d00562dbc58e8ac9087e409421487b70e6605ec065805711d5042e5bd90eb0dae363c0098b7714ca28a408580551d7e161c5b546d78b3e16845b7803b1639161e39f8f031d96004c8818b8b22021b5c5b78587006e2b240588b870d020a6c3564587802604bc58e858700791b5e009803b00722c74564817b05020a2436b8b86a2033c0c765801309020eac5b7803b163a44040bd510385ea1fe4815c5c10bc53afe39f8f031d963afc8128b6e9d7f00ec01c8b1d1e8e2b22085c13302620114021804116e62d1457a90b30996042c1758b6f171610a42e08ebe9b1f43ac0098b7b012e04c42cc85b10b6616bc5b78b1d170e440c514803d07f240ac24083ab0f6e1d143998fdb16d6015402180411b1d161e2c3817aa05704bc09881c52056001a881cb87163a2dbc18d85150652148c0158ac909620abc24682891109440624e849b15920a245c350fd823e28a287dc2b31fe143a62c8862c9b1f2bd48528b44928705fc3144097a1d6025c5bf8a6512862dbc01d8b1d03d200bc51480131f321dac3b7874b05ea2dec21583ff00f2001402a4bdf8cba177a4a1c09714ca2dfc87585a5085a250c0f48b1d005a00dc5148ac917be046c5bb4bdf805a28a40098bdf07521eb43d48037159200b451481330262043408c8af516d63eec08281ab0566132c5a28ff116e52f7e1fc8b7a9287145429383a3088a025c5328b7f085a0c6c196820d1285025e04b831b065a08348758bdf176e363c520802d21d21454293844514fa43de2148864a1db079c3b787b51fa5363e75c809721d62f7c5db8a7d17d60fe455990a31b1e1cfa5efc013007600bc01c90e9166a2904570811b17be04345858beb1e521d9c3d48133026204647dd8105173a0acc26582d9179a3fc45ad4b2980ba01e204bc31b065a08348758097165207942938515088610ac4324b298a4e1454508802f005a111487490ed1285025e04b90eb00262ca487b8a710ba229e4335859b21fa43ec78183d30fe643fe1ec85e6a1fb19ac2e88013026604d4788803714aa29b41fc859b09163b2c3f985e1023617041eb8a7509922a1a87bcb2921d6004c87b8a78a1f743a40bc8a5ca1f33ae455750f7808a19ac2cd83ed0b863e72839c42d07f20ea2054caa701522d3a594c42b03ca0c6c196820d0a4e14542218864920f0ea435f8054919b04d409880a9847202a23c4cf030f11025e1968323012e3ae412147ef95fa2e3c3c3c2d91f75198601c8ac1075b04cc0988119021a2c84576825585b2040a04bd0eb06360cb410683ad21d2025c33082550fde28844668787163123361d682550fde288418d832d041a43ac04b86610026233448381a69253156c83949078026198451088cd038a) (ReplayFast.packedGroup 6 0x2906014808a94231454293843d176e3ae45598a11166a002453e8a551efa07740148a4107e600fc530c5ad004e1da63b4817894bb08b40534a558a4e04bc28a8135011e0224528c035087928460048a7d0a4e04cc28a813500663c4421e8f7c8013002475c8ab293070fc46574009826604d40048a4108a2113c5fa8bcd0ba22842075c05700210026037800514a22e740048015026604bc4c181a921462cd45f5873f0b423b2c781817b1fa63f6c7a38281176e2fe45708039094e03aa528c1af0013260c8518f6b00ba00fc5ad845117ea2944585801521461cf4004821716fe29547dc8bea94ab084c00a82b3056e0b045ce804717d606d459a88790cb63f72528cb5b007e260c851873d14a21ea40cd82b301ed29462e28bea93070ffc5f540f7826604c40814009a0a21ea40ca809d01ee002243cc3ff0b8a39b2431c56702a5210e2cd85e0907314f41a486ee8f133a0c1c7476f87fe422a1cac39510911d06097813102d1079e85a878904ad042e10c904f1fa103260bf8058812f009c2d6809703cd01c61cf8168800b149c28a80050192210c21f810b065a04cc18d812f065204d403881b3035a081c008802b00ae0a9c3f4876f07e21d045688839019621723b7cbb310c62cc204bcec5075101c600280c9108629b4038810b012e0c6c19481b3035a29e45348a5d0cde0fc4875802b00ae295415382830ce2260a038c0050192210c0858133025e06cc0d6807114ba29e45408a6d14d2009c2d083f120ca1fcc7658f03075605ec7a384810502295401580ea80e3042c00280c9035a294403888790edd01c6293800501921454421843f06360cb40d6820700e2294609981350bb22846008805707a501c603890f711d72eac2268bba9143101c26f487983c2113459c47418e8229b2064ceb901911ed620290148edf149c28e85150a4629c40f090ac81930324002810b114221e44758a11216a1dbc3da8843204a43ca508caaf042e2d5a475cb19042e2a4a43cc323065a08f443c800491430c8c196823d000a042c5308a51042e21e609981350022149c28a802f087e21e422d805710ed218e0f090f6908704cc09a802f00211fa6450884300e6218a3a5c32d06461d2a3a0c1e1164903260028133026a00b40084071819229c2002c10b000a1fa403840c9889a2a02038c527026604bc28a813514f228f45e4801507ce01143a08a1103c22cc4788843f081e2ecc4758071002200dc56e80c90e571cfc02a40c99d961cac06483a6942329e451e8bc90e8201141f3801500aa1cfc3a48b2921f11d0602283e7002a04cc09a813108522ecc7888b3103c201543a0878b089e117c8268aae8fd300143f48a3d154e04d4099801100722b740868b0721662842553c10b000a28f43f48bb3026a04cc008801314f22a9c598803715ba06ac08c8b98954f0fcc8764a87840e18aa52ccad9023e2b324a1c11b16a51fa6002810b026604d453c8a3d16ae250c021801508520fcc02a873f0e7a3b2c3d483a90b061fa40cc8aa7155d284608d8bda93931e1c58349439766204e78881be8e9708fc87a46b9825e04c40b540799e9601e20b6c03721a100160b6800507b21ae41f2901514691ae61ff800482db0014099813502da3c44330c3ff07e228c20b6c005021604bc09883ff14222914510866503c242d41fd876b14721e2c12d83890b0205b201ecbe320ca2eba002c10b007a00143308a750cde2bd457c8a5d0b42006452c82f50ff217842de85c10d722a1a330c10b0cc2204c337874a9027149c28a813502661984788843f012e16cc4e48011102617b44a14aa7842643d2409c5270a2a04d409986611e2210fc08589c9000a19bc4098baf082a10a44e54813821600f4330866f15f91986085803d000a204c5538661155619bc5894661821600f409981350cde2bb459c85bf195e2c940088661037d2bb6085866f000a2cb401e8813154e27245a0873f1d96409459284031149204e022881315d92726085803d000a025c32d8b0f13921d2c55387e715db113c75c8a92954f149c28e85150a4642b440990b9008600fc0208bd1169e2a9c5808ccd05b207124bfcbab0fce2c923a5c5270266145409a8f11087e103c4bf8bab089e1d2a4bfc133025e04d42148caf11d6170c0088183006e25fc0658ad4939300f404b810b000a2c3c2938133025e1454291813515da2aac5968f1100222ebc21f8415006e10a42558ad911d603344e44aab902642e4021803f17c62d4c4668aaa95db025c0858005007a2c3c32d812f02622c4c5b585810b0e05b4576839f02262c825b5c097021600f40028b0f0ce2196c57ec133026a3c44008803716d62b442c3810d15f92dee2ca862c96d7368c832907d0b7a170435c8c08968300548518055008601042c38af1119a2a3a589c1e1216a204c3b5803f00821e2c12b82130b0e43d45474b0f8cb629d457a8af914ba168400c8a5905ea1fe458785e114da16fc2e0840315022a1c264909a961f41943388a8094b301540208a5895f32bd40998135002200dc52a810d14b3161c52c4af5826604d45388af50b8601147888a6d0036200483e4af594ba29c43f3c0451d7900f601e8a31000a28e4508810b0cde1f9c6574a9f8ce2173c83047e78b7a17042e18a4d146a1ae626483d6807b28440858097065a04cc18d81351e22)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec8734a4981ba052a522c3710df928d61a4853d0eaa208409d8d0d1d1d28c629a80cd069204ea514c19f1f4528962af8bfe944328742cb86e704ee3a5250ec1a10c8e3ad250cc5550a6215e250aca7714ea14a2073c0e702a1282e2b080f302a127262bc8f330df90e6e1bd839a8a171064299850a92ff0c9c18b817d0411250e7c6824291d714f409e48cd8072128c6e848b782fa09ac0e24879870a42c241ec033040a063a3f7c42f086a14a23c3c5af14c90b2e2e1859f1f6a006c3f987f11d963d441d584e914590b26165831105911d2e05b81ee8e8b010c83f44479d963c0c223473f8072331a396c59b21191cae07980f512291b5e099813504a9198626486d28b0f17b4243c5d10c9d0876144817a815306d4155403d890e00f410e8a150152113c51a40a9815200f4243821d142a43ac51c8a3d07f628a400280351462105402f8ee7144914561fa8d4c843b087400244878a2a43aa054c4870152101c2c34487815200f4004812f000a28a433083d9080628f4518866f0b3e1b5c8758013006200cc50c8a21090e29242d7872b0fe641942f08a450b8217b47b6868114991cae7658f031e9a0eb421181dd011d1b5e2018a31147a28a433783d9144a171402f907d142a1fc43d4874b0ba243d41eb8213099606640268a1c8cc31b5c01e800500123f843308a3c8daf00f451e803d001200147f08a31145202a433790eb0b3e1cac3f990650bc229142e0909b09922932054c0a9007a1b5c51a472b9e063b2c2cf8013006200cc1d58a191502288236bc03d000a113c10e8a14815302a42c3d031000902a609981350152004428ac029000902a600480050152103a243c0b10512121a1d6c0270b5a05e2191c625010a189a12cc5ad1b5d049e06880cd107900f60298009000a00f41ec8fe10cc200f4002800907b23f841f98bb2807b00f40028133026a049c598825580660042093c00504b200f45ab8043024e2ecc00d80550e7e3c0c76585ad04aa0eac0bd803101a22b7212cc03d000a04c4875803115ba046412c8b990082272212cc03d000a049c5d990eb00662cc42d6803115ba006c02a873f1d963c0c1d683aa84ab049c5d985ad003604bc09a805514c21cfc0ee8ecb205a0242093c009015300d421c8f7c807b02a40028aa721d600d40188033024e0c8c3378515119a1b5c2cf858720ca41f459c8ae50b8204646048ba105b63e24109803d0f621edc3c5873304b205ec1c48efc807b419405887ab180a095401e458782621fcc3fc8ecb1e060bd41d5805500820eb455f87870b0e29621d6ca8107591b5e0988b2515a216845dd85bf0bc21fcc7818f47021a1fba28ac66f006a00cc01880090dae2c945688aa30b4200fc02a873f05ea3c0c3fc817b0bc20a242e085bf177e2f0c28a8bba8daf19bc01980310dae04c43db8ecb0e8a1fcc02a907d007e01042e08a8f15760bac7dd46d78cde22dc2cf83ab1e06179c3fc82f500aa00fc5498a81151514562f686810b5e3db2191c005154e43ac01a803300622c745b786d71592087454d803f00aa1cfc7658f0315020eaa10ec1311ef1049e00290eb00622a9c054812700aa010c0208ac515e2161c4a14127800a43ac0198031006a2a9c054806f05ea1fe4191821d0086049a10ec2f50ff21cfc7658009168a2d2c5388ac50cde17b42e880b120fa2d8c2e085af16ce1a042cb41278b421cfc781817b1e520cfc17a87f90e7a1ea4093872d10f241fc5058663039208741894323964a2c7458c859f0cde17142f040a9800a014c004812f026a0c8c47580a90026006c00c80170cde145421c897e8a2b04bc09a8091040a2c9456085b11fc20f1424e841281531cac054866f0012149c097851d0a2a148c09a8ecb1e062b345578f4d084602440ee82051e5229e48564acd80a60024293812f0a3a145429181350b6210e47f083c50122104c24d81dd040a3ca48568b3d008a170c2ce805520b63d9a557c009025e04d44bfc97f040a0222395c03500661cac557842301523b2c53e8bab164a2ace33787e68e5700cc01a85270a3a145429181dd01523c0c79490ad14f22c92054c72b026a04c40228043007e02a2557c12f011d2a06068817a94f3011402a82f50ff22aaa475c009025e04d45b980450b8623ac02a873f05ea3b2c78187f914f22a04048803500621b5c5b78ac90bc20eac058865b09023f3c5c34a81884610e47a68b6e94f300240ee82051e522c72475c12f026a23aa191c005026604bc098832314f22a9c5408bd1155e41942cf87f30ff23b2c17a83ab00aa12040208b0102060b645c981191fce2b52557c133026a2eac01a8010950300240978135008a015439f82f51e061fe42268aaf15562eec54084391e5207740484aab8b862aaa557c5c3006a2eec555c59f1ecd2a9e099813500260042540c12f026a2eec5408b3894f33ae453c48eb80262a9a191c32d064608fc4758b731706115c87a8a9a954f006c00c8b6f163a2a0621c8205012123ae540832d064608fc00288eb17a2149c28e85150a4604c422780a7156923ae0218009025e04d43328fd11032042c3bc859f03ba0bd402a8013012210e44754a81969e11345af4a7d8b3e0ea253ccb731536115c5c14a7196ae2d7c8328b4a94db1bcc534c39d0e3d29562e7865294230f6402a4009801229f4508803521d5) (ReplayFast.packedGroup 6 0x38a88bc085040d4456345847b04fd444e12e819f06f63ad282ec36520b9444623e868c858709c4161510f861a06f2161c2fb05854436373827d0665442e007800d01154426007808aa20f05fc0df47859d0220ac3c24c038d2a14d40688c0291e703444794aaf8602158455746918d221fb2882c58d0cb1440e0bf808504154406052815ea1fb09e41784245837a09140e150098d021b42666c37f19993e361be8f8c9f3f1a0486486d08dbf067c1cd8241064e1b7a431c37b033e098c18488630eca20d45228f9f0d6618c480448638612098c1b8856710c6054404a80ef21f30e6c1938a28999f08cc66750f784c6425a122c02d0489425e0cf9097201605541cd44559d0220ac22a83270f0943d61dc85ba81a70d0429b80d302753b1e29e80d31d8d43ce1af838e8f0b0dc43c250ed8056038a6a9c58b0d5127f61b58d528de314f41a486f111d526b64d68a010d6e27f2873c3651aa502a605482ae965b192c59650d18ba6193a867c2ab006e0aa285fc56706e2054285cc3550d46152437a486386e2218a85bc3bb01c23b62859c5cf048e0042858c3cd0825428e0ea807d215d42362d7862ca09f08fc82782408ec31d443b0508b89ee11cc83fc3af1db141862d78626831b063415646d58bae1b5282fc1a10385417658c86fe8dbf1c0436f504f83aa028a826c56f0e11323e6f38d9103d2323a61bcf9f06e2159c61b504b9ef2090a81fc5b30c4d3da60d082409e971ba47b446df84620bba15ec47309ee151c1d784a8838f1644313412b90563d2c36f836902563a044158863057a02543cd81c7048540e62fd867881f703ec00842bd86d6159c52282bd02a12d6e3738b5aa06f00c401982ac981b00c46064f0f8a8e3c3a667c067199d1e062a783530f0140b63408eb10d4d2f361c281011799408e23d85289ff70d4c06d8c0c9fef0ce41c84ff58d462e827f7c7610ea2048a7f3cf490d4d3f7634780c3209511562b383711d0220ac22a4fd3854e16dc1554b0784e62c1a112c1c904493f3e0d381bc9f7f153430b86f49f670d941c841eb839207aa7d2c57102bd3e8e74883909f2b109c5474f8d8ae204040af4e9d8baa1b42112c63904491d762eb86d08de31d7437845619d3a0e3a073c56101cd3df60e7825d04113d9e29b8f669ed714dc19d8f67819a04ea759c35103123aca328c5d30ca12fe635980ef17f13d2e3188f9e9d270d247494bf586e2159c5fa8f9e9ba30dc46e84f3384e60bb275ec06f1d792fae1a4853d17d51bc641486f09dff0c9c1034daf86a200ac0148dae95eb152c57a4efd8666149403640a180160282762c47f0a513afe3b2883514890a4614883329d7b1ce44754eb982aa01b2759c029040d37460e7823d1d6a02543188dd110c539b600681069ccb0f642f14e2d9f1206f21cbc027072d377601582ac9ba339f47cf4c29870630a26e2c55f1581370e1c08e94831718540c54db98102081a6d7ce9b064e0a9a598c54b1661368e20284dc9b1f0d7c17f838e9a9b15cc1c28ee89a7f0c9c1574d0d867a1bb2666c6cb0e11331e2b186fc995f068411f4c6782fa09ac1054c658c9a3cba614c64d0c962dca611c61b041530360c182a698131bcc1564c058642083a5ffc56318512c6658c883697f329145face7d02a11156522845502a11116287851f08891e167cf878510c52fae3778eab11d52f8e2868ddc97af1ba40e983328d93021c3644bab8ac22eaa5e8c13304ea3a523acc53d06921d6409d4bcd8d960bc23c0c0db21311d667558e8e83db07b43c08758979306247bf4bc3828e021c81f4bbf8d4e0aaa5ddc0d501b600425dbc53520952ece2b28f3e975f3a741c84b398a8e2ce25d5cb9d07212e9e1d7844097430d4c7ca4b9d9d06054a5ccc351064e0a441034b938b1640da5c7c3b116792e2e193831905512e1e04f8010970709dc3464b7f84ea00425b9ce9504ee165a5b7c547075e2be425442259e7a0db411246c98a9e052a361c6c90d85091e0ea824696d700d420a4b6780663eb25b1cdb905912d7e0be81be96b709dc1994b578b1e162c36a4aed95da0aba3ffc7ff0ed52d4e3c48f3e969f07440524b4b9d060e2a5a2c03507892d060078106967b0f5c2054b39875e10f259ac573070a1c22598c0df02952cb632685968d871b0c2cb4b2988ea12a2592c1d31f892c861af8e9e96331cec1c74b138c922c3e132867896170d5c043820c960f0df41994b0184d605f44bf82a695fb0d440be826b12fe0aba57cc51f08792bd61a880df010e052a578c02d08292bb6193820e95cb0a441074ae184e6319a56ec17d0389062e1a8826103162b660e7820895ab1914323859685970f7c1654a6d8cee29b2421c5c510852b462d68eb2959b170c7b3405f87e2017a564c3f5219d2b1601c8fa495830dbc7164a1d84c22872396c5bf0e592afe2ce902a843b16ac10e4abb8ace3192557c34118452a9e1a88d3e82eb008c0ba4aa3809e370a54dc04320b92a4e00f8fd28dc3009c6e2412d80923fba059c12d016519fe370867e94b3097452c4a4d868a2932522c567148928961b58a2491d70d244754a8f804e3fea03bc05100ed2a2e29a8e6495030fdc7fa40b1804a02c253cc5d1205129de01c90b694eb013c7df483d8b6620f23a5c2930e951cfe2da873e94e300ec7d94a59870619340d08eb4949b)) (q (ReplayFast.packedGroup 6 0x6b40dc82ef1e1108563d4832506562d1c5b685c5042a2bdc87d87f31d96472c1778b8d05723dd47f8819716ea42443728b79239e2dc420287b5135219045c251cf800200b43d78ef71f9a2b2c2408b89054a3e5a8e5c7a916da43ec3f98ecb042a2bdc7a886e90a4a0cc428d851323962de48e78b750baa3d5c4a985b30b6e2dc45c085a31711473e5b6821515ee1b9403b8ff11ee6084c15984b51fae2e1422b8f251539472e3d486e50d6213345ba80771fe2084c1598fd7170a115c66b8a9ca1f7085457b86e523962e348e78b790d6213345ba90fb0da525460dc81b7035a1b8c3d687f112a22df45a38b6d0b8a430c5c485b723962e348e78b791eb22dc4767859f09020eac24f80251595473e2e290c317121ba42d48b710bce3f1c2e791cd8cc62e128e5c5c521862e242f385e30b3e2dc44a98f5916f2409c8e1c66316ea17445c249518fe21eb40dc81ad064a0cac4348b9b16b225445e5805123861acc3ef8f7505de2c243bc87bf1ee612d40848155238f113c55851c3835a1fc44348b590f5a25445e585cd00a22fcc8e181990ef21efc7b984b52392173c8e351c9889a2fba8e3c6e70dca1b3a8e2cf250479470e5f981ad16b21ba4372821304322fbc808c5cf0cb1254e37486e70b72165a2d1c5a312a525460d681b9036e1ba429283310a36144c8e18bb512a22fcc7ab86b10b3216cc2db8bdd17da2fc44a9c485084e0e924a8c1ad036e06e45ac8b9b0dd21b9c19286e506561acc2e582b905de25442cb85990b6616dc5f68bf10cf6254c5f7901120b3084c32c501196b20ae42e581970eee1f1480886bc92a708642f4905892a32d6415c832f064a174411f8bef043225441e6840712a62f7425d811d16123c4c56f51c396b22e6c374832f0a4a1b9c198851b064a144c19585b9080a3d5c2cb8bf305de174415c823f17de08644a851c197ee41945dc4815902a430c5fd51bf8b8617145a851bd8bce46ee32d8654a3731ea48338b6108ae2d428dbcbcb176a0f8451f51b58b3e16745e051b380a23d92646c1e3191946c62cf83df1f6946be2e981be8b9312dc2e486bca35b17142f146078cbe17a40f486069ecb17147b2422581360892614c6e5185145ce20d84429ee717347b9475b86ca157c3ad917296332c6473551ab8a7e12a270dc51f0a2212a26b5c5691a39311e70d8d6b188d46a62a384a89ad704546b551a781e20da43af51a58a8a052a742c53f09ea3a12576c35102fa2bb28d1d0e30c4a3d7e3748f5ea3430cf412886011b823fda8cfc5311091464e1c491548c1b18347e251118c3a1a7c37a482595161a5441250f7861243da49bc33b126d2ffe1b78bfe843b008c10e50dd86824372886c27d22210c6e196803d0bf60c6c1064f1580a23c526fec35317762dfc157494f86d6253a6edc33b2325374e099910c9aff15646bf8578879f132c1e7495786ca0d841af89569897312c1f88c5699bb374c66e8d07043233926e9cddb1bfa374a8cec3470dd9466e00780e4a3330d1409e5197862a0bc249bc345126d46562ea86d8a327158409e51918b6a0f128c7c49b0555463675587d8a3170d8c50551898bb2165a5a2c4391689461e0ec85f8a2ef45d4625917718ad461628f8511095935fe6bf87e0a307003c006808ca30302e40724bc986a208245e4820ca2ff154437a4fe78b6a3f9a49bc349126d45f676981c296630d4c598517b89e2229a862c47721893dee13b8f7a960f04c4583517981ca0ab28bad1751c760f84724517787be31428bac3ed07f238d28b9c33d1f6545261a98bbb16fe4522233c467114d242e185872090630cf419c890a859b20c416649ed89de13ac4f6517190de21fc8b7c24b113d45b61aa90cb0de927262ac89c89d8b09d47624b7b8b1e2dea762c32b04ee3b128b5c35316fe2eec1555169a0de136a233c467115502466068090a18b09d486250e98b1643a28b3c3630721458e7859162a2cb1a941544f7b8d3a3dea8b1c4ab054a12a28b0c5b10cf123de29785310a5a23da5a2c5b11689457e7a482aaa2bb0c7c18a82aea2b700ac157475f8ab61d7c0a84b9d86c62e72241c6e504e6120a8acc5b50d4d21464288854a2af0c9c18c82aea2ab15dc0b8515386a604bc8a8cb7f0665376e10d82171bb537f61118dfca29f164c2c586a69f470cf47d18d0ca29b20843ec4851909e092c428514b992607a46cb51498296004428780c0a28f30ec61e81191a5d3f4e1558681177f3f4c5df49eb89d613bc4f54c3b9bc630ec08d8d2aa28b0ce419e886c9b7304c46dc815ea28703cc7f78a0a85171a3c14551418b6e1aa2050c0a100b144fe2db86aea27b16cc0c74db985c60cca3b0c17f1b710b8e1718760a27700a47bf513984fe0cca3b0c0bb0d931a2413f414f86ae1b22090c1210ec2053a524c54b06ae020452448f3819623ca89bc5711f9111561bd8454a26b0e240b75133806e081a82cd059032d44c619e86eea25f11e42944f578baa3d5a882c58b220944b630d8b0aa257164c7ea428b81860a2a879c2fd0515362e0058d8aa1c302040a54bf986f6067c1b8856714522fe417745078a0e1bba162c27106be43cc87082c4a22f05fc88b512986b20cca893c181041544960c081bca247081c2f685b30c4944860348420a23f003c052511d8a8e14a421884b0a2371a1435451198062) (ReplayFast.packedGroup 6 0x2f7e2e085df0fe21ea45ef900117ca2d825efc7990086202258ac5c10cb61eec58a8b5d15e62d842cd8be50bc61fc47a88a7517bd2f961f68bdf8eee2d4258ac65b0f7617040218f750f521fc40898b11161a3f641f6877716051eee37486e30f751dde37486e5090d1ac65e38bb117ca17444a945a3809628fc5138a1f0b461ddc5828a470ba228dc3ef86b107d228ea3bbcfc10f521fc43bb87c5009a0ae42e2804b103a177c1ec85850b3e167435e8a33149612ec057849b14752c1637486e30cb6197452187bb83f240fa2d1cfc10f521fc42e2804b0dd21b9c37289531466167c2ef865b0b2e16cc521865d0c9e291a110c32b064a0bb402586e70dca08842d18e9d149d168e3cc87bb0baa168a3ddc0430dd21b9c37289530b2e16643dd8aad162a1b642648b04962b36d458b4b058dce146c37285210da2137a556c11316111eee37386e50f762fcc5da86d907ee13245ee47bb8dce1b9420083f9178a2ec426486d884430cac19282ed009608843dd495187da0fe45d647bb8dce1b943dd86d1149d1eee08986e70dca1b4458b422180960884513879982262bca110c04b0442173c52785a382262c5a110c04b04420cac19282ed0dca176c2d182b7143e2c243698b0307da162c2de86e70a361b8c29084b509ba0f2c3dd87bf1d961fe48618b150d4e126c2408aff0b3e3ffa2d1c5bd0096146c290819b0ef21efc2d184b509ba1e645818113146d1e6602583cb07b21ac41f68b09236e043c057849d15bd1ac61ec804b147e287c1ef810f1466286c24e80ae8b471b94369442d8b362f7a10ac04b038506de5a48afb172a1f7c5d4419587f60fc45d8412d8b7229da03bc3e507e22eb2027c6e90dca472a025c04b07b2372a025c04b009e06545e5404f809625443d481b9173606b45ac81b716fa013c5848f510dca01442e680771fe23dcc7e8812d04260acc3cc84b51fae2fba0cac04b12a21ea40dc8b9b035a2d640db8b7d009e2c2437386e5042a2ac410b8049025a06547ba85bd05663c5c5f94215835a06dc0dc804b16fa25443d48b9b16b2013c5848f31239d013e37486e5009a31c415b8fd10b7a065482c8bee809725447a887a9037206dc0d686e9064a1b94195821510d21fcc765804b05da013c2e286b1085a1b9c28d86e50a422bec5828aad162e168c58184dd00a21b647e885cf1621168e37485250662146c28985d51eae254c2d985b715fe2c342d18b14955b2c1428d85210d660ae481384df032e2c0c10c82a316211ac62e28aad15f61ac458b82b91fe2065c5818219080e405458846b18dca1ac4581805100ee3dcc7e88213096a3f5c5884aad8b8a1ba4372842d809a31c47e081991fa22e8c5d482132021013e0d6832b064a06e402582ed12a23d4437386e515e610b48df8b51009e29d41e58b69096a1b642e78743889a2d82216c04b035a2bcc0dc8b49005a10b42038058885b045c5aa404b835a06dc0dc8951042a21a43f98ecb009616f42e28743237d012e0d681b70372254410a87a90dce1b94025842d20ce06640cd821305661e6455690fb8baa3c5e26c86d8955b3d443d48fd103360acc0cc821320ce1494373851b0a261b942908aad0db2173c7848ab4955b12d41e58f0915511e6615981b90f321eae7848aa08f3325443d48f751e122af2216c04b035a06dc0dc8951042a3d44192832b085a2d441e584b50f562ab41778798955b1ba419783250dca173c8e286588f5746e47928a988f3306b47898ac716a206e40db8951042a21a43f98ecb1ea200b45b48fe516aa2d046e58409169a0094812848b14fa298c5ae8423040a0232216c1ad03722d240db8951042a21a43f98ecb005a0c94195842d05de1d0c3cc8ac70f562d3420283d1099604745aa47ab8f5e42445aa47999e260f3402c474386560c940d681b9085a0bbc01686e90dce144c29089530b2e2d342db818516ca02c45638f13016a132c3a1442d8dd21494198851b0a2617543588f5712a62d542d985b7169a2d742d18b64809706b40db81b912a2085443487f31d961ea437485250dce0cc428d85130dca00043cc804b0baa1ac426c8f5712a61b642db82b3085a2d545a68fcd16c910b6833819704263c5c5568aa51f9a2ae2025c799000206b40db81b912a2085443487f31d961ea437486e5009601448e8842d0f5608648088bd28f57065c1598f08885b0cbc37383250dca084c11f81970b9e0acc4a986d9175a13342cf83ab178e12043d58fcd15ae3be45ea404b835a06e43cc8001036e254410a88690fe63b2c197832521f608fc2e78953169a29f42e78953169a2d440258a990dd21b9c37281551ef2193c5318ad5085a16cc5ae50fb96a2012c7808a988f3306b40db81b912a208543d4879921f647445a8804b153147468338051155143ee195832521f51e663cc91cf86560c940d681b921f70bbc3b84799a1f606b40db81b912a2085443487f50f161ea41978325047a473c3cc9067157a0ae45504799969219bc3cc51cf8326473a87dc32b064a06b40dc82ef000206dc4a882150f521ba419786e521f608f443991cf20ce08648e58ab6a39f1ba43728a990436472c5b050fb86560c940d681b905de06dc4a8821510d21fcc76587a90dd20cbc37390fb032e3c2411f85d10f6a165c5a685b309162d728e5c5d10cb143ee109832b064a))) (q (q (ReplayFast.packedGroup 6 0x70c11081b704222d3402181f920021ea43f883ff07c3171440e822d9fb2196c3dd8bb883f32eb437386e5178a07e426c85d507aa166436c83d90949084611081b70b3e0fe432e867304223b2c3f985e3235a46fc7988b68842306dc110865d0ce60fe42d1822d04222d940588ac684230fe42cf86e70dca010c10882b302320f8456b84cd2329168e2cf801b07f20ea42118fff090206dc110865d0ce61ba43718037016a1d6c021811f04220acc07480e5030a05f43168773179e04fc2d18a728ee71ba429283310a36144c0838f5709962fa23adc0b5006e1ba429283310a36144c5a88b691eae0614074467387f2167c192832b0d66170417785e30fe61fc476587a920022d445b28a8101622d5456384cb1e2519761fc859f0dce1b8c2db86730b82178c3f987f11d961ea47ff900109021abc152865c8ce716dc1fc859f0dd2149437383310a36144c37186730b2e3d5c2de85e30fe63b2c7ff822d0e87120415286ae8ce70fe42cf86e70dc62d448d687f31d963ffc24086a6845b046457541f98dd21494198851b0a262f147ab8bac815308840fc80a9045a19cc0db83e1016a2e943a1859d023e2f9a3a1c3ed1e2919ce1f084a70ce51a5e5aa811b158d19ce2dc86e70dc61abc15283e1823e046456d422d83f202a41f685b90096070c11086e70dc60f843a1822d162a2d92116c9530b9e2da42de85b90076149428986e50b3a430c33d87f310161a5c1e2844f153208b480286550ce6110a34bc481093a1a5c1438ac68cbb046456343e1815207e44a985b9044206dc37386e307c2173c2668b1512a616f432e879907da115c3ad90c30fe2335c08c8a8c8eb70464574465d92a616f405a83ed0cba1fc4861844d180d19763d48ff91fe10f860fc80a907da01141e389530b7a012c0e18221036e176c1f0865d181e430c3f88f51079612d42278cd7157919762dc86e70dc62c521f0c3ed008a1b94404881d0b36167432d87bb0caa2fec12e816d07c102a60fc85b90096070c11081b70dce1b8c513865d162a01444a9804b063a0cac525859d0ee602bc240849d143602a41438a7104d609a43ad8a4f1eea19ec407475b84921b8c37286b30b9e13345238b05132625ec4ca875b13191dce02883d91012293c22685cf148d1976028804b12a616f451d83e9204e293c2e78a47160a115c2f38d89142d07e64a985bd0b72012c0e182210dd21494198851b064a144c372832b03f2289c51b8f570ba20bbc5278a4705722c1432e8a3b0ee61ddc3dd89b1148610b43f887a90c82065a3bbc04b04d605b408e8a1a8ee7293c3728a4b0b3a19ec4d789b50bbe09943f989550c7a1fb232ec04b063a0cac0968403143602bc24d8a4b01520a1c538826b12e107e602581c30eee07e43b98bce83f31ddc110804b038619742dc86e90a4a0cc428d85131eae07e43b98b5d008e2f840218401103907e618e832b025a100c057849b015229c40fc83e08eef088402581c30cba06dc3d58bdf12a6146c2dc85130dd214941988f570b3616f43fd8777174b047c5aa47fb823e2fa23d5c59b0442012c0e1865d12a616f40db8b5100861ddc5ec87ab0fe21ea40cd82b30ff6047c5e347fb8dca133436947ab92a616f42cd877717b2173c2168bd28eef1fec800465d92a60e8c32d87bb0eee2d445e780430b3619745e985cf17b220241ec8401015e1ac424e811915ad1dde4a985b90dd21494198851b0a263d5c2e8877718161974023477792a617441d1877717ee2d842cd804310121004358812d0f33046457347778cba047c5f0812d07c304645714221836e012c192832b145e2d241f08b9112a61e645ca82210ba20bbc0e18b9b17461eac4a985d117462e6c2de80430eee2e925efc4cb08060f425d2cb9b07fe2e923cccb9b07c22e444a985bd009628bc5a4804307da070c3cc8ba50fe21fe43d482f50332113c1098aa1200a42845354ba590862e7c3b9c6770f750f865a4804b0ee62e540e18b9b0b3e012c51783e10b9a006c0218f9d0f33196c3dd8669173d1dce5cd8b49036e012c51782211752172c195832505de0fe40e187730ba22e8c3cc907d0f57196c32e87bb173d1e6602187778fe21ea40cc8a9b04261eaa3b9c04b145e006c37486e70b2e16cc0c28b9f0eee1fcc765848a84431b9c37284d9042b175436741b780961b9c19286e506560bb410a8221145e2d245cd8afb0b8a06dc5d48ba517be2e443cc8773172a175408a86d909922e5a3ccc6e70dca41f432d87bb1d521e645cf47738b8a010c3b94bdf92a6173c5d1851b0a261ba429283310b723d5c2268b94974b0fe41f68b91172a17544a941b7809608845178b4915f62e6c18e832b1f821ea43f881b7174a0f6420083f907da2e5c5c88b95025a29c48c780ae974b2afc5d2816d021a2b3a3bbc6e70dc60fe455f9141174906de10a822117362d2457d8fc10f521fc42e2804b145e09ac0fc8b9f036e0fb45ca8777085a2e8a0dbc59b16922bec7e087a90fe21acc2e281b70bc21ddc3ccc65d1745168e00a859b20e5088610a82210b461e645564b1589361a9a3ccc2150442168c58a879917be1eec2e085a320021ea43f8842d17c92f7e2d1865b17be0ffc2f34bdf8fe21ea48008798962b088410a85a317be2c5433a8b60962b2c5402183ff10392f7e58a87bb17be166c5f2c1131619) (ReplayFast.packedGroup 6 0x1b8c8da85e10cb6026455f8a8508a62fea04cc0b301521ea43f8822107da17142f0865b008600840da825b07c22064085877905ea42843df8f73096a1b9404c84a10da6173c18391c1107a2a0a250c6e90dc6011c5448453840a40fa04cc6e90dca193c04c8c0a87c346c45b8425b816608841f680a90f521fc401081b512a603e41f0825b17110f8605980a90f521fc411083ed10d202ca110c0a90f521fc43ba8ecb0166171401081b50dce1b8c1f084a10442254c229859d17120ffc43444a181f212845b88b7915022e22250d1b50b8a46b42ef840107f2199435844718b3e0fe47ff43e181521ea43f8877905ea02cc2e28021036a03e41f0895308a6010c2cd859d17aa2fec1ff90a108063f84542445387fe178433791c287c3008407c80a90f521fc43bc82f5016606d48da83ff0b8a1784229866f16e10ad6102862c815302cc1ff80210dce1b8c11080b301520f842388043004206d405980a9056a1fe417a90a10fe23f44833874504262ef45528a6f00c2013c66a8bac88e302cc05483e10ff20bd4229c01b09410f868da91ac856b17140218b710b3e178c0a4c01b100103e637386e3044102a60598021036a1ba429286e70662146c28986e30b7202a407c81491eae2e3455f82211711052607c895316ea096c0a48b8884b72afc5c685cf089a2e120a4c5b90dce1b8c14d86af094e126c565811b16f103e64a985c50086066c15987f101f22e142e885cf16ea2e347e08af70292113c54e40f995362a743f88f510b721714021819b05661d1410986e90a4a0cc428d85131e122bdc7e080f5171a28b47ab8b748153010c05985c500423f44054866f01f20a6c14c8c0715ce167400b82158bc2416c25040f980863f448338ab70b7217140cd82b30dd21494198851b0a261b9410a8c0b1eae2f4c12d90a1150620f45fb88430fe23d447b980f501f22c4212dc73d1ea2407c7b9421580863f448338ab70dce1b8c7e08b1101f22a0c85082f50ff22afc10a40f9808620f40308bf71e22210c05a87f915ce0bd400b8054815302cc83389530e8a084c2e280430336008437386e30b9e03e415a90a10152096c0858abf07c2114c41e91411509114e37386e322822fea1f0c5b90dd21b8c14d817d17f62a1421c862c84b702cc01085c50086066c83389530b9e03e43a28213056a02a415986e50fe21fd47a8878b1ee61adc32a825b02fa0c2c8b7894a84b7008453881dd0cb6179412d40a9808642841598abd151219bc02a801715d60a6441e804710861fc47a88f73096a03d40548b16856b1b9417a87f9237903e64a985cf0ba2419c37386e315522f647e08b0301f20bd43fc8abf17aa088614d914081f3010c850805514e6005c03080f915ad08568a08c06821719ac42140b3816600840258a3f16b2010c0da8b7d042a2fbc7e886670ef2042c17a81dd00aa006c00b8bb515be0a645384215804206d402580b316b2085411085d1202a0f5c4a9841509f208b61cf8f8a8443012c5e5822d12a602641108bf2845b2f2c2e6804b147e010c2e78bf30fbe2c24110803b045a12846a1873c845b005400b8a7b1f1e2b7a110cbcb0b9a28fc02186e5176a103c00d84a10e7a277c3d48f5103361adc7b942158dd20cbc19286e5047a2ac432c844f036f17445e540b3809628fc05983f3176902ce1ec804b147e06dc059821187ce2f2a059c0af00422d640258a3f036a144c29080b314e20a6c14c8823095906de0108b59009628fc0da8b0904222f2c0598a71053206da108c3d9015e012c51f83eb17ba12740dbc10d15bd05267a88f73096a3f2a059c9530ba22fbc0ee804316fa199c08540a9816a0522010c0a9004208840db86e90dce1b9410880b30b2e16642d985b703022fb45f8821509b21b3a10acb59064a1b8c19582ef17e6172c15c90010cf61dec4d989350bfe1622059c0210422254c5ac804b179646dc04c80b2842302a40108221036e02cc2ea85cf17962fbc10884571e4a2ac2108c4cd03f3047c5ee40b380422d6402581c304420c94372832b05de2fcc15c80b304ca19d45f789b50c822552059c7bb01662fb20ccc11915bd02ce37186e5135e26cc300893504d21c7a054c021009628fa04cc5cd00a21b9c37286cf01321b42010c221036e012c192832b038602a40fc8a27146617142cf8021146e02cc0008049142e3cc41778a4f057206648d685df07b22c1480a8a468333012c527859f0b8a1b9c37187f30fe23b2c3d48811032e084c0fb84b509961af451d867b07ea1ebc52583ab143616dc3a140b38096008451b85c50dce1b9405987f10f523dd40cd8a4f056643ea059c04b004228dc2cf85c50b5228ec26580b3149e20242ef83d9160a426c52340b38dce1b9410a40218b3e1714025805107be202452780210b5241f48618a3b160a292c266902f148d00862cf83df00a2202452785c5140e03bc36d86e50fe61fc43fc8ecb0f523d440cc819b0796084c15982b5096a15747eb8a4708ae114c31f8a170fda401466a84711426016c010872f07560ea4299850b0e9e02cc058867e83f302a402581c3044206dc0fc804507da084400d8801236108461f680450b862d341088bc507c208b42f343e187da01142e186e50fe21ea47a8819903360f2c10982b3096a3f5c5de845703ee2a92108d0011ec20f820fcc0a90096)) (q (ReplayFast.packedGroup 6 0x10a404b44a1895636dc256449b804e0eaa248c0ab15f50fb61e684da87d30d2474f8838845b160411643e18aee1c72198c44f089a2ada115c6e30dca08aa175c6e50dc61c7210ac5c50cde0852173c45115510ad68108fcc84b7174c32c422b87421c7a110c4a9036b2fc424289ce82931b9c37285d705b61b42096c6b50fd902b637486e50456194203ac951146e0f7c519404b97960f6c5da4021804202b41ec8ee7015a01d40258a3707fe2f2a058caad173502b60968075004206ac05685b703ee2e540a480b11759052601080ad0b6e07dc03a8149179e2f2c0d48b750cde04b40d58b9500961ba437183a3081e06d421184290c5a081453941b58b3e006c1d487b10f3a11ac2bb811f02322f1c2598ad68293008403a80ad0b6e07dc5e581a916ea19bc02586e90a4a1b9c28985fb029210f42078bad084e272c7b68678829304b40108075015a16dc0fb81ab172a02c60898b03023e04645e38ad709363be2056c12d004206ac0258149016206d42ec81f712a61664056825b0cd217843f98ecb04422e440898afe84b72ed4584801b084e010448340ad8bb202b42ec8fe2836b02c42fd8149025a01d401081ab03522e545e58b75102a1fcc76581131606047c08c8bc715ae06d45d682218036122a0dac5250a2612748448fe9088502c60968075004206ac1978525016200ec2dc895303ee068c5ca81131606047c08c8bc715ae127404980b51dc63fa478d8eb922d502c60da8149025a00840d581a9044216cc0c38185173e2ee45c08bfb102a1fcc76584710162044c2408ae31f2e2c32110c1b5029204b403a802103521ba437181f716ea2f545d6866f2186006c4c187f314e63b2c7a68423056a2f3a0fbc6e90dce46220dac07500421ba43738bcb17da176412d4149825a01d401081ab03521ba437385bd12a605240da825b17d906d601081a9035601d409685bd12a605240fb81b50dd21b9c2e0822104b716cc2cb4221973e011c5fd85e70fe63b2c540811317c204dc58641f780ea00840d486e90a4a0cc428d851303ee19bc2e08b75171a2e042d98f5683ef00840d486e716fa2fb433385b314ca2fba0a4c1490cda19a45be4149829206d65c88bb5175a17045e2811315fe136404c41498b7a160c00d842707523b2c3f985e717362f2c08f811317ba02b4584412d80ea00840d4804b0dd214943738513147e28ac51b85d912a6165c51985990b6616dc0c081851486292c33585e70fe61ff4765843d084e0e9409686050d2a2622096c6e313d21a542ff892a80eb008402580750167113452385d30dd21b9422786590472285a03ac02100ea472437486e50ba6196411c91c680eb00840d486e90dce0fb403a85b91eda02cc2f380f98cde4732059c0b3004201d44a981a303421ba437385b91eda0fb42e187f11ea228b425a844d089e044c55b81f7162102ce01080750dd21b9c2dc8f6d035611345d1407587da011401081ab035201d45b68b910b3e0524566407580ea0fb42e186db0166006c16580f9141e04640964137899a013a07cc0f9054a0b2c00d83ed0b861b6c08c8a09025b46c43f987f11d963d442388a7d145a14cc23784910832157478240f98dce1b8c8a040b380ea2f0408f811902262ec45698aff093e3be204cc6e70dca175c17586d880eb0fb42e18021035606a403a90c30fe23d4451684b517221ba4372811902262b4c57f9085016a3e840839047212e068c552865908ae2ef203ac3ed008a006c4009062809f1b9c37285d70d9d00860258021036a02cc0278b47144e01d45a6812d16a22aac3f98ecb009e02cc0258a2700ea2d341fc802101f22d9423884810ff20bd404c412d87f204b45aa80f916ca02a45b48abf0fe61fe476582f508e2120404c40a98dce1b94054412d87f21ba429283310a36144c0968b691eae16cc2db8b5d16ca19ac68c8a80825b0fe42cf801b0dce1b8c2e0902b0f5e1fcc5638ecb053211c47e68481227e2d9204cc01b01622b1c01b829901d202d43c18af280eb012c0278a27004206d45a380b301322d4403a8b55080604b4563810d10462bca03ac3ff12a617445b0803b1e5a1fcc3a4811502362bcc56380b50532038c7888a71026e04fc02d81dd14c6005403a409992a6012c0278a27004206d45a380b307da02645aa866f089a2d842e78b691b4e0b9a04cc0f916ca16741f6804512a600ec2268acd16c21fc43fc85cf1ea20bd45b48a7500aa2bcc00b8ac7053212747cb404f809602cc2e28099004206d451582210fe21ea402782b31ea21fcc07c8a4b0b3a096c51d83e9146e0fec52582b308a6293c33d8a3b1d961ba437385130dc614841f089530b2e28cc25485b3090a290c3f689f70bfa0e921f0c2b308a6293c515832f064a174411f8a4707c208641e6895e88a71b9c3728e9c87d31b9402883e91fca3dcc80f8a4e84b702cc0258099004217140da8a2b04421fc43d49067142e013c159825b149e3f043b88a1e87c328ac19783250dca08fc523821912d21adc4b1404f832e3fc41098219146e013c523425b84b60acc16e8fb9143d096e37386e50cc23aa451b8d15148d088604c804b004206d451580b30b8a19bc2ef859d01f2292a085c3fb147502a62ea84c90d9d026601080f9016602a43d487f104420fb401081b504b60f84085877905ea010c85085c50dd2) (q (ReplayFast.packedGroup 6 0x2e22025c077009502ce0598ee7036b06ec7ae8211147d02ce773809796fa0f945ba40418a7a376a012c025208a092401280410042025c0da83a5016637345998a2316560ffc49d82210cf102ce1248021075a3d740df88690fe63c0c7948019016628da1d6cbed147e2f2c2d383e70a650e960da824900821ba437185b11fc2189c3168671074a47245e543a5874a196c12480210dce1b947ae893f21ca06fc2de81a10a16249c3f986411e0642d454143a580420eb20dac2490082008437486e3036a16c47f086270cb619c41d283ad9656113459d43a583c229ec50987e714e506d601081b5074a2cdc5f68ab3179d0e96124802103c62cac22689b10443113c54b81bf042b1ba437281b78ba608e432c41b58042288c0f18a42812f09240108ee7037d0156010805513962cda02ac1e303c229fa020c021065e0c741038fe10f990096010804116662ed42d6802503ba015451f83f314c214cc0218bcb1dce2d6202ac32f04920c7401085a4804b01045da83a500822ed40108b330b5a009c01286e90dce144c3718521045a2f7402a862d08462a3c3db873302f60a04354822080ab2f7428985210b5e438c0da4041804a0924010832f0a4a0c7428986e3036e010402a8671206210fc543405587e2015481883ce80ab01542df83f10b3e19bc0108097045a202c77b81b310322c6a04bc0210dce1b8c2d786a70d52120414e8ef5158501562df83f10b3e19bc12486e9065e0c9437180970fbe142c21187f30fe23c0c1d681dd0c5a16bc02a8d870486085455c821b10ed08560138f0302f63b2c24d86e30dca265434989e10c761ca202ac59f0dc627745424041804a06dc1f8859f0cde0924010832f0a4a0c7428986e3008210fc103862b0ce2015400d8215079e16fc226898314e63b9c53143cf80422cec04b8a8280ab01545234041804a06dc1f8866f0dd21b94335804100aa291c33890d080ab0084511859f0dd21b8c2df90650fbe1fcc2118f03075a077431685af13ba292a020c025036e19ac1f8859f0cde0084292851b0a26148400d8939139a19c459d9065089a1fcc3fc90ad1d960bd42ec81f71ffe01542d7880b00820f3c57749cd87e2229249cc66b07e219bc452866f0fce006c1f8859f0ce224e483287f30ff23b2c78182f5093605ec2ae805501a201047738aa916062b5c4a0c06100623a1a49ccee717a519ae1248021037d06de0108b270b4206dc0f08a6f0cd62d348188a3307fe006410a466b8cd606cc519466b80422c9c33787e7141106de0108b270b4219bc0db8a3307fe006410a87e714122d320dbc32f04920c7401081b70b4b40c410341b78cde169451981b704920cbc192893b0ce206cc5de8b4d047e086449345a580422c9c1ff801912763ca43388f03177a1fcc2df850a804b0924010832f063a08240128b271772078c49e8bb5036f08b40ca40258a26149421e8021141e00942dd81b7084e0fc44e641b780420cbc124831d04121ba43738b3303c6109c336893912820f6c33c81b70b2d009650785130a4a10f4010832f04920c7410485a5004a17042e283f1084e24e40f18b4302922c6a2d2c021065e092418e82091666078c2138939074b0fbc1168bdc804b0fc433585a51436109c01086e30bc217743f980251d962b0c1d2829d145b12043174a1b8cd6169401381e31b49283e01086e3166e2fb433780270b5a0fc45078a1b20fa1fcc7658f03093605ec24082810c5d286e2e085c5008e05245ae4a0f97da008437486e70b762fec50785bd0b2d283e0108b370b5a1b8c83e87f313bb26544ee4a099dce2eb24e5c1e514bd26c60108b3b03c62fda4cac0271d963c0c24d869502f5264e1808798931b11cc27a84a892f7083410480611dbd0de61bc904c92e30c9c18c82a683cf07840f349638c5616c421f495f98820f9462246d78b662992002c6d70009254e006810492a3254421584271939254665484291c7924ae5ff8e7d1e79241e2bb8720907b15dc391479d86ca1564297879c8ee70cdc3b9460586761812166c271059920461b98810903b0c1478e48158ab22b02408c3051f79203e1d0839f03890d161a28f66901700845978b27090a2cfa404c02103891f3619787cc90030f941ff8c4885cf0b9c5e947fd8a6a11bc06888248ff70c741978021040d1fd65a5918a8fbf167c01385dc8f9b0084104407580ea46da3ddc34503ca04f23d8c021065e0c7412f82088f570464689479d867a3cda3ccd18b1d0643c23c1c57722691de627580f30ebd1cd639a838e8eef3b2486e4125824a1d443d2838e8ee70c041c746198c322b623b4c35b02951d6e25e8d768e9f1524255474984e60c141b982ec8e8711342278cde8e7b384425d8d648e5f097c76046e18ad2136a2d1c5a31bdd1b7e2b484dc8d7b37cc6ca81e919211ac61bf86de87ef078465443eba2ea0fac20083f71c6d19fe2b785288ce70fbc1f18c488cbb0d440be8d3f1d3517f62fe8e928ca34634526463f84c236a2247c7570f9a123a302c365071d17f675588388be31a3c06187588bcb01bc5f545a980522daa2d1cdff097a357228ac5c10a2916262f685f10485112609f802f0112016400784488b0704fc807808f001e077407284810dc1157601f8dac8a67011400c87688a1716842f044b3868e180429786ee894b16bc3798faa812f) (ReplayFast.packedGroup 6 0x166c07c40498b8a142c3f98f0300922a847a3903b151901262e2850b0fe21ea42d0804901f2066c5d182b9056e113c6058b1107aa2f4a096d0450329046601280210379042e0128021045606f2058c6e70a261b8c29086a90c5e16d425540ad8c5e3ea425540a9972e0a145f3409797aa0a145ca4077804201dc5918b3f050e2b0a03bcf5b050a0a2456740558042015458f8a6703d22e0203ac02116860a0c5754045804a008418e832b1736011440481bd00ea01dc153903115be00845998b7d065e149418e851b0a261b8c372852114f6081c77881e102ea24c449988cb0eda047408780cd0a7a20345ee8b090b0204dc4968bf30ab215e43f188211d1e16ac83d4077a076202203ac80900422ccc04b8b9a808b00840128077038228fc0588a3f008a3ce426581f9173501165cd8a3f008a00845cd831d065601d40549019055200e4074811f093a2f72054c199173501d65cd80b50331011651f8bcb008a00845998bb500ea16b408c8adf01520e5c53d40a980422ccc54986bf214101de0128077036200845998b9b16b20164006802b005e2b7c5da82590ece1ea47a880a9020e02b45f98f7500a204745e5909117b902b625a83d5099a2f2c5ee83dd1ee502a65ac832506560acc1778ff107aa2f2a03bc021166600945cd831d064a0cac584807705020aa41539019176a06c42d6802705da2d64026817b0ece1ea47ba87dd17e6114c5e5407780422ccc0128b9b00ee025e141903b15bd01de01281b1161209245cd83250dc61b9419582ed16b20adc4bb8975022e2f741d0858112d61e744b7402580421b9401280a900ee16842cd81f7163e29b459b4077825a009403b8211012e02a408581930566008405681490fe61fc47818f51073e06d40cb8b42836b008437284530da612d47b98b2b032f006416341498b8a1b8c37285e10cb61c7c1ce91cc815b02a401280770422025c096810b032602b43f991ac815b0524054802500ee084404b812d0216064c2e28f03015a1fb20a4c0970292042a056c02500ee084404b80a9025a042c0c982bb057e02b417c80210db61b8c372819713c206fc1ce89b9067a0e343d087a3104206d449f825d04d625844ed81cd0c6628343cd41b5839617fc283879a832f171401086db0bc61fc43fc87a905ea1d1431e81cd1676283400c817b1e52157419f831283270acc01086e516362d845a385a10cc6065c2df850b008a1fcc5a8845316d205243f685e916ba19dc31d89da82931b9435a89de821704b40548097004a01dc10880210dc61b940858b8516762d841ce85c50086066c3d4871f0fe2196c285410b825a02a404b802500421b8c37285bf0216010c0cd81490f522c7c3f8839d0cc6210c38f8677166d042e05485bf025a025c03b802500421ba429285130dc62c6c5a385a10032198c28587f31e0605ec794828103ba064c5318f9902162d720c9c077032604b20cbc021163600642df86630a161fcc7818f2903ba16840bd82810ede298c0c9c22d10361a5a0a4c5bf03361ea43f886630a1504b605680a9012e009403b821105f2008436d8a2b144e291c5118a07073a171433185a10a1611343f987f1146e3b2c78187a9100603e450b814900de01840da8001009a05ec7948a1f067e07741ea8a4f025a065c10f8193042609bc33b8a431f2a32ec01a8a3283271b6c37289a9133a1be431e838d0fda1e8433e879a825b0cfc0c982bf04e208740968642843b17ac2f4877c836b008451185c50a161fcc78181490fe21ea42d08f650336084c15984531f26293c7e08155143d05260108a230dd2149428986e31426007c7cc8f2914860774085c67712c6189a056c0a9012e009403b8211015903e611180491ec902b60dd8021168e2c7c2e280f90a1601643f9802f00523b2c5b8902514cd02a60128b7d021600945be839d0dc61b9438f802516fa01dc1088bef00422ccc5ac809700323d8c558839d0a4a144c33b8bed1f1609ac13280a914f6110c21581e910c902a629285131f26058c7d68a51011d025e012809716fa08b40a4409780ee009404b80a907fe06ec51340a9804a01dc04b80ad043a02a40da421d804a01dc04b80ad07fe08740dd8a4e843b009403b809707e20ffc10e8221037628ca110c6e70dc616d458a421d804a01dc04b86e5073a1b8c38f8677042207dc0dd8a4b0cf617145238a430bd210b43f687f2812f08440108b47163e025c2e280f907fe0fec1f885a10bbe28ac5bc8b710fe61fc40548f591e061ea45c68b89043a3f045658af7099613fa108c21116fa08841fd83a48443084411043a5845a2de2110cb7d00422c7c2d08b470b8a1b944ef85e30fe21ea47a88221202a2dd2110c6e700a20f2c7f884b50d6e41c45c642118dc61b941ce86750e3d07de01085a10b3a2cfa0a4c0ad17ba0ff4085c1bb147d02b60dd83ff021501de0128077029219d4056414996fa08b437386e91eda166410a8b79153a0fec0108b1f036628ac00c855d05ea1fe48158149171901de012807703ee47345be41f780ee196c37186e514d101de01281af00ed02ce8a687a280ef2e1403b844d16e901de0108b1f170a2df42df85a101661b8c0fb81b30a1628ac3f98f0300ee00640bd8b710b6a16c45c48b810cf217a434889d880ef008458f850b0fe6168437180270bba109c5c085af13ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x250c338813f0b02039456e8a4102d6019438e8573092508861ba80910bf600f40e7834b16b600c45e88943040a17b4110409186960cac37186e700420aa404887cd0b5e1a9c1a5832b00420a9c1ba832f0122081c60682a90f9a16bc00c86e7093e129c06c8943043f02a4205409186960cac01082a701860aa434786e9065e1b9c37183750456059c38d906101221a9c07080d9043e015414188d281231ba4195834b00420aa4371837504561c6c830858102ca059c15380c30d1e006419785250a36144c37285210b6a1a9420a843d00ae02440de819f0126015481684df129624243c287c9045a0a0e3ac8948845b233c46a8bb711a108ae1a5832b00420a9c15486e9065e1494373851306ea08ac09f804b011e090c11e8f6d0f0e16d421e422b8dc61b9438e834b06560084153822b00560712115c37506960cac01082a705521b9c28d86e30456035406c80b502d61a9c0af85af037a08e433c422b86ea0d2c195802105520cbc37386e3045a1a9c598816b045609665c38242845b0d2c1958021054e0aa419785250d4a03940b0801100da06f411c832b00420a9c15486e70dc605ac06f86a70b5e19e2115c0210dd21b9c110cf6d0379087e0258943043b3db411e421180420cbc3e682070ce2250a048c091181a466a0fcc78902a107de3118b0a83e7075c30641998c0606620f4c24b1ea9077e2758578839b11ec07e84de8397003c8b541b58d8e1b042cb41b189d628620ccc33d1b820e420cbc35b0aa2037484c419586ca1dca0c9c1cf047a3a9436b820682eb0d9419b853d155d05267f78150826f1d544108e931d321bb208cc5611ecd042e0f98203066503e620e80a4815317b42e8859681333d2424a86ae812f14b42bc40778ad2424a03ac5ef00ca1082022c3d30b221082012c421092900660128045004200640e0404b8062404a00cc025008a00840de8019063a144c81d80752062052a022c077004a00840e280770096025c02280190a4a146c19285130a420264818858120763bc402c816b0016440204cc0a91dce0264055c15501410266010809901562f4c59d85a120623ed454187f31e0642d2055c0210cca179c3f980ab1e062cac85a903114e502ae01087f31e06115c54b90b52062294a04ccb8516ea115c54e407780ee0062025c0451dce012c0d88f5c8097012c04c40a98dd21b9412d4099804a202204bc0250032008403b81c5003201dc02585812062140c197831d0042081c37486e70a26148481d8059034200bc2cb84b10b5e015449e404b9dce411402540778b020e847c540758b023eba024c5351049008e01783be8033012477380490032008c29085250042146c28990ad00ea03e403b86b309b6274203bc04900461484010851b0dce1b944168b4280eb008425a84b709722d0c04c8aee804700940228049021603e401086e90dce0c7428d86e5065614842d080770b6a40642cb82a70b7a175c2f184db0fe63c0c03a8987130205ec0d1802312da1adc5754075808a1684012804901f21b9c374810b00ee16d42cb85bd0bc61fdc3ea87f11ea21fcc78186e300420cac18e9019054e1abc24085210a36175c26d868f00321b9403a80971fca12dc00089d513a613cc79481a10a5e46744ae881f10562ffa04bcb9505062b5a03ac075175101de02285a1004a012400c810b01f2064401086e90dce0c7428d86e50656148415480770b62165c2de85d70bc6136c3f889d113be26147a8855f0346025c05589a7096e0dac166407780420cac18e8025055203e403b8b9f17f60a144c2407780420cac18e8025055201142d08019021603e4054809700ee170c7da80390fe61fc47818f511f3202ac08c8a6b15f604b605a906c82330a1408f8059149502a6010832b063a009415480f91309006608580f90092011401280210a4a146c2898521165e2e5c2d08119178e3ed43f98f031e8e2b6c80c8be701523f6c0bb8019003e28ec50a81b11fc22de40f18be0821703e40248045004a042c5d88ee700422cbc01385a10dce1b8c5e38ad11f6a0a0405487f31d96126c24086af0b5e122c5f0410b81f201240228025023204b42d0810b17222eb47da87f31e063d1c08f8ad3207628ca085c10b172a170c2d082cb1f6a1ebc51787f30fe22b3c09b8f510921042e2d086e70a361b9429081df021605241658bd502ea009c2d086e70dc63b2c781849b02f6120414086af0b5e122c5e741498b421b8c51b8a4b15a23ed414087f31d9628b424d410b8b421b9c28d86e50a42042c0a481758fe640ac4168bd88293334c56b8137022e2c0a085ccd303be168437385130dc614845688fb505021fcc765849b090240ec57480ad0d5e06c42d7810a826f02d40158446825b0084292851b0a26148459390ad0b86008416587af144640ec56141199dce0122085cae315962bac2e08a1a81f3011402483fb1dce0f945e34049804a00840e080450042149428d85130a42042c08c867704d604b481d90311de2110c02487e914bd012608581190cee09ac0248025008a04b481d867501f2171432d85a10a161fcc781802106560c741538059002605ec058807681f300845a48b1b16ba2d8439687f31d963c0c7ca8f471f322d345638a6308923e42024c025008a042c08c812d0cea19dc32d8049153211445b040498042012459d8b37152e) (ReplayFast.packedGroup 6 0x24fe0a7816f127a188c04380fd1e36110249ec6e3029e153c2b8812f08e614a449dc41d1db924e623985710d5e139427386b3139124ce2a5847306ae04bc05280690a521b9c01080191f0e13dc1e68e6f234524c604090d88ec3073c12e87608fa315c404f87d1170d24b601582ca924f03a4008807b0595235684080e891a3003c3e8c47b0fa11d861ab8760919f09e41e748cb884216542c886d0917b073c1308206914b22ac22f88be90ef3ddc199486982fa25c46a582ac8d0b05f474d820b0de62e2a31dc33b0c750a1675082850b6e073c0988381079e28743428ad5093e165a3e4c4770f91219605e81068d0f1a1c83a48478c3e183c2cb46d585c21a2436a48438b1e4272416c449066520a61359124904b13ec5b7481d8a6a44c240cc56320b920363738f1e8c7f0e040af418b870204c430d8351039e09840c5863f16b6129c0428ad517a20962405c40b1013175459e48038c36021c5d343eb84c20faa3ffc279170d1fb60438c228a030ebc28091848daf0bfc5a946038dae1bb22f4c6410bd10956737825483db180c0f647e98c3e2cb23f3c0bb020d1f7e1b2833917fe092c73b47dd95aa090a3ddc273060e2fe23a9c53d0ea6207c3dd88388f9b073c12e81f68f93035c83f47c3836a1daa3dbc33b1b1d1e7686780fa8f3711e45c14769966a11cc2b9876909bd1e2e365822c8f130194008428986020a223c3c55f20b91e162b890d902bd1df60e981d10fa10a1e14391308edf386c21f476d90f201a45c380a48bd307242f447638a9611cc3b1476788e6152c3b386a32172037c5988fe109611dae2b7847321b22cd489b876989ca13dc80a47678aa211cc35180df0ec713dc2564759845a1c923a2c4590ec6054a39ac47b01fa03546a747338f861162396c64922251ca620d8596864720843aa8e9306463a3a2f1c5690bc51be63518ea08de3006429446db9b7a0ef229bc1bb0829123e29b80cd091e3daa284c3af0a121a3c5b78e1b0bf617947a046d78d1e1bbc2fd8b6e8d7f037c74246b580fa020c00846af8ae2347234bc34b1ee11a4e09f913301d11a461358181038916665c3815e80c72cc406f827306a60c1c7fd82a700422c1c031859901f643122ccc273060e3fec0084255839e0c5c13c820904aa166233ec54b1dba12c2339c2d905b64252335c26b02fa38b22b0c561027114262a387591d1e030c4138ebd1a9101262778a8b0092209c284879f012d199617e82ff12f9150e2a186f48caf263c4f7869513fd190e12e839a8c7b100c272463b975e04f2319c61b0e5d189e1cf80908c4b12ec25b8d648c330754036460d823a3072303cd651ada12dc6b345af8b5e17bc2cb404d809a3fca2ffc111023a355a2f5c56907ad17a61b78e888bcf3cfc7418e7083db01cc0f68a4c80f3017403c45e388e613d426f45df87020f3a2eec1811ef916ae0e1802d03790b9617282df0665169e2e982391ff9169613c8e8c8b330984752458386b645fa2aec42b0b4e3e643ff8606836306c486e45339a66043462142c5866e0b12085c0210215147619b8992849b04c46e14225849a089203bc4f500ed07362b881cc845b0e0c11641cb801a072a285c3731039141e29f898c825b00c409644ff8a9a444203ac43300e9129e18e87cc893f1844592449d80422c7a14ac2950282001a24dc18b144112462eb90b2891704bc5e142c585f60b12224c3291d890b0e19b82c2888f09ec346442d88ee12aa1f5c1cf22590f7639a8578879f1b8c89443bf87060cca0bcc539226101e600f807902f10eb612786571fbd0a161ac8284874b0a7418641b18eaa1f8c0d843238d1e0c8a1cec3890e3d05de1838176872f0bec1c6c33d16421bb2144c2890622300a08cc33b02310c8e0618e848627156437f409789de025a177c35323490b362978fa2859715443b442c79b56379c0f08c9a857f349c69484851a490aee02c81be857309c476342b786ca0a26545828790521cec3b9428584c21862141cb9d0725064e1bd81cf048604bc1ab833304f209ec0c9825380f60204008422d8c921c22115c46108ca22920bbc19f1e390246048834b065205dc72340ed8a3a148c26d85810d71024604883751d2a25fc115837502ee081415685af01da182c51040ed86ea0d2c0bb822b040a0ab40e78b5b0b5e02440768577045a094c5e88943010a39ca129c205055a16bc3798bd10bda19c41918625170e021c0b5422d8486299411e40ed845605dc076822d040a3022116c375012225fc74a40ed86ea024474a897f04560dd40e7834b012203b403f808522a103b60bb822b040a0ab42d780ed06ea02440e78bd10c4a17b44a18eb315b903b6115806f06ea073c1a58b5b01222f4438c871b03162b5407689430102021481b8bc9117a211c34785fb0de108ae0e78e9a843b188c38e4177839e02441a5837502ee2e6418d833282ef073c0bb817d1cf505de018809106ea2f440e78943069617ec2f6803d16b605dc21c85b11f860872110c3eb0ce645da0bbc22b06ea08843108fc30b3202442fd803d1d2a0a4c74b8205006204fc5e881dd05020e241098add00b203941ec822d02ca15fc4c68103000605dc2c1876b0f16094c6ac8ddf022e37aa116c375044202445e88031039e18844a186711ce622ea115c1cf06ea0884310861f012217ec01e803117a2)) (q (ReplayFast.packedGroup 6 0x28b2335c17d0cd606f476984da898b02c42624a2d88e612b42578513080a28b433584da804b0d342a5816102063b8c772800f1cae1d8c8698bd7016200924e8c39904d201642398a4913a205aa530cedd14bf07440364a378baa101480484a8895700bc01584aa831306243294931949e1c7475086232206257451b86cd12623cea529cf3b079a104251dc1a30bb526762a486c50d9a211c0e186f505c2074c79d40ed9da611cc83780ed09b6069c51d850d0b263b8c35484ac8d0b09a431191031d423e341cc8a2302d6053c3428445041643244ce8181148d293e2b78ccd0d96293c528c95d146d293e0bf9103235e3ff2525c17f101d0bc619381d305e2291e3628596888f11e42234a3b8ae228ea51fd06f09b928ee07e8f77145928de1788279050928ce2b7839904d23ba40e14a2f9dce070a511c085144528b66dc898709b528ae7c6816b144f094c09f85a581fe1692511c07f010e276a510c1a70385111e3628446943f3ddc4bd40ad815a12b2507cfbb141d286e27084791f05285e23d8f77130d133639784cd0411284e007800d223e1e12507d109020528363738907094d2826010880e8c1b451c61d811f0c19281e2c58c8493ff148c4c349ef987a045c61249e1873e036a4efc16b07323e924eec1331df5276e0b583990f0927660be8b8b1d3527560b58155226d274e7698f8909c127462b8815f13a2070c064c0c9037927462b8906f1dce136a4d8cd2f1bc6043c6ae49a1841a16cc103499d81d2257487e49939ba6241a4c3c521222a0cca4c2c01104a601b24c0cbd70b2d25fe13880cb21e525d68548e6e92df102c017841292c3143c57c495d81fe0a124a1c35f06c221ca49ec859131e2312499c17d00ae45e2498c655093d23561a88b00910b175420947e981b241fa360c7010d811e2e352863c8edb15348b646c1893e06d2348c2bd0be2422a307c56f0f15177e1dd8085088114460e785de899b00cc7bf44c7805e3fb222bc985116110fe19e833b10951036099902285f711e448342b985f60ae206dc0db22a90a1614283bf80fe0042126c127108a032c442418983a608320abc6e5039e0efa07cc0870c46110206dc57702de036c4c380f901b615dc12681890d9615bc1c2899d0e1604bc37284730a9614a452481570eda0c3427b8059081a24fc34881b4881b24cc4b982610cf106262b7812f0dca11cc2a58529149206243b5806902ad09362bb816f01b615dc392893d1ce5036e2bb816f01f2036c1268189133a1c04135867883131cd44ce8357081a094c0c4424d81f2036c385820f918622c4024888681b715dc0b7857701f2036c43c8e73029e1c9421f87cd11a9036e07c857701b625dc0b7835701fa24c44ce820f04d60932206c67516690936106820b006e3dda107c99d020224c407e814f0c1e143c288877112c2319c1078503099a132c59a867504164224016840e841f0404332830d041e13647088cf10e02115c70e420f933a15bc59a84db0cea4054105908915e1036e2bb816f01f215bc372812f0aee03f43f480db099a130c59a87250aa2131c86f820f087e39ca107c0e9001610843e68ea12192194a06dc7e9126203f407c838506ae04bc2bb822b049a103436086c71286036c7bb8291041e211c392494392ba03a2206c93101fa40d44b78961005600e4206424d81fa15bc372812f09a213641e68b350e4a154429490df0ca61f34126894308411fa6498857705961c92307c35712fe052a222c60f0452160a126c7350ade093404089310b3109361ab812f070a073c5ad86e5049a1544165844512ea1fa459a49738be64482222c6c10d8e211c8b6897517ad10fe39a83850aa215bc1ab8087029e188c7508781088a25ac35081d3087e06d44c9466592e619923b6c56f025e1b94239854b0a522924392815700d205543b586af0eda1b1c1e987c91301055e4ce838506ae21e43c2893102ae07444d88b3492670d5c239812f1266447c034815509ca1b245eb84208ccb19944d049738cca25ca4e6c0ff0021272e0be826b1cf525ce18089729387082c10681ab215526e617f89b28313083410581891eed26c633a820c92fb25f44e18695137d26763058615036a26563388b34932736ec272498f925621f207cc0f908bb1174455498d86ae04bc1998bd7039e19624c3c73504a62cc24c2c8c30d2a221a4c0c57102aa29242a584f712663f2404f85991dba1cd48698fa90ec525fe498816e92ef13bc4584975864e2b92483c6210c22165a142c28500212336297852d116503e62bb88cd01f2241a4b7c15502dd25b60e7825d040d1fb613587ec919b021c2bb88cc887f053c06a878106ae04bc21f496b8c463a84745820e887f10fc7bb8b5a919b241c3118c670e4510fe3c0814f010e153c1ab812f17763ddc20e8291041e18843088597079a006421f88cd0885258e36685da85230084148494f86ca0dbc4a74961a1b23ddc036493180f624c24aecf1b005610422ccc3810b310126068804882af0d5c09780fd02ae055486c82e31eee01ec77e4045808a14a246ad11f11a9250e00580e8927f437c24f463d877246a2222c15521b20a167bb90ae81f3053c043854f02de15c43118ea1127a24fc391828501f2111428184430a3e18f422040f9a19208a47cf8fc71f1a03e476144458ae2073426f8f1b0889) (ReplayFast.packedGroup 6 0x74e0e881d30841083e27788f483ef03344bc41e9867207a20c9c41f230d00de5dd82ca8067063c01b80330595061e014892c81b7061c2dd802f037d034e0de8dcb038500160e78004804b036c012825f0c4e15dc06d802501a611740c9825f069a073c30d82090f6218cc04287190e260dd4462820f03ee412c11c8dd110b107de23981310ae22e1c199827d13ba450488e4193944618ca069c0db004a097c31380d30aee0ddc38e86e301b600940fb826d02d608a40c9437783ee036c01285770ade3334365864d130239ca170c4f71f9109b61ba81cf069a04c40b0880d043a1c7426686e30c4609b210ec1010d961da20fbc0db004a097c0e78577043a39cc170871d03ee05aa170ce73043a034c2bb854708e61ae40b5867f1276053a114c095117e231473f8858843b034c23980db004a0dd412f81cf069a15dc09885711ce608a438e89e1043a0f3c7508f7d22061a643a585b68453151c098847304be073c1a6867f083a268488b876a81a7036c012825f0c4e036c012820f0e1e034c7398ea104524324327911281a725dc12f81cf01a607dc73940d3a33e22fc46285590af21f843f1882b0eaa27f4440888d01a620fa136c6ad0e5d09a6376889081f324ac41d40c9925621c203dc87f0136216a012c0db01f21c4c49e80f901b601ec136834d0aee0ddc1cf80c900f609a427b80db01f209b40128571073e11cc335426981b603e41368025073e05f456e8daf00b107be1cc8858804b009406d80f90e2624f2012c57701b60d3407c826d00f60ddc012839f01933e3408080c909ee1abc89b8a1321020f343628e6f143d03267c681010ae204c400c8f81142642040e18ee721aa3ddc170402581b603e403d87130ae205844628269233e11cc136857713c207bc6bf89c90c621acc06484f713aa137c66880248193278406d80f900f61c4c0b088c504d2467c136846702aa24e476980c922f9119e06d80f904da0ddc4f0834d0032284c09884c5034e164c13f83331eee292c0bf90310416186c23344c584da0324525828508cd07be06d837700f605848bd84c51426038c845845c804b00940f781c2898b015c525426986d609a203dc4c501b603e438c826d069a15dc1cf85a702fa05ac51b807b229e3f3c1398a2b054e3a6c0e88bba80f705f456e8daf22d601ec4ec45a781f2036c38c820e898b036c07c8377142605841cf837702621c64136834d041e05f456e8daf00b203947bb893311aa2d6c8a78e6e8733026c43e43099e7a21f2176c02f078909a61b7887284ab1b2443b41ef9da645a20c4c253027e3a3207cc0db0aee39cc07c82550312029c134834d061207bc02b911f0b4d062612a80f91ce6036c2bb80a703de1ae402b839904d20d342b88b4f223e029450f8061043a081c74d81891052042a0f7c0a7073e07ba12ac0f91ce6036c2bb8255014e09a41a68373061205540f782ed00b107be3b181ee84ab09547c080f884ab006407c80db04d20d341cf839922fa292c5018f8921d6274412a857102aa285c27240f99ce6036c2bb822b01f20dcc1848f8d0d0a015c0b58a51050a053c36580d709891a1673980f901b609a418483730aee293c49884c58d0a1c7207cc22b130e39cc06d857700ae0a1423d800f0732288c4ed8a13029e035477180d71142087438e85831f3e03e426284e481f3101407c48a18ade1c3c3178a530d82228427249879ce608ac06d857714c228cc32a849f0e3a3a844c38a6302fa203a531cea12192069a4c3c3af130d28ce1cf8a3294c3036c501c269073e070a31cc6391405294e1d88621030216ea524cfa921a50b4e36286cd05a5258e4b184e0946f3d0c7c98206927f3aa42e78fd484ab0c2c56e400584aa00141994847839e445c0e787d7165a374c14246ad810a0dd40e7834d0d72288c0b587ff066516de38e8ea10a9a16dc356893f2116165c02c905e8327097c0c944cd873e05847c68101099a0bc4737884685e3069417844cd84be073c1a684cc93030dd412f81cf069a0e7c35c8981101a05ac4838b0a93431f5c36049819f1a040411c82f2843b186c10e425584f6069412a42d385a6260233fc6e50cfd06261a683cd1eee06244d0849f036a0de23a7c4730e9d06267fe8188945b15bc6664a2188f21fba4efc06920a926762c78eb0930f13dc5294847908e1c72414cf09130e20a2178c6cd05e50bb60bf8029040e082c1938bcd05da1c740d1861f05e11d8e35c847304d20d342b8816102aa1d8c27b82bd13aa137434085d5223e42044838a1e8ec71d8c4ce8a2f21a9267600c86cb133a1c723b1d17d0ec643524e8cf0714423e4c7a185931d3644e24b1c4790da121a6003849883df029c0f78269069a447c84085a78b4e1c743118a1e8b4f04042b88ccd0d962f3417983270b4e25ea0f7c0a704d2292c35c8399069a058488f80e514661c74750886903de3ddc1e748298d9213923b1cf890385146e23984ab00b113162b7821d17c507c61e6896281db175480440258e320e64134834d0d722744012850d0a32146c2b8816b01da274c41481bd02fa07c409f8a6083e3052c3b1825322363a32076c05702063b8c7728e570296434c19983b503e203b40de402593a21c4c239802513be137c68e854b146d0096134847313a219ac02b86b907320d34012816b13b603f40e886ab098a))) (q (q (ReplayFast.packedGroup 6 0x155c2bc87e30eaa118442482f100de04143c288a706da015c86d436d87023e9438c85710262132c261836d08120ecc4078785004210dc082436d91ee15e43f18755004a0e0420780570f0a0414037884905e323ac8cc886c80971c641a58273060a1934080874905e21b147e985130a4a43940258442859b11cc09885470cfe106c166422b89ee422c07a822a844b11cc1c08fa501fa15c409884f7044a0af407a878b1e961a742cb849107d90a4e0ed8ee701a508ae06c801083eb027c1c0813103e907fe3b6861d0b2d07d60e181c5045e060c8a841db8ae21374270847908f61d742d58b868293258c26e410583aa42ba07cc281006e15dc45c845d01ce05c207ac473216d039e1c087350f022e1c851878481031eac615403781f200dc43e824b08ba13ac1a584b50aee21641b680f30ef21414297853101ce1acc07a837304e60c140a488111c0e0a9c4a98021020a003c099915103fe1a8c040871d12062bd40ed40818e260dcc04087090a3207d4232890083eb2cc40fa8b39045507fe1828273069607fc387894683ff14ac47b814f052503d642c87790a5e12d408481ff0e321c4c07a8a0483ff1de4297845d03fe4314461870f07320db45058765106a1de429884b5102a24120ffc36d14161d9441a87790a5a14bc4fb870f13e237144fc41db8e260c141a5812f1662037c0ed81ff0042169c54a81f50cf1076e1828273069604bc59880df174201f40ff80210352169c28581db0b2241021ccc6b516610a4e0a58bbf0b2a2a420a4c0c306da155425a877901e614140a480e705f21acc7d08fbc81f303e445c4153949a1f6207cc9ed006e21f4125815310fa1c4c22e871907322784297829322f6422c34880df01f221321ccc87d0e261c644ed887d06da25dc1cc892882a71d9c0a983e0928f24ac46247678aee05ac3b38153128e14b423289d4928f25ac149c36d013624a2112d08b05260af20a9c45d0aee05ac0a980df211608aa0a9c70f044a054a42fd1a710bd0896297836d013625dc4944153804a0db42ad809b02a63a043f0809713e608944a349f59f8a165a4f6c24b10b1190e769864293c324ac46349db8a5e14b449589fa93b324ac4e249d5925627d24e8c46510ad092e125887c9367164c6a946978d2e262213fc68b04fd092e1258886927306f42d5913c91f73b5c1518b348963147c2584501830a4592125c24b0f8600da258c5470a0212c23e1c7131341020604085f50b4d00de01b889a8497092c01b884902c2226a125c03708ba1f0c4628bff106a1e7c2ab84650aee025c45f8719049622623e1c45d118a19045ff88350f3e0dbc29881df1afe19ae45c88c312ee1a448bd4355917227b450c87e30cd622ca166c3bb07721f0a125c355059907ae19c824b03d5205640a89af144a23ea391c1d1215d0b363518fbf0e4500de43e8887059a00dc49c89a188ca22fa49cc70b127122d63ef88b492d725dc3b38d22927321ac3ef88c4806f464c22e803706aa021c0a78af501aa3ddc4b547cb80523eb2166d193059a009445c8353118614bc22e81df07ba2bd43f1888f11621f2c49c42cda28a0d84461886b0a5e155c125845d059a3cdc347897722f60af469140f581ea26ca2dbc0d50b6d0f7617f855506be0cf429783dc8feb0d8c3fa49978a7a46824c3c9811895261618b90ba93030fbc1fd83fd189925fe01c83c08d3f02d47b7461f8b9e165a2c1c61f0d3e160a146c337051a0e3a4bcc5f31ed91f4e79d8fbe8c7b1f4c1e9463b883a00422a8c69f0c7900ce1ad85511e3200ca0f4c1e91e7914ee29d863a8f3706d43cd41c98392092c860492da11243ba3c8c53f095904de1a481368be305f474d89d90be225c20ccc53903310a363c8828c8d871b0c384435986b2187c2ee48cf839e0dec46747d38ba23b9c120419984960d840cc435186a224b207ac4eb0ab20dac35b80f50a0a272207aca2501ea1f4a4b6c1d500210e2e1808337071507a674181e892672eec0a5429f8d1e0a7a0efc55503bd174e097815704f224ca091c3071e65020652a86530ba6142a01bc00b010200da06ec273060e3fd206bc0c301ba035c09180ef0b3102461858090927b4374424493b83aa1d8a1eec4eb07b924e6139830702fa0a9c7ee8aa692671d845c3825e92630c9c18c82aa925f1adc447492d82fa25b2487c8b111ab3dac42448a184e60c1c7fd80fb14511f4e35b87d29103058442c47d98fb2212a43bca25111d1de61b6877890e7190448647538f421d4c7fb483f8c6a2fd2307c60f0e491b5e1b186d690773d7c316472788da1c9a414c2ff111d1ff619c833710b91d260988f8d0202169c11787488d5b25cc35684208f630bfc470476984ca191c7b4476386f63dc2364c2ff12291ab60eb823e800b00840024697932e1f644974685836a08b2335c7550689193608088108bef17dc210418d8d4a03840c64643947e136a319d0cb1705189e426807310dd17de2fb833286833ddc4c2429f868225fa148c29f052116de1a88e568b4f0dcc34b44ef867239e2266c4e90ff90b7e16f8ee4898b009445c449b880a411212fc1cf0c8505de1bd81768123097c0484467861618ba04cc5b501310846192821083f30d8c0fc437784ca126a12cc38104b10ad61fa82b485970d841b28363121d09b61b0836510fd08a6297833d07b9) (ReplayFast.packedGroup 6 0x4432134c3570ba5013e027826884230984108430f8b1e1e6a182c5930c650bc609988ce85d704c4288427f817e09fa16bc07f0e450b4e1ab814f0296152c8448206856308e442342ab82621f42152c693000d0a4e16b82d284d30c9c36a422b82662342108c31d0421089e113914b03ca3232113cdc907ee37ea09bc727026d08961bf82f683ff189c45741d79a3617e20b5c7bb111d024609a893a80fb15cc3ac404b84ca1f7201bc04b0aee05bc03e8281012200da03ec45d02d60a4c03e84eb117225dc06f908b22f501f6149878103ae14bc03e8281006e099c0ff855b0af21f843f18821044e0c1422a83050e2604bc1a582251295089e0eb81ff0a5e469c4474225a33a1a3c11281cb12d907fe025885883af01f40bbc719118505ae2bb804b02dd01f603e845c827711dc3f4407d850200dc09d8577009605bc35c816b1662037c175839f074205dc38e81d700fa1e040088f79218a1ac408441d78a8e11cc2b7867f223a106c352869d036a2cb41bc4177966201f43c086a322d504ee0258577200604ec14080370aee1ae4025816f073e0d2c387816b0f0205dc4bb81d682ef0e0c1398483033e05dc09181d51d0e3f4a0ebc04b0aee04ec0b7870f03fe012c0eb81090aee05ac3c0813b02de0e7c387834b050200dc8518b7f00222eec8b580c10d062efa079c0f310b1075e09d8577009605bc38781d703ff02542ab88cd10b215e4494885f0fc60da441089af096622420ebc13b0ade15dc025816b0f0205bc1cf870f06960a0401b83830dca428c0eb82a517762dfc7e98f2e83af15dc025816b050200dc8518781027605bc1cf870f070608f41938bbb22d600443478e8d01de27442ad88cd0af21d7c3f1830f06d22084134413b809615dc0b783a10aee0bac0eb822b00960a0401b816b0d721e0409d8f230555075e1d085770e3a0bac140803706ea012c185816b0d721e0411381a103fe428c0ed916b03ae432a113c04b045615dc140803702d61e0435c871d0a9a0bac2ba83750696089c79180111de607544164227845622e414080370482012c395822684570e841408037009608ac2bb871d052604bc15881ff86ea0d2c793823903422d6c0f981fe856308ac1498281006e15dc38e854d0f020c2c0258f23025e0dd41a580111ef207540a5829103790aae1a5896d0ec50a4e025844a84570a0401b8577009605ac8518781061645ac2bb871d050200dc350869b0456300412081a11a3508ae2bb804b050200dc0b5830b05d60dd4152822b05250a961189152852708f419381bd054a3a34008422b81de089e025863108ca215c5fa88c0844b09cc3b18021055107d60e789cb0c160dda0c6c327063203e20c2c3e71c9105662878dba81f300b48ad40e183063772025c04b08b9018e0eb824280972684140803704ca07d4070806304e6012c25a8281006e15dc0b8839f1452055407c40e183ea26841408037009612d42bb80e102e21e045988159170e405c86240e187021c4c1cf86d31ef606140aa90c5170e03840c6818315aa25c411f81a121ca27d20c2c34b0ed24394112823d048619147b686a5030a43d2112c3270a02346a0fac9a1050200dc1c08577044a027c0fa8267044e3e2c0ed817083eb0a0401b8225013e07d44508281006e08941c0809f03ea1e042bb8161134204c41a98b7f1e9608ac5c381551776030423e914902ba012c25a84fd05260aac390822d11f62d5c76782af037219e420984390442225444583dd11510aae30b867885271e045bf8bbb06a645ac5df86f30cf107d61408037044a15dc0b8839f13421c641a5804b096a13f40c5838102620a4c0fa822f03422d6c872867883eb155425a89eb11ee15e43f18281006e08fc1938849146a07d2149c3810262191c119823916b6034c5c78ad4844b08941408037134209941408037009612d42bb89a102b30d4c1c0816102b221e43908fbf0d421a6c131cad504861da468d415982c23e2c85187810a9e0d4c1c0813102b203ec3f38f4b04562eec008814b017a14a403a86788457192432386710eda1c82112c9a1050200dc0c5804b070208940af850d0a3212d42aa857702e21c644f588f70af21f8c410875510920bc403784430bf620e40fa42258096155425a89a10aee05c438c839f050200dc1a5818b01f21f9c736809305561a3c4f588f70af21f8c41088491d1e07d61aa886c83b71e048a9413b82ee067c7cd824081f3098c185834b04e643dc0cf839b04820754817879c809722e4025845d0ae203e414080371342099c1c081310276027c11580191e1e106c1858155218a2e1c0708183056225c4352869d15aa32bc2cb413b88ba012c2a380f913420a0401b834b0ae20e04098822500323c3c20e841b0f0a03841dd8ed10d4a1a743b4859680972684140803708ba03e401282670e2615dc185836d02aa012c09d8503052504ee140803701f200940b089a108ba25dc38c88f70e260db402585570af21f8c41087e11056055404f830b0ae2099c0fa805716fe2e1c7d6847b1d1a030c09d81db039a126c35984410bf60dcc461413b91ee15e43f188210eaa1f8441580250812101c22084e50bf61acc1b988c713920c3c1b5813b11c50dce47b86ef061e0d1c37e894a83eb0c2c1a58a0903e90db6140803701f2268422e802502c225dc38c88f70702)) (q (ReplayFast.packedGroup 6 0x45460844f3861a139a278c9b10bfe343c08b8d2a83d7324c639811118fd032e0f580cb11b513ae27583e507b63912275ce3907e23952273c62f000e093422b8d3489c720a444d44c589ea01dc1718d1c89870d5c870433f819a0cfa059c33901660e3a1c6c539071912fe25f8e0907f6382a25fc3ef07e23862259c30d1f9d12c6711842b1931126648c89d912b1124e2498e2b0cd23892249c65f0cc6388a241c6210905124623683e518ad120e1d88fb688db06141fd83e318a506161ff83fd030911ae3128e1686ff0dfc3614465896e12e46bd4461862a3012196c32d07e220021ccd089055e16c41cc445d9c1a10a464d44558b6a150a225c63512d10cb619683f307b6314a196cc4d07ce38da09bc32d0ef904a629e86dd02521e8409b87a288130d9458c440788e611ec07443f789a6232c29443ed86c62eaa1efc2670a51071e2c581c681030f7c040811f023a306a1efcc271ace046c68843dd86560084153439980720f121cbc66d0cce19bc7344317862e3bfa1bac56502a107262b181c8804b0094479436f804a195a1b5c02513c90d86012846a86b700942794355804a26921a7c02512350cfe012898a8637009446e42bb804a22ea134c02512c9089601289d682bb009445140fb89f612ba002c19f222609740028269044a0d3c1638357069a0c7418d81cf1d36097c4b982bb013e2e1c07d898506aa06fc0c0833f000e02e400ec15d003a05c21aad113000a097413482c7033e08941a7825f0576027c07d8985062e28a40dc8a9f041509ee209827b081d0d3e0bf8057037d0aee002911304ba09a41638357069a05a2112c00504d2444c12e82c7044a067c1a7820305750d3e12e800504163c2c0c0826922260b1c1128357069a0c6c0e78e9b04be0c744b9819f02d205c40ae809f170e03ec4c28fab067e001c05c84932355089612f9113000a097413482c7062e05fc105819f140e3bac1a78a9f04490d3e005901a867f173c24c85a5165a1b3a134d1130ce209a213dc4fb211109a612e8005041605fc1bd831b039e444c1348ad5101a0d3450e82670e5a09ec4c6825f12e61c840b48b870ada11f4189c57f0a5109a630a9126800b097412f8061062604bc1ab8269067e1774002426986260d3c12f82691ef10d3e18983438e3e059c38e404186ca010219fc5fb0c2a00f4002431384ba097c0cf80611efe290488342c7839e448c75240d78d96035a14fc6c718c90a1e771908a84e32b5468d824284cf1b9c374859684970c546c2422984d6186c881420f804a28020f9cde51bbe0f7c6f041df84920b1c0f181e5191106c675f90be834b261c4c083ff07e638ea0cbc56f06a906561ab8f7704a6081a0bbc025124104ae29a91a0812f24bc4624049804a26b201bc6b71229009601b8887004a0654095845d09d619aa012c097032a012438c802509d6117445c897721ba1d5c3c9917b111e0a7c15e403382060522012c033041e009427584c508ba23f4469833f09e223b4470827105fa065c3c7828a8093025c1a786e3032a139c0bb845d0a9a22e44bb84ff08e6012409881010ae214a47e4841b0d9a291a0cac195050d00960128904832f0dac2ac882b0dfe18d447f41958ab204ac29887770af105de0d8812b8066212204bc03322a901262258033806600dc443403388ba092c0248301012e099c16682870ab20d940ca87a30f4e20843cf80330a5e08a468681df09ce1a3c45c84731dba415a019c8c3049611740bb83eb00920cdc1808389006e15dc01982870ab2065482e87a10c6220ac0f98e6b0d66025c0cb812b062622e486b8267059a15c486c81a521aa0c3402c8ee703810c4e22e817704960124143855906020cdc82e863103e6025c0958197032a1e844158e6b0d660e242bb816f059a21dc0d2c38101f6069475387ff05ed025e0248287032a1e9c3cf8559012e22c2166c09f2145099e3c1804882ef01241c4836082570d6c3e940498092220444d40498626092c166889b02ee0a1c1a1804904ce0dd4458852f08ba092c44791a70256139c8bd881f0c050c4e44d828710c6092a0bbc89b02ee0b3644d8161050e0094125885909c62fd40788863111d0a2e845828b057900160e7837b101a2b5413081cf06f620341b981a5000a39bc104424b90fa0e5c143836f059a092c3208313105e1d5449e4397859a0584143836f059a092c3208313106e1cec0ca889a86c3009441e42cd90b221f44958287918a009601b8025110d035e4e684de80fb0d5c1298ea4804b009438589a0804b0e64461804907ba01f43e18577004a183c458845d07ee15cc297812f0dca3c3c20e83ed0d1e0e5c447402580920fdc22e854f025e22c401283010ae60d0c297845d05021b9410e8f0f128610741c78287059a1e8c2fd88210dda1a3c220881b1da101f61ee8573118601241a1852f073211743e186e50aee22e42aa84eb03be1f843f187e50f9e20843a886ef0dda17ec34783f706020d8443e807d0d6622c42a7812f01ae12c4294846d08ee12fc07785990106110a1fbc7c311350fb623982cd0cf90f8635a8ba687bb1f0c3a343998f8645521bcd0e508850dde21c90ae86e7098475a41f7862e465a0f5c0cb03ed03460b981ea8197032c06888e486c30c041b0822886cf253c4ad836713450db6495899886ab1c0426f434b9e92) (ReplayFast.packedGroup 6 0x10e4219843b0c26185c30480f9114e04c42b88685010642a427c87208107184c0b290e4804b00940418ed501f2229c1c082bb0ada03dc073815f05460dcc7d685810f96436a073c38100921dc4151826081070e0458982650cf20cfc07683eb0a9e0b3404180e70f0a0c340a2823902c6091437a872081db009407c88a716260cfc1e681710a8213e42d481e5093610f420e8011011243640e6818b01da21a436841e581f2229c27c85410262079420a8453086213520f2c3cd0ae204c42a084f9039a16a420a8599076210c426883de83c715cc76b822c804b03e44538265162619e4323802503c60aec2b884f902aa05220f1c57101f2229c13281310576150427c840b076210c4131816584ce44ba083c4f90575009613280f9114e19e415d80250ada191c13283810262057c0b1858103ca2cf45c78a0d086e098c23e8106804b03e401282bb02ca15b432d8265162619e445c86d30426027c11c82330b5606f401081e30cca07cc0fc84b7097a16040aa8d6683f305542c0873c83e7011c7148dd70b3646cc70b41e384ca0e040c5915303c900960f182650cf2191c3228b13004a0c340c5876d121615b40b181e5870201240af82390f962d9c0df4049968239b404440258da605940b087190616119c024800706de00946a041e381f2229c1d7840b031b13ec15d41858d7a061464581e3194506160f081e51b7d060e51090e481f30aec2c082bb03f205941c0830d0e2e15b4388826503e60f640aa8229030a3b9c1e9850d0baa0c9c18c85e3039a453c5c3818301f206fa0c2c3810292347426e86470342453c23d823f030a06345c3422985761c441ec83d10da622e41ec818500b200bc04b84ea83f307e415d816509c507e615d81f907b201640178581097d07e613283d9145e07e44af41f384ca0c6c1ec863d08460aec0b284e3065a01648188229005e00b443581f308da36cc0f0831319290cb61ec863d06590cfe0b282ba86370f6431e82bb06360cb62c0818486370f6402c9031036600bc120867108810c4e2d683db07e232846f881e100f10c162098185114d0b2622e842719290abe207832d114d088611088a6853f01a4008422586a624ca0fcc3ff07ce384a0d8c1010d5e2ff489b41afa216446207ac1310ad61b9427a8f0f01fa03d431d415d86ca1dcc3d0882b0602159c28e8a4502ba07e20b7c3bb21b1057607786b30bc622e20a3c4ff18ed0096012833f0635018e0d984f705b214ac0d381af03560574209841509ae1344031832b0dc6144c18e8525065e099c2d883b1076a0edc2da84a7028e3b8c08182af23063bc402a824d10ce21b442e869515d1051e07e90d9170e01b404780f782c60aea038cb4500ea1254742406385b205bc77182bb0366057420980f709ee134426b841500c610dc1cf816905de0c32031c1b302ba104c27b816f05b2040c7918ee30576135c29581ab035e069c0a38071001e15148d2840d062a018a0a3ca0f028e460c0a2840d00ea3df20b7c2bb05b206cc0ae841301ee13dc26884d7082a058c0d8816f0b52022c032831282df13dc0ae81b3082a104c26b84d105b203dc15d81b10a56069c7d381af02de08942d8815502ca162414f85871dc218a214fc5b10b121c5c3168b730619089627b815d0366105420984d709a20b6407b82bb036214ac0d38fa7035e0894005815500c60c4a112c2d90a5606ac0d7820b09ee05740d984150826135c26880f7057606c40d3816301fa3e9c0b782f921b22e1c24890cd02ca1c5c31888ab044a226c19d829790322312112c84d11a6212c42080b386ca02ca0d8c3b30a8210dc3f7908321b1018e21085f300c505760d9829f1dce057427b81b105b205bc17c822500ee05941824225836208940c880ef05f21acc14b82c90f2a1e940b287b711290a5e16c89a68363089416c816f09ee064407782970d660d3c48981b113510d3e17c82c90f2e1e543b287a5069e0da41ba434f873e1edc48b422585b214ac0d5816f09ee064407782f90a5e3eec0818297001e1acc112834f119223bc29888de869f059c18690091bf908961a7822506aa14c62b38b631e7d14be853815c8a5706cc0b784f705b20be485885d90bae061414b857109b611cc1cf830582ba058c4db88ed060a04644e7430586be0d944d44297820602f426d856902b905be27b82d9052e06cc0b742978ade353432181b5817a040a0b7c4f70a5e15bc1c1816f026206d41828413082a2c4c26c87090462192c14b8f6d07622292187c3b50a550c1645383d9053f3b9c0c24297861e0a5c5ad41b589ee05bc0aa852f035e0e0c2c481b50b6206920dac131070615bc14f86e5036a165c5b98995061e1a0c182884282df14bc16c84f706163eec7718103017a1b941c18bd10266003c0b7856f0dca05a479082ef0a52023421881a5834a1054453452f873e0b6418644f79daa06cc20984f7114d14b61c18eb689ef06cc0c242638702098a076c57109ee0b8415e80ed0d5d14ae3808f7b165914661c087848a2301ac199426184c23b6a248c1d5219a01b411e8ead1d5e25e2236c46d19f20f6c680446d87e20f9467b418588da06142488c508a1b3bbc1e9430386063662285ce010cbe380a0efc1df191d1416338862a8a0710a48128d4706c1140664b8c81022a305227fc4ff0236044460944ff98de)))) (q (q (q (ReplayFast.packedGroup 6 0xd1442543c1840631621a4cb0b02d10d1e1a4834711a50ede06283a90f210eae340861e8753173c7e3437586ea1d6c73343a786be0fa21cbc53f09410dde72182031cbd061611382e503090dd625c84b71b010dbe1ec85e086d70f641d5436987b20e9a1b3c3d907510d6e1ec835a86c30f641e5435587ea229a1a7c463114d0d3622d88a6865b0fcc453432987e2229a18dc3fd114d0c3e27688a686070f9c45342fb87ca229a172c3e3114d0b161ed88a68587100445342b187fe229a106c3fb114d078e12e820c8227078c089414b825e052a150ceef07ad0a4683c8302826f0cbc09b40d78ade035a13ac569098909a61f88502809f0ca402741f98a9207e212cc95706cd095e269868684970c741ee422d8496270a106c3830561081603486ac84070fbc45342018b4612e425b8d6083c711946ba84bd1cc106a672c8e4f1ae6138425d88b88327356c2d184bb1bed044e6b88e4909763952038c22d117d01ae2fb852880972d7c186403b8bb216e401d90eb03520084773807103e6044c15d8f8503c6100c0258ed303260f1410085ef0b2e0f5c21084470d8a01ac34e909505ca063a100c34f0a51064e7c283d70322165c20d840d002207641bb81928323111c3628f49212a10744e64071809617640c886530bb2064415d804b00e106460c882bb03c616e401d8f85004243ac0258ed30226176420d85ed0bea437c22183d708f63e3414286b514e2169c0b441918576078c2dc803b1f0a43ac02585d9078a06441a790de8323194c038c7110cb1012e0898021007643ac77384030b72012c10083c500e202a423a82bb1f0a078c33885870e1a468a038c021007643ac089804b0402176415d81e3032208140478ac500e20f5a0c8c5b9007600840d48113009608041e2819f0bb20644101800f03aa096460083d7041a2cc40b4420d83aa300401d800f04b20aec2dc83c50206178c359889b111e0b1444342038576078c2dc803b1f0a00848758113009608041e2801108ee415429442018bb210e42178435020a0aec17d801080970aec025865b0b7200ec87581a91dce067c0f984030bb206447c281e3041a0f141eb847321be193c38a8197061e03bc10082030586223a106c1a9022607cc11b8231041a008458590a303b629c2106c5d907ae078c2dc803b1f0a00848758ee70806012c32d81a90356044c0f982370462423c1068a710522095c29484d10101095e20d841d0c9e1e1438a8168841b0b5c1428785081a10c439781688407117c44b420188be220a025c5b9007643ac0d4811303e608dc118804b04020aec45f8f8503c61c6c0af81690296063c1ab820c8403012c01085b9007643ac0d48ee7035607cc11b82310806176484780810522063c10089dd04a6038a025c021007643ac0d4819f03e629e4101804b086e1344432404b80763b9c1d785b90352044c0f98237046242bc15d88bf00221c5c0258f311ba64434150862e840700842dc803b21d606a477381ab0226067c0f98a79046e08c4109840307b2176484783c5057622fc7c2804b0c8a0f5c79884751ef608ac294818f00fa427c0ee80e30c1a080c38d86648407095c3c687c71b9e080a04ec03f0139080e2588360822706a41348239022607ce33c88bf072e0c6c28541138bb20f5c0899089086a09a41178235004200ec8758ee7080606ac2dc85d9211e083c196851703e609d40c78203132509d613a82911d190cb621a842f004214a423c890714e20a4404042fb87ae078c2064269822642240d58021007643ac2ec85b91da609a40bb832d085e3b5426a80a70ae22b8429482fb031d0cb62dc8ee7022642241348177080617641eb8ed30bb2401417ec15917c6110c26f841b148d09a676985d904d203fc1eb4269807643ac089908900421764008806102ee420c1eb820f89a2135c3f741778a820aea089c021007608a41968497022602d40f94113865a125c1148021007643ac77383af080606ac2dc85d9211e06a40bb8239046a08bc0cf8291031e044c0f9d0eb002201a415d81e30a51044e1488021016e27740858201069a19e4107811303e60bf44c8420f8a02124c4f3842b188d05de010803b21d608a419684971dce0ebc05285d907ae02541e380690cfe14a42a981e30ae20dac0bb820f04d2106432083710e890cb67738403035617648478081004200ec87585d91dce100c1148155069e0cb217ec30105fa267a114c53f05750206040822885cb080c172432d895a40a4196434f88e60f5a196cef30929052e1a9829102950c6e33186691c09078e2ec85ea8103078c040431391360c04443430b9966044466042cd8a46147c26a84d105ed098e86483d2848b03344df422d889618dc31c4229810214cc0888115183d07e634c8b2883e719b43338d7d022e398a089c9ef023e044c6ae41e588d2229a0f1c10f022e044c610418b9fda11541e041718a3e11ec52f801082cb006c2cf83f9210d03e61e488a681db27e434a899881cf025c45c4025804a01262b682ba804b039c01284390c3603e4453838101da0aec0b18049082a1f2c0af40ed81ce0cfc0128439086610ec30d86130c2e03e4453813101da4394133852908ea13f41c0816300920f5c0af87cb081d03b62c08647026219dc3908f8b045a078c29485d7055e09040148b8708ee13f2073c33f004a) (ReplayFast.packedGroup 6 0xb7645c81090da60f2213dc00502ce0c3400d4275812e1cac6b640a985761b8c2a28569015207e6222822b124d062e16e82ba81530aec2b486e30a8a04bc2c1847303f2434c2948597083e3b7200dc25d0385001600282f106f604bc0e783cf06ae2034889876104be09741ac80a9124e0aec178876104be444c3e6825d0e1a1c5c371812f039e0dec00d82a11f360bcc1ab819503720aec157827b031502a615d8357208e25ec49380a904e907960f288aa844310441104027804e336a002c12f039e0dec1ab880d02ce001488983eb0fae2cb438f440385761604182401b857615a400d416782ce0aea200c1bf1da60c121ffc2d70f090ff63b0801087f701a40308ecc85db16c417643f988de13a424743f588f61b7a1f9c86b132e21220a9c86b02a622aa0f2c1e5117d0fc662e820d18c10fbe61b917087cf45c455d8850862f0c5c18d820d14790c5e18b8a3887c7082c43543dd97ea23121edc10d19050f66456884b00e621b21d4c203041a37b2123c09f048d0e7e8b082ec86cf13a4458406b858201aa100c6e50ae614a20c9c20103250d6e2a090828677254c02c42238b96088a196c87d049e22fa01fc03f14210c5e1588bda860732dc2288d3c85eb0bd4196832918890bd661f82b11c150b762c081a485b314244de42c9866e1fd2161cc590606392a160c5110a510ad6196831b1c79032e065800712fa34d214fc45d08560b2214ac33b0672234a122c24511cd0a462f285f0841f202c59a419d89f60ebc3e481a500ae1ad40088f4100d204120cdc31520650596226844f19e505862a3876e82870e04130411f88e604da08dc53f14923a12067c061019e029208ac08702d1033e01280a2818f22f418a826080b7016c10682e51a01016e67f82fb1a09010e014802d062d006e29f8473053e14a200ac701090d000e0018c2f002a35141e581151b2d005e81e8360802b366400d80c7002e1fe400a8042802f006c00b8003185e0f2c6cb82c3018e0ebc24e8b1d1cca43fc2ce859b1b3e366c209820f085e10d483b8a790521005e00183cb0b8a360c03181c4802b000c61783cb1b2e0b0c1d78017002a016c68b404385ea010c6c18003185e0f2c6cb811f00c63642021c003185e0f2c6cb82c30086284200dc0c70846000c61783cb1b2e0b0c6c9811b0036167c7a28ebb06cd031e0018c2f0796365c16180c71b26104400d811b1e8a0ad43d787f31b3e345c76584710902033c6c1804302c9033e0018c2f0796365c067849d163a0b64852829d1e263b4c3a585710702362c00384d1052a050c035411b80060f2c6178d97058610442e08f311b41031e0018c2f0796365c063873f0236345a063c003185e0f2c6cb8d9f0b3a031c067c11f1b21031e0018c2f0796365c16180631b06010c2e28e650fe21fdc3d487d50336046c1598d1700723c4c77184b506b6120407b809280b73fa4643400380060f8c1ec805b05660ea42028d951b32170c1e58d971a8a2a8c3e0877b03663fc46c1400380b60acc1d483e307b210146ca8d990b86000c1e5806305ba360c6d0805106c20b043de87c10f7e1f143bd87f90d76067487f86f7042646ea02dc3a907c60f642028d951b32170c01780030796365c24e8b1d02c2345c0888d4500c60f6c6c187bd0f821efc02887d50ff20d6c2408489018e033c6cf87312322016c00880bd21fe196c3348d9b0fde0e7c379857d0e4905861d483d9005e0f741f38ee30d56058418643e787520f8c1ec84051b2a36642e180030796365c6a28aa30f7e1fe445c84e1100e401c6cf43dd87520f8c1ec84051b2a36642e183cb1b2e0a746cf83e71a8a0f7455143e787520a746cf83e307b210146ca8d990b86000c1e58d9700c6360c028836107bb1efc3fc880687530f8c1ec84051b2a36642e180030796365c6c88117023a351468b83db016a1ef43ea835b09023dbc1d480f71dc50ea66c883cb1b2e047468b81171a8a02d41ec83e31b32000c2028d950b860f6c3de87d506b612047b78143028200bc7cb8fe90f7e1fe43e28011056609cc154873f21060b042f683a91b4217242c28e6487b7000c1f18361089e11340288cc91b3a360c11c8f0087b30f2c1f18d9307b2321c20583cb1b2e36641ed85c50b82360c6d081b31e621ee21edc3e31b32000c1e58d970f5e3d1468b87f7027e1f541ad8481090a3fa40038d9f1a8a0a743d943d99b260f8c1e58d971b32409476587f321fe3d1414886690b82366c54f8da08007000c1e583db1b220f9c6a280631b0612d41f883dd1b2a171c1518d9c80070f9c6a283e307b6364425a8003080a36541ec8fca87bb12d46c983ef190e0fc46ca82a307ba36621f8c3e307960f1c20543ef87ce351425a80030796365c4a08d170f5e36621f3c3e30796365c25c8d95080a42f425a880887b712d400183e30796365c1ed8d95080a0a8c6cc8d931b3a0a4408e85bf1306345c64389411a8a202c85e43db896a000c1e583db1b2d0f661e58d97096e12e41ec8da087cb15a478743e38796365c6cc8355208a364a1eec29113050f6e25c8f251a890f6616e8d448797160415d42c1889a3672111c04d0582205a10dc5630bd1086611182190436085c6aa4219997a086466242239aa2357c1118cbe8793181c1e48e11097a38821e4c4b908d50dd619d856083530dd40d443459166)) (q (ReplayFast.packedGroup 6 0x98c63140799a4232dc69b807918f1096e87c901121f2096c179432988e6460217bc955126a1f7c4da422397fa0bc210bc67b044501e62d681e100f1079e10b81e6853b0fec1948dea83cb05dc76c84ab1d0d011688684470205010e02283d107960ef402186f303420f2c2638ee707a6281c33b914f136611cc0e29163053a06f203cc42900f1034e0f08db0815732741948ca681430be40de404387960ef47738dcb079606840f2825504f619c433b83bd07a2016481d8043098643a41e94043877a05a41e980d3207640c42ea9069008619747c6830c8087010c8188372808702ac05080592062010c0ad903b01a60bdc32e830c86e722f418a8372877b008c0d2404587960b1426384028047008c1e8801908e609fc6de897f0089008e1de80230b160f4c182434d869a22aa18bc2290a350b1618b82c4880f286c1e741d78b2e2b540eb436b9d960daa00ac27f0a3e42542f9801509b90e5e4a888aa862f083417282031c6d0ae64d589bb11e2278c4f482b9131101161148397062e002c02241c18382063c1bbc26b00750d3e1a788be826b05dc09a8ea2838b11cc06241c386ee08341948e3e8077070c01d81c4838307040e282651da50bee203820d05f63932203ce5d05ca394a1fdc3a91bf10b161628e3505f638ea162c2c50652392215dc3fb05750fd61fa82ba87fb209415d435b86b60aea1dbc3b705750f966b582ba833b067415d43cf8dbe0aea1cbc3970575031606282ba86b30f9415d411b82360aea07ac0f5057505760ae82ba8697363415d43338d7e0aea191c483057503ee07d82ba85eb0c8c15d42f18bc60aea177c2ef057501de03b82ba85bf141c15d42dd9d0a0aea163d1a505750abe76682ba84ff15a415d427d89ea0aea13dc717057509d638882ba84bb1c3415d42558e360aea0f1c715057506862bf82ba831315f415d41878a8a0aea0b1c52d057503a615d89cd07e902a67ab834a80e71134701404f8dc20aea015c0731081006e37486e32119001615d80050a8a1d840cf801b0e220fac0158569009e1d742ca86e70152058c27a822b01d1058e15d8005033e058c00d802b009e1c443ae80a91dc611e40d0900904ba1d8436f8187032a03a401d8506830f0aec002819f003600ac02787110eba1b9c2ca856907d6151411540a985761b9c2ca856907d60d5c2a291a50456094a027c2bb005615a400d83eb000a067c3b0835702c6013c04091a504a611ec05481a104ba39bc253848b161d02a615d8357234a094c2b485450b2a1b9c1154081857615a47718188809f0aec015801b0e2e00143b0835709ea02a4317910d04a603a48d2402b8576006c3888005033e059c1ab8163009e00ac45e81ab021222e4332827480570aec002801b009e058c0cf810902ce0d5c1298081030e0c340154187833e04240d081ad1efa39bc23e827d203a0302040c2bb0e2e0204054c1a104ba39bc2ee8ad50cf1020623e827d0d1a1c14060404f85761c44806402ba03a020200dc2bb000a06840cf876102ce0d5c0e78163025e1994186801b009e02a428f8521066608d41a0847b017a11f436c802a81530aec0b1816704ba006c002819f0ec2061c369899d0152198427a84f90786016415740a98576001400d819f02c6059c3b0825d030e1d7437386d30ad216542a280a909ba3b8c081814f045502a600d8005033e1b4c0b3825d061a136413d871f015206920c3c2bb061a19941ab818702123b8c0818569234a053c0f184db04f6095438f427b8076126c0e2425585761b8c0a785690a8a1d3c222822a83c70aec27a84f900b2132c86382ae830f0aec015856909be139427c8059145d013e15d801b000a067c0b3830d0cca068412e8357039e058c2a2812f063e0cac13f82df009e277440283fd04a60a9424885e300d23b542bd82dc809f0aec3b0835702c646940a7825304fa1b44015856909be178c27c818700b20bd2015c2751171006e15d8005033e0d5c0b1812f0dca0e0c0ab827f00364694015804f03c607e477041e3857615ac372848a80570aec2b586e509163cba00dc2bb003604bc1ab8157070615ac38686e5000a09740cf81cf13ba201412982c71e5d006e15d812f06ae055c2b58005033e078c0a788051e5d00160028167061a00ac00d41f9857615a42a2812f1de614a20c4c40709bd00ae1e5802a830f2d148448f7c805709740028167221e0aec0dc8021030e1d840b3802b117200140fc8357039e058c09782a3031208f41c1827a831308ec791825505e1061e15d876102ce00ac00281f9030e0d5c0e78163048208fc7bc8325234a081c75281b90afa0622178c665079106267bc80a31b1601647798f41025e128c0c4840a84f7199416e418991720f5c2de8a070cb619943958d691ac6260c640402b857600140fc8357039e058c2a2812f0ad209ec015840709be20140c4825d040e3a940108a9f0a523bcc120427b84ba0aec1ab91a502c63de400281f9039e08f418f818883f30aec1ab81cf02c604240da810304ba15a405a8f23234a090411e83250915061e15d800506ae058c2a2812f0dc61f3413d82f10ad209741e580a9036a040c29480b5234a3de479a824081531f34178818700b20aec0c381f91ad610141e680a883f30aec2b486e30a8a07e2178c2bb02ce0c34332870d02c622e408486d304e9) (ReplayFast.packedGroup 6 0x73407580af00da01342d980d281c309ec12a8937068e0a5447440d381420f2c13d8255001209d402040af831209543a083cb03420024193832106320cbc0ec815f00d6165c26885b1081502ae0c4800900ae3e3412a87410796068413a893f039a03ac055806d064e0c640ec8321065e01ac32c84730b160f1416240ab8796002413a841f206a0f3432c405b8012015c12a81691f1a09ec1c0878503aa4334082823d0a0a06cc0d6805984aa21ac27181de80931cfc1cc8f1a808702840be8664807b062431f402f86fa057a00cc3a104ca09ac48c8909121a0664491400984aa0f2c00c8009005e147c01e84030776016201ec009021a05a40c383d0805f00240868169030e0f440c4800904521d0437884032062016401e802f055e010a01ec03d030a05647858414803309d400480190da609fc201800904ea006436983d50445006600483cb003204340b4805b00ee0bc413f803d034a012401d806306d5016e13a83cb01f2039c1e88e51041a3952004c009116100f61d0803d021a05a201ec265079619d401e840305f63e04228805a807b0f440c483a10e8200f4114827d08e609fc37883d9034a1494024822280f31e843d1882b0eaa331c4638e93109900f613283a104d6002413a886b10f622d444c403583120d2c2fd803c805b106c30482c280130024822834d021a1204004903b20620abc220861b082a2ff41e88059005a0f4c12a81690c2e453c01a886b024e03840dd83cb0156070c14e848d0912034a01ac86b079619dc055909506aa055403c81e1041a347a004c27b0902100c0c58ee7015e0f4c8a781bf0cee00241e586750b160f0c01a803904ca4204143830305620c6c6e38ca70aba3972181c481031602bc1f884891866305c2ae8c5a850f0c0c158820d1841043613d810c81970c340654109850e0422056c2290159041e083897481230dec048404988e60122111c22305f90ad629082b484e3099413841b182ee0de200bc051002d03a600780e8830f09f40d8414b830e052a1e0c10721610b1608390a8848f102c1624201826208020c6c381048d04ee0c6813a8047200c01143bb845212aa1dcc18d0f910dc60c6907e867708a4871430f82ee39d20e2c27d03890bf613e83e4859b186c22042b7845212a2146c30105190ad628782cc838317448344091833e0d4c091830704e602447fd89cc82cf059c1b88363113d059e42a836510b504360b3810d02d709d4462416781ee2162086c02302ce263c079c5671162226c46182b7067a221c36b816a80470f2c08680f7004622e407c830f0382314419d80f31add07061e88023838209fc01141c1831204bc0c384730de209fc00c810d02ce109c0d283b9077610dc17e8b310cca0c340e082b4821b06240c3812f00a60f0413e84730de20fdc0868427885e0692086c0530782100c00c83f7031211cc13e8167025e04341dc83bb086e0bf4598830d03810fde02983c107b309f401143c180a60f44201436b87820692144c2890a3a247a08cc9f90232241208eccc51a0e044465c410f823a0dac65a810f19e10dae08e8cc2867331d4637811718ed0bd665582ef0c5d000687f859f15921fcc000836a81f712a407d847721d907fe33b803a8167223c0788858805722ac1ec81ff016600aa14bc86b11360ce414b41d78a3e075a16cc187025e45642188f4884db1e6442c4225830e08920b7c9c705b22702094c27b0083226c42488c5118609b408c860507d2010445887a30452142417a88b91156157c0944049809204d40b741e990fe216c44f81e910d5026e42a809b10e90a0e2b281ef05050f3e29285270a3e10dc8c180350f110d566978d2d06aa34c217ec1772106110c4e682fd0d9a4252054c1331cde185430580a8872f0ca41e740178b9a005a168c47304f609d400780b501fe422c056824b07ed072646989050392236201ec03d010505960b283971c290b0616882c082f716840bd4425a1120bb410544198546102a018c03123360222134c66f04d10c2e0d2803b06090476185811d022e32b220ac3cb058903e607c88b8856b0ad46204413800a05a2208c2bb0145103e1c98e9110390fee0bb859708360de21f1c1770b2e241c8b943db839a05a21d4c26707620062164c3010591085e25d8216853b0ea414e43c19e1606fa0ebc47903ad09860c38ef08487098412190cd06320c5e04682c684ff09f418b4023834a008c182403384fe00ca027c329009d0ef66858c6d19d609a40f08cfd14e233621cbc45119dd07b644c88ab10d621f445981ed10890dce1b38396840742241b3820285cb09ac48440cb8cca032a113ccb919e60474683414789fe051c1ed8c16806f157c01b84088253109409442038416089a015c02b10c106160c283e2815702ac1068203193d0b0e0bb8442856b0b946214227844e21aa0bdc17b1e1a0dba0afc04902bd098e05a8b76821b09f40d240d984520364216404d8bde18b2023c3b108810026004804d0636011a026c00918aa0b94023c3cb0585002600483cb07460ad41e040098012011c0268263104635e40868d3b1b7a29da131c31b1cb501360048e40808f317c004c2b1189e00241068c5880130f4413e86db07a209f40578c350b42132c61684c9008e130413f84b51486002421b8c191dce007c61c804d0eea3c0c0bd8281042e))) (q (q (ReplayFast.packedGroup 6 0x62400480010c6219e42d8802501ee09543a083cb0342407401c8141002e00f402883c5085e020c1e683c10046138435981ef04aa09d41f38063889a338a028c1890b6209543a081a104f600241d78473107500f60c486790b6206846688207023e0f1200bc0010c6219e401280170116018a00bc189004200e407b82550e82002413a816d227a0ccc14c9089030612641e683c102ca06b42ed86cd05fe0bda000c02501ee12d412a800904ea00f40008051037206b4036840514e201ec1128b3100ee42241ad84990ce205946818cdf05fe005a03dc189004209543a081a1079e103429486b508e6422203bc0f703dd01b601e8051037200040048057004a03dc0f78009058a009407b825500da407403b406d84ea01ec32c858d0be617d40c7806d044901de0c480090796102c16282550e82068413a8227021e196426890de80a306240008009007a015c01280f70796068412a8051079a101403b8093203a0234032809903de2ad4268811c813306240498001004a002402883cd04aa03dc80e8741034209d432c90df09a207bc04c83ef10a102661e58cbf19ca044465840938312009401e800900a20f3420280f7034209d404986590dd217cc2fa840d00da03aa049c1ef00f733ec6848c6b04d233a203cc3cb04ea040c4ce909480ef0624004805704aa1d041e581a104ea00d420e841b0cb219e4872807503220894259405183120004004803d00ae009425a83cb0cb6102c01184dd05fa13841fa851f08f2010435a81b10b7a173c2eb8feb00ee1d0c02883610f7e1fe42278d090b420dba03bc65b1ca6340c6fa8dd903ce3292011c18900120f2c205805704aa1d040d08023075e0ec403b80ff139a3ec40c886b506b60fec3388a3a80ef0624004805701ee0f2c13d825504ea040c0da8643001e136c0de902d1bfa0c32011c0090796102c02b80f704aa010403b8fb11c5a040c771830d23060bba000c189001200f402b802501ee09543a081a104ea0d5c02480010fda065405e80bb01fe04dc1c3820900d619c40278331080a2f4a000c189007a012401283570012015c07b82550e820f2c0d0827b04ea196c010817d035a060402d84170a3e022c2058079078e18bc8a0911b0902008c062912b00d63b8c1ae82b3012601ec67d8cdf1a12000468340938ac61fac419873703de1162045c1890342009400480570042016c28f817d037201241ab82550e820f2c202903505c6022c844806b05a20ba2045c189004a09543a0808712ba1fbc05740498312002402b80250796068413d8049004205f40c0805b0a3e42547d58da300f3147c1e582b700f2021c1664079831206840e98079001e08ac82a85f30cf101e61ab8253054a0b1a02dc189081a0d02024c18906ae002402b83cb03421fb40ca800f08f60fd409b83cd04124154054403d831200941e581a100120f0418281a5007600f41ab805b00c61fb40df840105b60b3c3398a271f9208b40548049058d018e0c4802506ae016c1e58305034a00ec12a874102fe06ac2dc804b144e0a4c0b884de80b706241e58305034a00ec12a87410342134403181bf220e012c01082d50582273201ec02501ee0f2c18281a500760be413d803d00b6451440c405b87960c140d2803b05f2095413a81e8807b0f2c18281a500760be412a827503d2215404d8c36804b09541e5800904ea05a401e85a9004a0c140d2803b05f201e409440258312002412a8169079600f42d48f8d0e82068413d827500b60094047808b2216074403280930702050c10881f50c6214a4332809913fe11cc19a80cb10320ae450280ed071a26d2049c189007a0f2c00485a9004a022c032805b080a09540b48f8d0e82068413a804108e601dc294893f06620b9a020c275078a44141cf402584aa05a401e8f8d004a0f2c13d8255001209d4271804080b7002412a8169007a3e340d08275058a016c01280350866106c32c867880b7062400483cb007a16a412a87410342023c04581d100ca013c2948479020e272c01e825502d23e3413d81af0cca0c340e284e6809f00243738107094d00f60c4825502d23e341e581a104f6002401e8057009e1fec0b8805b059a04dc74d8665061a22ac273829f018a182c11580e280b70624004825502d200f402b804f02e20f2c13d840509b6137407e82851eee109474d80e3015900f67c683cb04aa0c140d2803b061a016c04981bf00c600f4200409385360a6416e908880f30f2c1c0803d0f0a018c824405b831200241e581a5078209543a0827521b600b41d483b10306165c33c835b0a3244aa027c18904aa05a47c687410796068413d800900ae016c0558079080a0ebc0578671085e020c8a7804f1f1202840b2830d0372039c049839681cf45748ab806d0f0902860c4800900ae09540b48f8d0e82068417c866501420084294840d065203ac49890ae809f002402b825502d23e341e581cd009e176c07581b3035a42bc0b289710cc902be1e582750cf20b0c49f903480f30624055802d001209d412a81691f1a016c12c805707960b1422082af0cb2069c2fd851f083a1e1486c8011063e137c06086b3018602bc66e82191092045c070827b04ea17f40698079071d034e13d8255113902be13d88d90bfa259a055c05b001209540b48f8d079609ec13a80ab0cf243a45bd81a70da2) (ReplayFast.packedGroup 6 0xae0c480010036001c3b883cb0342002413a802b0ce2191c3228239080e00f4024899d034a137c02b852105560112015c00700021dc412a8741079609ec00482750cf2011c1e68033034a07fc02485b1168a0be4186822f046a099c1a8828f05de051c015886a806706240048047079a19e4000801b000e1dc41e5827b04ea015c202802316f61b4426f847b170e0112011c18904aa1d040d08e6f009e44ba00dc97313be19e2003c01b0002001c00680a50016018401181a30066003c78080a7008203dc01c8479099e01341ca8e6f143e082c0d581f6809b001c00080a50016006c00680610046068c01980410072133c00780a701ee039478083cb028e06cc570824d067100e60c48001000e0294007801b0016029c07b80e51e0200340308023034600cc12a87410796068429484df06560c7401087fb05b60a9c12683950671006e0c48001000e0034052800b00c2008c0d1803304aa1d040d08473007214a402782df042a006c33c4033831209543a083cb034206440d840238002001c0538001000e02940338061001e002c00682550e820f2c0d0827b01ee05540ad812301c6008c290847308f218bc019824d008213541798985009206940dc820703da0e5415f8c7d18de31dc10b8c7a809324b400440418796002420580410609011e1e5800908160e7c182403380120d6c0d8867103e1008e0c480f70002001c052800f0016056c0aa812301c6018400682550e820f2c0d0827b001214a426e84df0dce02c43fd83cd023606c41ca81ed142a295c2448a84801b01a405240078002067c0198069000e008c0084007831200cc292851f082e067c1bd8001012a0f2c13d8255001209d400680e90b4a03fc13c83c7079a030c26f812314523bcc10286b30d8a0be407b842321ca106c2cb80070cf2011c2408631046601bc4ee833500920144284813902de266c3ab83750f260132028c27512090136188828a8093158c39986fa806706240cf837b00020f2c0d080090066003c00680e9081a0f341978021014608fc87781bf01ee19c401a804f22760122019c189033e0dec00082550e820f2c0d08009004600445c3806103aa05a411f86310ce2191c01e807d00660694205804d004206e429484d509a2402a026c18904aa1d040d0827b0b7606f417a84730a52012602a886a80670004030835b04aa09d401c9089009a06f2011c3cb0012002c02b8813034900060c482550e820f2c0d08009000200cc011837b033e0e6c193832f03aa14a420682b5004b25bc0084023831200043b480230ce200cc01e802501ee002413a899d0092040c17080448093062400483cb0092069402b81a1006600043b4803504ea008c338803d133a009407b800f08f6103426f831d094e3b8c18b404980021da401980390092009201ec18904aa1d040d081d707bd00e60c482550e82068400483b508e60f7a019c1890002008c322802501ee0f2c0d082550012147c2928033007a00e4210822b0016040c03c84df00a210141e2803b076e037c186405183120f2c28f803d004a03dc00080230c8a14940d080390456040c26f807907560b7c024404d85f20a5a024c0f7008b09ec12a827510b203cc462403d8312149428f800100461914338802504aa1d041e581a104f6002413a809106f6067c1cd819b064e0754035819d0c5e111c56a83b10b76036c0d281b9139a096a019c1890a4a147c000802507960024205903509ba00cc048825f14e23ec2019c1890a4a000401186450ed2009407b83cb034209d401c822b006500e60048001004a067485183eb0a3e008c338863101ee0f2c12a8039007a0694220805701d640740228b7f018203bc13a83dd10b1011613d8255061a199431784571bd2375467a8e2700be383a01ec2550012427c1d983b1044a063c88740398012067485183eb0a4a19c413d8255046e08c40ed830d0c5e00e484f8a7100b100e611882370ce20f2c00481a5088206b407581450b76374c56a4023800200941e5827b04aa002432d867920d6090401c81a5036606b401e8075018e008c851819d044a1994317886b08ae0ef42288e2e804706242f7852501ee0684011822b00f100f6000824100120f2c0128679007206940d681b300ae102c835876901ee09543a081a104f6196c01a803d203a05140e28243063e0c9415384d50cca18bc22b8d351c66387c71385151c1d00f60c48009079600e40d2805720d61da407b827b04ea186406380eb044a2dec23d86d10102098201cc1890ed209543a081a10b62099c0c180230a5211cc23c83c5168a09c401c8315058d008e13d8075009a005e1a880048003009407b83cb04aa196c0008017004607bc0368ce519ce33842df89830f5e31a480e8cb08047062400483cb002e069402b840b000218c433c802501ee09543a081a106ae334430581070092013c11584d90206094c0ca8f77008a2034163817302fa1a3c1ae80c304aa09d424c828d12220db44a64017801200043188679004a03dc1e581a104f616c400b81ef004601441e6896f00c601b4668803d00b501b613a825510a2263c8b840518312000431886790b62009407b81ef0046005c12a8741034209ec32d8183007a14a42398479168a456473782ef08ae0ef4435403d8b6201d482a804d03a20b4a011c00904ce0cc41e68aa8802f)) (q (ReplayFast.packedGroup 6 0x214c19b8818802f000400c88c5002e01c442c81ef186d005e003838902d2021c00b40198002001c07b88bf118a439c4178755121e001a006c39d000d002e82980068013000445f8601103a209c07b873911a9001e003889b03c6231419f885910c6263a003c0071136078c46240079136000445f833f10b202cc41f400182d6002c006833d000222e42af8365003203dc003824904ca3ecc3d08e811056282c43986fe800f001c00c801b003a00041e5827b001200b40158bbb0062102c00f841d03820f5a00fc189003e00c40008019003600b4015800701be04fc06a801d06a622e412a87410796068413d82af08920aa4010852908fe2dec1b9401f8062001c004801b005a006401580df00020f2c13d801e80630624000801901ee006c016802b1f42001c0048bbb01be04fc06a835304aa1d040d0827b080a00cc7f380308067000445c83cb083a0bb41014031831200b400088b904aa1d041e581a108920aa401081ad0a523bb41e482f309c500b61e5830a8057001c00c801b0056092c1a982c7003a03dc005800d067a000445c8255001203ac35a806504da00b40188e0709c500c60c482550e8200041e5827b0012125420581c1167900b60c4824b04aa1d040d08529000211248af847e805706241a982c7003a00041e5827b0012460c09d81cb05b2007e8a78b3c803b0024135817d116e015c2db81948037006407b80070016003419e800111720be41838799006d00660058365000e003442480190c62006c435826b0cf217ec1f482f90521006e006884904aa05a4005800111720d942af8007079600243a98651105622ac51286fd0a12223c35988b1060e0df478e83f903460e8c59e4019801a212429e800b067a000445c83650abe001c1e580090dfe20bc415875510421d4c5188e93027a3a3c41c80c30d1e17ec57e83950a122512003c00b001a0cf400088b907960684004816b06ca006400d8787071e18c43d18821110e05d426688f5000e17ec7a981790d1e23c41d780fb0349001e006800b161e19e446c826b000e234c0cc88f080370954189401984aa0c4c07b800b001a0cf400088b902d60d9400487990f0e0e3c48886310f460a244108019123a06744394019801a002c13d8019207205e2006c27b11850006000800b84aa226a000c00100160994135827b04ea259c4a487df1409002e0008265049209d419e800b05960e443d08e8104ca07bc1848265049209d4172892504362432005c00d003e0be419e800104ca09ac124825504ea03dc005801b003a3e3412c866507223e8c3d087a30d1e20ac3aa877f005601bc01888eb055a234c06888d88057002413a82550002099400e8f8d04b203dc33b83cb08820d6c1d98b7f00221e140e683150d6628d46638904803b000433b82650055002e07b800d003e0be4000826504d60f2c13d825504ea023c17f81ed072a00747c6810106fa02540528a13001603940e480cd06710076135839504ca092412a82750039003600f800104ca09ac124825504ea00b407b800705fe0e54006801d84b226ac29d88e0801b0624000826b01ee001c047847304ca09543a083cb03423e34080800d003a285408b8a5a805b007c17c833d00020994135824904f6095413a8169059600cc1c887a305fe0c0441082f70d2e037c598827306a6071403d82a6803f000400f802c8067000433b800907720f82016c24904ca008e1418858803f000433b826501ee008c003801f1f1a00ae802835b0149008e07b800104920e4c3d188210eaa09ac13d8152803f09d412a826504b2046412483930f4220ac13280388037099413582750a7a14d446988d70fbe23e2003c67704d60f2c0048b39174e10742d480888007107407540018002001c3b88189003603dc0018473000e000400482fd05c2114c0fc401b8312000c2398007000209543a0800904ea05a40aa82fd05c20f3422990090da2007415e85952241000e00380010796068400487710036033c0158003079a101401a82bb0882104484a80eb0bf6439407b86891d1a030c13d803b003e26e42fe87b0803f09ec12a888f1186226c1d3884880070624004802b00ae014c0118001000e006c0678771012a0f2c13d825504ea101c1fa814909c219e400885bd229e175c35985fb00ce000c49c81bd006605a40a582ef06ba030c016827504aa007c4da82ff138900b612a8abb005a1b2448c403384aa03dc04f80e50066138c01e40338796095413a917109e1000e00486790bf6015c3b880950796095413a82f9061a06e41408033014e03dc072803d22e2000c0f5403d81c209542b18409048a00ee06985fd109100ce0dc8255061a0be4029818d209e0d748ae80c3003f007c016c27b04aa09d449289190ac620c4204401f84ea048455d80f11369000e004865b0006007c0bd80731be100ae0c480230002001c00d80cf0ee209543a083cb001209d41e08305034a00ec86d83a907620c340c183fb0cf20d6c0ac912b04ee08ec6678011051e0302011c01b0002001c067802d0ee20f2c12a827519a20b340db84070f6a012c1bb401b800e00043b88255079609ec004801b0056029488f80a72102274c030806701ee010402480e5079a00cc0118e9b00860c3414f82b8806709d412a83cb072a07ac8b88033105e00e65ff887c806709ec3aa882102a5) (q (ReplayFast.packedGroup 6 0xabc2fd88430b5e107415e801102d2004c1af80150d96040484a4015800222fc0038003000a21ac128825d0712138c448840f1119004e00080070006001412e9145117e21ac12883910f461d541f98003000a21ac12e83448023000445f800700060014435825104ba451407b822510b2115c8b387a310421bac461400f8002006445f8007000600144358251079609741c48029001e147c20e80d7011203ac27180f707720e4c42c87a106c63a045d9888d02562242007c1890e821b940bb8529081a134435a81690f9621e2006c3cb048d002e00c83cb081600041e5800500320974001800707120a8c4058b3d02c6071c13781f2800700641e58003075e002c4058003075e0f2c0028007071200341fe82b7095e05843108475043e2cd480e400d8016000c1d783cb000a09740038389001a2cd459e89b315ea05a2006c3cb00060ebc20c800b8312000c00286e5000e0e24239908b026a002c10e8edd02d1002e0c48003057a422c23983af0796001c1c4800b02d240740848b310882129426f400b831200040038389000a000c27182bd21160e9437283cb0e823c3c2398135075e120412e81dd084622fc0a6838500160034380801500221dac00b80f52036079413186a900263cac109800f187e009c618400f801e3254676805d013a1d3401f400f804e0da46658c890f5a0174828809c801b11cc59a86c10676124a005c47301b202d40e68197094a124a001c005000e0e24001800b001a1b94516801b001e1c0c12e84e302d2284c5e884f2801f2cd40b4400d8312002c24f83cb000a001c1c4800d06460dfc00d8169001e23ec123401b800604cc002814f06ae007c05b8156801f0624003800504ba0f2c005849f001a0c8c1bf838909c622e41b3800f0d4e0f8c00181330dca10fc0b48b3514b2221488f894300a621e40928257016a09343f78aec801f0624000800b000a127c006832306fe000c09983cb0dca001c1c488bf0b2611f41eb8b3d060a1fbc0f981bb09c6124a006c189000e0014043800b000604cc1c483cb0dca003421b820f02d1003604388b90006001405f800d07060e1400d8858801b0624005800302660014372870903f60f2c4058b4503e5002e000800302660f2c00286e5000e0e2445f87010e0e002c04383db11720a8c007800d017e07ec0c9866f022500360c48003000e0e241e580050dca1c04005808707b60a8c099800c801f06241518133017a003621b82468017062400286e504ba000c1e587010e0e002c003838906461a9c1f18b2d0ba2447c205800d02b2136c45c800f08ae06a405a8367029e093469c400f801e089400e869f15d9007643c8168801b0624099800504ba1b941e58177085e1fbc20680b9017a02fc45c81a90216410c22b400b80023cac8868bd10c5d000e00083cb000e00141c4800d0016000c00e844106463d3c10f8f2b1852104a00ec003000e0e2408a4003800a0f2c006801d11f6088400b8003055d007600083cb01ee04c4002800b0e0e003412e80070712004400b8441055e087c00a8f2b020230a427184f2802f02141df401180020c8c5c9808500fe2e1c3c2400b831200341e580050dca005c09a801d00162cd401086c1064618840428010804323ec0758220803b127c1e58005010e0c8c01086c11015005e00680050a3e25841578621010e0072006c0050762008c00b800d003b007459a800a801b008c006842f000a05dc100800a802f001c0028023001a10bc1c48177002e08040b44017876200140128b2d039e0f2c3838701001a097429186830d1611e461481571172115c0fe82a1002e411c0d44025800200141e58701001a10bc30881770ca63cac2e880171e02029c270847f0401008e0c48001001a18441d880050dca04bc07b814f0fde3c6c00e80211852194c05385d1002d00860c4800506fe058c00fc001000e0e2407b84e3117e21f41278022803b1b04776400d83120ec400280070712003424f837f003a21641b1800b010e053c27180c31e36007c38486c111720d9c8a1401f82fa1182008c011050a01841ad401b800a097400d8006803b06241d88005001a127c1bf825d0dca001c1c4813101ee2cd47b784e30d823bb4767843715da13ca006c3b3076200342ca8591077e0f8a00dc01b000e10fc0f783ec80370004196400d8002001438383b3001a1744329801b003a3bcc7bc82c2803b0ecc142401b91f62e1c1ff400d8002062400283cb0e020ecc3728017001a2e1c0aa8f2b09c211fc182813501d5005e1e582d7004900360038389014e29740e78348800b2314000800d0002001400b83cb000e0e2445f863509de006407b83af10d61be475086230bbe110418789611e760dc407187db025a0bac1628655223e22e440581f3005e0c4c04b85371c610066000834e800b002c003838902ce006442d8565000a000445f8007002e2bd443782510aca179c44980dd06850016000812f000e22fc444801b04a2093c437800510fd006e0c48001000e005c1e5838907160b243d088b91d0211cc79f8151112603bc7e486cd0d8a1c7c37185510e520d6200cc001002e001c45f801b09de000400e800500e2006418080c910a500763fe884f02ba217200dc00715ea006a00bc017118a001c00dc001117e13bc4354019800222fc00c8567075a417419b88708033) (ReplayFast.packedGroup 2 0x88a5000a0974461800d0032002c1d78007000621ac00488b0801b000400c800b075e22fc0038003000a21ac128825d228a21648b387a310420034300881d11610036002825d1185002e1e581a50002002c1e58005003209740018007071200341e6800f0882)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32483 : (runProg 6 (evenMask 217) (s32483,get4 s32483 0) p32483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h64 h67 h72 h76 h80 h84 h103 h116 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s32483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,(R (R Z5867 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1838,Z6683,Z1838,Z1838⟩,⟨Z2749,(R Z7673 u116 116),Z2749,Z2749⟩⟩,⟨⟨Z290,(R (R Z4826 u8 8) u72 72),Z290,Z290⟩,⟨Z1307,Z6086,Z1307,Z1307⟩,⟨Z2136,Z6921,Z2136,Z2136⟩,(R u113 Z2921 113)⟩,⟨⟨Z557,Z5188,Z557,Z557⟩,⟨(R u12 Z1425 12),Z6258,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7139 u116 116),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u84 Z922 84),Z5611,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1593 93),Z6476,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7395,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1165,Z5974,Z1165,Z1165⟩,⟨(R (R Z1920 u97 97) u103 103),Z6757,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2779,Z7716,Z2779,Z2779⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),(R (R Z4859 u8 8) u72 72),(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨Z1351,Z6128,Z1351,Z1351⟩,⟨Z2179,(R Z7003 u116 116),Z2179,Z2179⟩,Z2990⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5304 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),Z6358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R Z7209 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u84 Z969 84),(R (R Z5660 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6518,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2526 49),Z7510,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4757 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,Z6010,Z1197,Z1197⟩,⟨(R Z1973 u104 104),Z6830,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u39 Z2807 39),(R Z7754 u116 116),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z455,(R (R Z4900 u8 8) u72 72),Z455,Z455⟩,⟨Z1380,Z6178,Z1380,Z1380⟩,⟨Z2217,Z7057,Z2217,Z2217⟩,Z3037⟩,⟨⟨(R u80 Z709 80),Z5477,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1506 29),Z6394,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z7290,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z5737,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1761 u97 97),Z6560,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2577 49),Z7535,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4802 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1231,Z6050,Z1231,Z1231⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z6871 u116 116),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2844,(R Z7821 u116 116),Z2844,Z2844⟩⟩,⟨⟨Z505,(R (R Z5135 u60 60) u124 124),Z505,Z505⟩,⟨Z1401,Z6214,Z1401,Z1401⟩,⟨Z2239,Z7108,Z2239,Z2239⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 Z806 80),Z5550,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1555 29),Z6436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z7341,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩,⟨⟨Z1107,Z5788,Z1107,Z1107⟩,⟨Z1822,Z6636,Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z7634,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3837,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1143,Z5886,Z1143,Z1143⟩,⟨Z1859,Z6694,Z1859,Z1859⟩,⟨Z2763,Z7690,Z2763,Z2763⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4837 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,Z6096,Z1327,Z1327⟩,⟨Z2152,Z6948,Z2152,Z2152⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R (R Z5219 u60 60) u124 124),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u84 Z1444 84),(R Z6272 u116 116),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2302 45),(R Z7159 u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3263⟩,⟨⟨Z926,(R (R Z5622 u60 60) u124 124),Z926,Z926⟩,⟨Z1606,Z6484,Z1606,Z1606⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7492,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1180,Z5982,Z1180,Z1180⟩,⟨(R u40 Z1937 40),Z6770,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2783,(R Z7721 u116 116),Z2783,Z2783⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),(R (R Z4866 u8 8) u72 72),(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨Z1355,Z6136,Z1355,Z1355⟩,⟨Z2183,Z7017,Z2183,Z2183⟩,(R Z2994 u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5422,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z6366,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z7224,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3318⟩,⟨⟨(R u84 Z1016 84),Z5671,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1735 u33 33),Z6528,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2530 49),(R Z7516 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R u40 (R u39 Z1978 39) 40),Z6839,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨Z2822,(R Z7776 u116 116),Z2822,Z2822⟩⟩,⟨⟨Z466,Z5063,Z466,Z466⟩,⟨Z1384,Z6186,Z1384,Z1384⟩,⟨Z2223,Z7083,Z2223,Z2223⟩,Z3043⟩,⟨⟨Z715,(R (R Z5506 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1510 29),Z6408,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z7310,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3373⟩,⟨⟨(R u29 Z1044 29),Z5754,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1770 39),(R Z6578 u116 116),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),Z7547,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4807 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1238 84),Z6058,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 Z2042 40),Z6889,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2852 40),(R Z7833 u116 116),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z509 u76 76),Z5146,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1405,Z6224,Z1405,Z1405⟩,⟨(R u12 Z2246 12),Z7114,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5585 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),Z6444,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R Z7347 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3489⟩,⟨⟨Z1114,(R (R Z5814 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1826,Z6648,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z7640,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3850,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1147,Z5954,Z1147,Z1147⟩,⟨(R Z1868 u116 116),Z6714,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2770,Z7698,Z2770,Z2770⟩⟩,⟨⟨Z298,(R (R Z4847 u8 8) u72 72),Z298,Z298⟩,⟨Z1341,Z6113,Z1341,Z1341⟩,⟨Z2159,Z6973,Z2159,Z2159⟩,Z2953⟩,⟨⟨(R u12 Z569 12),(R (R Z5244 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1473 29),Z6280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z7177,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3298 128)⟩,⟨⟨Z936,(R (R Z5647 u60 60) u124 124),Z936,Z936⟩,⟨(R (R Z1630 u16 16) u64 64),Z6496,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z7501,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,Z5990,Z1187,Z1187⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨Z2787,Z7728,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1359,(R Z6148 u116 116),Z1359,Z1359⟩,⟨Z2187,Z7041,Z2187,Z2187⟩,(R Z2998 u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5441,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R Z6378 u116 116),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R Z7232 u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3327⟩,⟨⟨(R u84 Z1021 84),Z5704,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1750,Z6544,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z7524,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4770 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z6030,Z1216,Z1216⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6849,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2835,Z7780,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z475 12),Z5096,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1389,Z6194,Z1389,Z1389⟩,⟨Z2230,Z7088,Z2230,Z2230⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z747 u16 16),Z5522,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z6416,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z7320,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3434⟩,⟨⟨(R u93 Z1076 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z6586,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7559,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3719⟩⟩,⟨⟨⟨Z255,(R (R Z4813 u8 8) u72 72),Z255,Z255⟩,⟨(R u29 Z1255 29),Z6066,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),Z6903,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u12 Z518 12),(R (R Z5162 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1409,Z6242,Z1409,Z1409⟩,⟨(R u12 Z2260 12),Z7121,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3183⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5594,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1569 29),Z6456,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),(R Z7364 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3496⟩,⟨⟨Z1127,(R (R Z5847 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u40 Z1830 40),(R Z6664 u116 116),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2714 113),(R Z7654 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,Z5962,Z1155,Z1155⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6726,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2775,(R Z7712 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4852 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1347,Z6120,Z1347,Z1347⟩,⟨Z2175,(R Z6986 u116 116),Z2175,Z2175⟩,Z2978⟩,⟨⟨(R u12 Z579 12),(R (R Z5265 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),Z6350,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z7204,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3305 128)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5651 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6510 u116 116),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2522,(R Z7506 u116 116),Z2522,Z2522⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4753 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z6002,Z1193,Z1193⟩,⟨Z1969,Z6813,Z1969,Z1969⟩,⟨(R u39 Z2797 39),Z7739,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6160,Z1369,Z1369⟩,⟨Z2198,Z7049,Z2198,Z2198⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z692 u16 16),Z5464,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z6386,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z7275,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R u84 Z1029 84),Z5716,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1755,Z6552,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7528,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3642⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6038,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u39 Z2003 39),Z6864,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2839 u103 103),Z7794,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z495,(R (R Z5112 u60 60) u124 124),Z495,Z495⟩,⟨Z1394,Z6206,Z1394,Z1394⟩,⟨Z2235,Z7092,Z2235,Z2235⟩,Z3051⟩,⟨⟨(R u80 Z757 80),(R (R Z5539 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),(R Z6428 u116 116),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z7333,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3455⟩,⟨⟨(R u93 Z1088 93),Z5784,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,Z6596,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z7601,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3737⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4817 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),(R Z6078 u116 116),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z6911 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2889 u104 104) u116 116)⟩,⟨⟨Z528,Z5177,Z528,Z528⟩,⟨Z1413,Z6250,Z1413,Z1413⟩,⟨Z2273,(R Z7131 u116 116),Z2273,Z2273⟩,Z3229⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5601,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1583 93),Z6468,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7383 u116 116),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3505⟩,⟨⟨Z1134,(R (R Z5851 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1834,Z6678,Z1834,Z1834⟩,⟨Z2731,(R Z7667 u116 116),Z2731,Z2731⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,(R (R Z5870 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1846,Z6684,Z1846,Z1846⟩,⟨Z2754,(R Z7674 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z291,(R (R Z4829 u8 8) u72 72),Z291,Z291⟩,⟨Z1321,Z6088,Z1321,Z1321⟩,⟨Z2145,Z6925,Z2145,Z2145⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R (R Z5190 u60 60) u124 124),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6260,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z7141,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u84 Z923 84),Z5613,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1594 93),Z6478,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z7489,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z5976,Z1167,Z1167⟩,⟨Z1924,Z6766,Z1924,Z1924⟩,⟨Z2780,(R Z7718 u116 116),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),(R (R Z4863 u8 8) u72 72),(R (R (R Z348 u67 67) u72 72) u103 103),(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨Z1352,Z6130,Z1352,Z1352⟩,⟨Z2180,Z7004,Z2180,Z2180⟩,Z2991⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5310 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),Z6360,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z7213,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R u84 Z971 84),Z5662,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1712,Z6520,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z7512,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4758 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,Z6012,Z1198,Z1198⟩,⟨(R Z1974 u104 104),Z6832,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2809,(R Z7756 u116 116),Z2809,Z2809⟩⟩,⟨⟨Z459,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z459,Z459⟩,⟨Z1381,Z6180,Z1381,Z1381⟩,⟨Z2219,Z7061,Z2219,Z2219⟩,Z3038⟩,⟨⟨(R u80 Z710 80),(R (R Z5478 u60 60) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),Z6396,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z7307,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R (R Z5750 u60 60) u124 124),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1762 u97 97),Z6562,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2578 49),Z7536,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4803 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1232 84),Z6052,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u40 (R u39 Z2036 39) 40),Z6875,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R u40 Z2846 40),Z7823,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z506 u76 76),Z5136,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1402,Z6216,Z1402,Z1402⟩,⟨Z2240,Z7109,Z2240,Z2240⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z807 80),(R (R Z5574 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1556 29),Z6438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7343,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3464⟩,⟨⟨Z1108,(R (R Z5799 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u40 Z1823 40),Z6638,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7636,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,Z5907,Z1144,Z1144⟩,⟨(R (R Z1865 u104 104) u116 116),Z6696,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2764,(R Z7691 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4839 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1330,Z6102,Z1330,Z1330⟩,⟨Z2154,Z6950,Z2154,Z2154⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z564 u67 67),Z5220,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u84 Z1450 84),Z6274,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2312 45),(R Z7160 u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3292 128)⟩,⟨⟨Z927,Z5633,Z927,Z927⟩,⟨(R Z1627 u16 16),Z6486,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2506 113),Z7494,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1181,Z5984,Z1181,Z1181⟩,⟨(R u40 Z1940 40),Z6772,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2784,Z7723,Z2784,Z2784⟩⟩,⟨⟨Z406,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z406,Z406⟩,⟨Z1356,Z6142,Z1356,Z1356⟩,⟨Z2184,Z7029,Z2184,Z2184⟩,(R Z2995 u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5434,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z6368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z7227,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R u84 Z1017 84),(R (R Z5677 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1736 u33 33),Z6534,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2531 49),Z7517,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4766 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,Z6020,Z1203,Z1203⟩,⟨(R u40 (R u39 Z1982 39) 40),Z6841,(R u40 (R u39 Z1982 39) 40),(R u40 (R u39 Z1982 39) 40)⟩,⟨Z2828,Z7777,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z471 12),Z5089,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1385,Z6188,Z1385,Z1385⟩,⟨Z2224,Z7084,Z2224,Z2224⟩,Z3044⟩,⟨⟨Z722,(R (R Z5507 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1527 93),Z6410,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z7311,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3375⟩,⟨⟨(R u29 Z1051 29),Z5757,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1789 u33 33),(R Z6580 u116 116),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2590 49),Z7548,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1240 84),Z6060,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 (R Z2056 u8 8) 40),Z6897,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z2853,(R Z7835 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z510,Z5148,Z510,Z510⟩,⟨Z1406,Z6228,Z1406,Z1406⟩,⟨(R u12 Z2249 12),Z7115,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5587,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z6450,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z7348,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3491⟩,⟨⟨Z1116,(R (R Z5840 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1827,(R Z6654 u116 116),Z1827,Z1827⟩,⟨(R u49 Z2694 49),Z7645,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1148,Z5956,Z1148,Z1148⟩,⟨(R (R Z1869 u104 104) u116 116),Z6715,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2772,(R Z7699 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4848 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1343,Z6114,Z1343,Z1343⟩,⟨Z2166,Z6975,Z2166,Z2166⟩,Z2956⟩,⟨⟨(R u12 Z573 12),Z5248,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1483 29),Z6282,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z7181,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3299 128)⟩,⟨⟨Z953,Z5648,Z953,Z953⟩,⟨(R (R Z1631 u16 16) u64 64),Z6498,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z7502,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,Z5992,Z1190,Z1190⟩,⟨Z1960,Z6799,Z1960,Z1960⟩,⟨Z2791,Z7730,Z2791,Z2791⟩⟩,⟨⟨Z429,(R (R Z4887 u8 8) u72 72),Z429,Z429⟩,⟨Z1360,Z6150,Z1360,Z1360⟩,⟨Z2188,Z7042,Z2188,Z2188⟩,Z2999⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z6380 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z7241,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨(R u84 Z1023 84),(R (R Z5705 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1751,(R Z6546 u116 116),Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R Z7525 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩⟩,⟨⟨⟨Z141,(R (R Z4771 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1222 u8 8) u20 20),Z6032,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1989 39),(R Z6850 u116 116),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2836 u103 103),(R Z7783 u116 116),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z478,(R (R Z5099 u60 60) u124 124),Z478,Z478⟩,⟨Z1390,Z6196,Z1390,Z1390⟩,⟨Z2231,(R Z7089 u116 116),Z2231,Z2231⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z748 u16 16),Z5526,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z6422,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z7323,Z2382,Z2382⟩,Z3451⟩,⟨⟨(R u93 Z1077 93),Z5777,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z6588,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7571,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3722⟩⟩,⟨⟨⟨Z267,(R (R Z4814 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1281 93),Z6068,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6905,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2870⟩,⟨⟨(R u12 Z519 12),Z5173,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1410,Z6244,Z1410,Z1410⟩,⟨(R Z2263 u60 60),Z7124,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u128 Z3195 128)⟩,⟨⟨Z883,(R (R Z5595 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1580 93),Z6458,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z7367,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3498⟩,⟨⟨Z1128,Z5848,Z1128,Z1128⟩,⟨(R u40 Z1831 40),(R Z6668 u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2719 113),Z7655,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,Z5964,Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z6748,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z7713,Z2776,Z2776⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1348,Z6122,Z1348,Z1348⟩,⟨Z2176,Z6987,Z2176,Z2176⟩,Z2979⟩,⟨⟨(R u12 Z580 12),Z5272,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1487 93),Z6352,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z7205,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5652,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u80 Z1649 80),(R Z6512 u116 116),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2523 49),Z7507,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4754 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z6004,Z1194,Z1194⟩,⟨Z1970,Z6818,Z1970,Z1970⟩,⟨(R u39 Z2801 39),(R Z7748 u116 116),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z6162,Z1375,Z1375⟩,⟨Z2199,Z7054,Z2199,Z2199⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z694 u16 16),Z5469,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z6388,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),(R Z7278 u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R u84 Z1032 84),(R (R Z5722 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1756,Z6554,Z1756,Z1756⟩,⟨(R Z2574 u116 116),Z7532,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3644⟩⟩,⟨⟨⟨Z194,(R (R Z4783 u8 8) u72 72),Z194,Z194⟩,⟨(R (R Z1227 u8 8) u20 20),Z6040,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6865,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2840,(R Z7818 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z502,Z5116,Z502,Z502⟩,⟨Z1395,Z6208,Z1395,Z1395⟩,⟨Z2236,Z7093,Z2236,Z2236⟩,Z3105⟩,⟨⟨(R u80 Z758 80),Z5541,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1536 93),Z6430,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z7334,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3456⟩,⟨⟨(R Z1091 u81 81),Z5785,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u40 Z1819 40),(R Z6630 u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2626 u116 116),Z7614,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨Z281,(R (R Z4819 u8 8) u72 72),Z281,Z281⟩,⟨(R u93 Z1293 93),(R Z6080 u116 116),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6914,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z550,Z5179,Z550,Z550⟩,⟨Z1414,Z6252,Z1414,Z1414⟩,⟨Z2279,Z7133,Z2279,Z2279⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5604,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1590 93),(R Z6470 u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 Z2467 128),(R Z7386 u116 116),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3506⟩,⟨⟨Z1135,Z5852,Z1135,Z1135⟩,⟨(R u40 Z1835 40),Z6680,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2734,Z7668,Z2734,Z2734⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,(R (R Z5872 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1848,Z6690,Z1848,Z1848⟩,⟨Z2755,Z7678,Z2755,Z2755⟩⟩,⟨⟨Z292,(R (R Z4831 u8 8) u72 72),Z292,Z292⟩,⟨Z1322,Z6092,Z1322,Z1322⟩,⟨Z2150,Z6946,Z2150,Z2150⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z560 u67 67) u76 76),(R (R Z5191 u60 60) u124 124),(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨Z1440,Z6268,Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R Z7152 u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u84 Z924 84),(R (R Z5614 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1595 93),Z6480,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z7490,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,Z5978,Z1172,Z1172⟩,⟨Z1934,Z6767,Z1934,Z1934⟩,⟨Z2781,(R Z7719 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),(R (R Z4864 u8 8) u72 72),(R (R (R Z349 u67 67) u72 72) u103 103),(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨Z1353,Z6132,Z1353,Z1353⟩,⟨Z2181,Z7005,Z2181,Z2181⟩,Z2992⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5311 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1492 93),Z6362,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z7217,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z980,Z5667,Z980,Z980⟩,⟨(R Z1733 u33 33),Z6524,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2528 49),Z7513,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4761 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,Z6014,Z1199,Z1199⟩,⟨Z1975,(R Z6833 u116 116),Z1975,Z1975⟩,⟨Z2817,(R Z7757 u116 116),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1382,Z6182,Z1382,Z1382⟩,⟨Z2220,Z7064,Z2220,Z2220⟩,Z3041⟩,⟨⟨(R u80 Z711 80),(R (R Z5491 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),Z6402,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z7308,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3359⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R (R Z5751 u60 60) u124 124),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R Z1763 u97 97),Z6564,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2579 49),Z7537,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4804 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1234 84),Z6054,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6876,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨Z2847,Z7825,Z2847,Z2847⟩⟩,⟨⟨(R Z507 u76 76),Z5141,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1403,Z6218,Z1403,Z1403⟩,⟨Z2241,Z7111,Z2241,Z2241⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z813 80),(R (R Z5578 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1557 29),Z6440,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7344,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3465⟩,⟨⟨Z1111,(R (R Z5808 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u40 Z1824 40),Z6640,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7637 u116 116),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,Z5938,Z1145,Z1145⟩,⟨(R Z1866 u104 104),Z6702,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2768,Z7692,Z2768,Z2768⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4842 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1333,Z6104,Z1333,Z1333⟩,⟨Z2156,Z6952,Z2156,Z2156⟩,Z2942⟩,⟨⟨(R u12 Z567 12),(R (R Z5232 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6276,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z7165,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3293 128)⟩,⟨⟨Z929,Z5639,Z929,Z929⟩,⟨(R Z1628 u64 64),Z6488,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2507 113),Z7497,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,Z5986,Z1184,Z1184⟩,⟨Z1943,Z6774,Z1943,Z1943⟩,⟨Z2785,Z7725,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4874 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z6144,Z1357,Z1357⟩,⟨Z2185,Z7037,Z2185,Z2185⟩,(R Z2996 u124 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5438,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1496 93),Z6374,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z7228,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨(R u84 Z1018 84),(R (R Z5699 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1737 u33 33),Z6536,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2532 49),Z7520,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4767 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1205,Z6022,Z1205,Z1205⟩,⟨(R u40 (R u39 Z1983 39) 40),(R Z6842 u116 116),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2831,Z7778,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z472 12),Z5093,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1386,Z6190,Z1386,Z1386⟩,⟨Z2225,Z7085,Z2225,Z2225⟩,Z3045⟩,⟨⟨Z724,(R (R Z5518 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1528 93),Z6412,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),(R Z7314 u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3382⟩,⟨⟨(R u29 Z1057 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1799,Z6582,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7552 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3710⟩⟩,⟨⟨⟨Z244,(R (R Z4811 u8 8) u72 72),Z244,Z244⟩,⟨Z1242,Z6062,Z1242,Z1242⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,⟨(R u40 Z2856 40),Z7844,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z5154 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1407,Z6238,Z1407,Z1407⟩,⟨(R u12 Z2251 12),Z7118,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5588,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z6452,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z7351,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3493⟩,⟨⟨Z1119,Z5841,Z1119,Z1119⟩,⟨Z1828,(R Z6656 u116 116),Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z7646 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1149,Z5958,Z1149,Z1149⟩,⟨(R (R Z1870 u104 104) u116 116),Z6720,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2773,Z7701,Z2773,Z2773⟩⟩,⟨⟨Z300,(R (R Z4849 u8 8) u72 72),Z300,Z300⟩,⟨Z1345,Z6115,Z1345,Z1345⟩,⟨Z2170,Z6982,Z2170,Z2170⟩,Z2965⟩,⟨⟨(R u12 Z574 12),(R (R Z5255 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),Z6284,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z7202,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5649,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6500,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z7503,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z5994,Z1191,Z1191⟩,⟨Z1967,Z6801,Z1967,Z1967⟩,⟨(R u39 Z2795 39),Z7734,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4888 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z6154,Z1362,Z1362⟩,⟨Z2189,Z7046,Z2189,Z2189⟩,Z3012⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5451 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z6382,Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z7245,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R u84 Z1026 84),(R (R Z5706 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1752,(R Z6548 u116 116),Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z7526,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4773 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1223 u20 20),Z6034,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z1995 39),Z6851,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R Z2837 u103 103),(R Z7785 u116 116),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z491,Z5100,Z491,Z491⟩,⟨Z1392,Z6198,Z1392,Z1392⟩,⟨Z2232,Z7090,Z2232,Z2232⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 Z755 80),(R (R Z5529 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),Z6424,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z7328,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3452⟩,⟨⟨(R u93 Z1082 93),Z5778,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6592,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),Z7585,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3729⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4815 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),Z6074,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6906,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 Z2875 128)⟩,⟨⟨(R u12 Z522 12),(R (R Z5175 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1411,Z6246,Z1411,Z1411⟩,⟨Z2269,Z7125,Z2269,Z2269⟩,Z3209⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5596,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6460,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2433 u103 103),(R Z7377 u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3500⟩,⟨⟨Z1131,Z5849,Z1131,Z1131⟩,⟨Z1832,Z6674,Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z7656,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,Z5966,Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z6752,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z7714,Z2777,Z2777⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4857 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1349,Z6124,Z1349,Z1349⟩,⟨Z2177,Z6994,Z2177,Z2177⟩,Z2982⟩,⟨⟨(R u12 Z581 12),(R (R Z5282 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1488 93),Z6354,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z7206,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z962 u17 17),Z5653,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u128 Z1650 128),Z6514,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2524 49),Z7508,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3594⟩⟩,⟨⟨⟨Z87,(R (R Z4755 u8 8) u72 72),Z87,Z87⟩,⟨Z1195,(R Z6006 u116 116),Z1195,Z1195⟩,⟨(R Z1971 u104 104),Z6822,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2802,Z7749,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4896 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z6164,Z1376,Z1376⟩,⟨Z2209,Z7055,Z2209,Z2209⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z695 u16 16),(R (R Z5470 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z6390,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),(R Z7279 u116 116),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z5724,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R Z1759 u97 97),Z6556,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2575,(R Z7533 u116 116),Z2575,Z2575⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4800 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1228 84),Z6046,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6866,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2841,(R Z7819 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z503,Z5122,Z503,Z503⟩,⟨Z1396,(R Z6210 u116 116),Z1396,Z1396⟩,⟨Z2237,Z7100,Z2237,Z2237⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z759 80),Z5545,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1553,Z6432,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7336,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3458⟩,⟨⟨Z1095,(R (R Z5786 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1820,(R Z6632 u116 116),Z1820,Z1820⟩,⟨(R Z2649 u60 60),Z7625,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3741⟩⟩,⟨⟨⟨Z282,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z282,Z282⟩,⟨(R u93 Z1299 93),Z6082,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6915,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u49 Z2908 49)⟩,⟨⟨Z551,(R (R Z5180 u60 60) u124 124),Z551,Z551⟩,⟨(R u12 Z1416 12),Z6254,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7134,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z920 84),(R (R Z5605 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1591 93),(R Z6472 u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7388,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3527⟩,⟨⟨Z1136,(R (R Z5854 u60 60) u124 124),Z1136,Z1136⟩,⟨(R u40 Z1836 40),Z6681,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2742,Z7669,Z2742,Z2742⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1142,Z5874,Z1142,Z1142⟩,⟨Z1853,Z6692,Z1853,Z1853⟩,⟨Z2757,Z7680,Z2757,Z2757⟩⟩,⟨⟨Z293,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z293,Z293⟩,⟨Z1323,Z6094,Z1323,Z1323⟩,⟨Z2151,Z6947,Z2151,Z2151⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z5213,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u84 Z1441 84),(R Z6270 u116 116),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2301 45),Z7154,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u84 Z925 84),Z5616,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1604,Z6482,Z1604,Z1604⟩,⟨(R u49 Z2496 49),Z7491,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,Z5980,Z1177,Z1177⟩,⟨(R u40 Z1936 40),Z6768,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2782,(R Z7720 u116 116),Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R (R (R Z351 u67 67) u72 72) u103 103),(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨Z1354,Z6134,Z1354,Z1354⟩,⟨Z2182,(R Z7016 u116 116),Z2182,Z2182⟩,(R Z2993 u124 124)⟩,⟨⟨Z618,Z5421,Z618,Z618⟩,⟨(R u93 Z1493 93),Z6364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z7220,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3317⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z5669 u60 60) u124 124),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1734 u33 33),Z6526,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2529 49),Z7515,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4763 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z6016,Z1200,Z1200⟩,⟨(R Z1976 u104 104),Z6834,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2820,Z7761,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4903 u8 8) u72 72),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1383,Z6184,Z1383,Z1383⟩,⟨Z2222,Z7082,Z2222,Z2222⟩,Z3042⟩,⟨⟨(R u80 Z712 80),Z5492,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),Z6404,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z7309,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3366⟩,⟨⟨Z1042,Z5752,Z1042,Z1042⟩,⟨Z1765,Z6576,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z7546 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4806 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z6056,Z1236,Z1236⟩,⟨(R u40 Z2041 40),Z6887,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2850 40),Z7830,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5145 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1404,Z6220,Z1404,Z1404⟩,⟨Z2242,(R Z7112 u116 116),Z2242,Z2242⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z819 80),(R (R Z5584 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),Z6442,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z7346,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3488⟩,⟨⟨Z1112,(R (R Z5811 u60 60) u124 124),Z1112,Z1112⟩,⟨(R u40 Z1825 40),Z6644,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7638,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z5942,Z1146,Z1146⟩,⟨(R (R Z1867 u104 104) u116 116),Z6704,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2769,Z7694,Z2769,Z2769⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1336,Z6106,Z1336,Z1336⟩,⟨Z2158,Z6971,Z2158,Z2158⟩,Z2946⟩,⟨⟨(R u12 Z568 12),Z5234,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1468 29),Z6278,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z7176,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z934 u81 81),(R (R Z5644 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6494,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z7498,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z5988,Z1186,Z1186⟩,⟨Z1956,Z6794,Z1956,Z1956⟩,⟨Z2786,Z7727,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4875 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,(R Z6146 u116 116),Z1358,Z1358⟩,⟨Z2186,Z7039,Z2186,Z2186⟩,Z2997⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5440 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z6376,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z7231,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3325⟩,⟨⟨(R u84 Z1020 84),(R (R Z5702 u60 60) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1749,Z6542,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z7522,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4769 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1210,Z6024,Z1210,Z1210⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6843,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R Z2834 u103 103),Z7779,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z474 12),Z5095,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1388,Z6192,Z1388,Z1388⟩,⟨Z2229,Z7086,Z2229,Z2229⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z745 u16 16),Z5521,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z6414,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z7318,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3410⟩,⟨⟨(R u93 Z1070 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6584,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),(R Z7553 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3716⟩⟩,⟨⟨⟨Z247,(R (R Z4812 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1251 u72 72),Z6064,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2084 45),Z6901,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2859 40),Z7846,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z512,Z5156,Z512,Z512⟩,⟨Z1408,Z6240,Z1408,Z1408⟩,⟨(R u12 Z2255 12),Z7119,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5593,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),Z6454,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z7363,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3495⟩,⟨⟨Z1124,(R (R Z5844 u60 60) u124 124),Z1124,Z1124⟩,⟨(R u40 Z1829 40),(R Z6660 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2713 113),Z7653,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3857,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,Z5960,Z1154,Z1154⟩,⟨Z1871,Z6724,Z1871,Z1871⟩,⟨Z2774,Z7703,Z2774,Z2774⟩⟩,⟨⟨Z314,(R (R Z4850 u8 8) u72 72),Z314,Z314⟩,⟨Z1346,Z6116,Z1346,Z1346⟩,⟨Z2171,Z6985,Z2171,Z2171⟩,(R Z2970 u60 60)⟩,⟨⟨(R u12 Z575 12),Z5258,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1485 93),Z6288,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z7203,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5650 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u80 Z1640 80),Z6508,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7505,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z5996,Z1192,Z1192⟩,⟨Z1968,Z6809,Z1968,Z1968⟩,⟨Z2796,(R Z7735 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4890 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z6156,Z1368,Z1368⟩,⟨Z2197,(R Z7047 u116 116),Z2197,Z2197⟩,Z3018⟩,⟨⟨Z671,Z5462,Z671,Z671⟩,⟨(R u29 Z1501 29),Z6384,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R Z7251 u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨(R u84 Z1027 84),(R (R Z5714 u60 60) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1754,Z6550,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7527,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4780 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6036,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u39 Z1996 39),(R Z6863 u116 116),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2838 u103 103),Z7789,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z492,Z5108,Z492,Z492⟩,⟨Z1393,Z6200,Z1393,Z1393⟩,⟨Z2233,Z7091,Z2233,Z2233⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 Z756 80),Z5531,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1534 93),(R Z6426 u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7332,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3454⟩,⟨⟨(R u93 Z1083 93),Z5782,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6594,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7586,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4816 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),Z6076,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6910,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u128 Z2881 128)⟩,⟨⟨Z524,Z5176,Z524,Z524⟩,⟨Z1412,Z6248,Z1412,Z1412⟩,⟨Z2270,Z7128,Z2270,Z2270⟩,Z3211⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5597,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z6466,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z7380,Z2435,Z2435⟩,Z3503⟩,⟨⟨Z1133,(R (R Z5850 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1833,Z6676,Z1833,Z1833⟩,⟨(R u113 Z2726 113),Z7658,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1161,Z5968,Z1161,Z1161⟩,⟨(R u109 Z1917 109),Z6753,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z7715,Z2778,Z2778⟩⟩,⟨⟨Z340,(R (R Z4858 u8 8) u72 72),Z340,Z340⟩,⟨Z1350,Z6126,Z1350,Z1350⟩,⟨Z2178,(R Z6995 u116 116),Z2178,Z2178⟩,Z2989⟩,⟨⟨(R u12 Z585 12),(R (R Z5295 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1489 93),Z6356,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z7208,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u84 Z967 84),Z5659,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6516,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2525 49),Z7509,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4756 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,(R Z6008 u116 116),Z1196,Z1196⟩,⟨(R Z1972 u104 104),Z6829,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u39 Z2803 39),Z7751,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1378,Z6170,Z1378,Z1378⟩,⟨Z2212,Z7056,Z2212,Z2212⟩,(R Z3024 u60 60)⟩,⟨⟨(R u80 Z708 80),Z5472,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z6392,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z7285,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R (R Z5735 u60 60) u124 124),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1760 u97 97),Z6558,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2576 49),Z7534,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3649⟩⟩,⟨⟨⟨Z218,(R (R Z4801 u8 8) u72 72),Z218,Z218⟩,⟨Z1229,Z6048,Z1229,Z1229⟩,⟨(R u40 (R u39 Z2033 39) 40),(R Z6869 u116 116),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R u40 Z2843 40),(R Z7820 u116 116),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z504,Z5128,Z504,Z504⟩,⟨Z1400,(R Z6212 u116 116),Z1400,Z1400⟩,⟨Z2238,Z7103,Z2238,Z2238⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z776,(R (R Z5548 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1554 29),Z6434,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z7339,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3460⟩,⟨⟨Z1101,(R (R Z5787 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1821,Z6634,Z1821,Z1821⟩,⟨(R (R Z2650 u20 20) u60 60),Z7633,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3756⟩⟩,⟨⟨⟨Z283,(R (R Z4825 u8 8) u72 72),Z283,Z283⟩,⟨(R Z1304 u81 81),Z6084,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2133 u97 97),Z6920,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2916⟩,⟨⟨Z554,(R (R Z5187 u60 60) u124 124),Z554,Z554⟩,⟨(R u12 Z1419 12),Z6256,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7138,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z921 84),Z5608,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1592 93),Z6474,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7390,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3528⟩,⟨⟨Z1137,(R (R Z5866 u60 60) u124 124),Z1137,Z1137⟩,⟨(R u40 Z1837 40),Z6682,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2743,Z7671,Z2743,Z2743⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32483 ok32483)
