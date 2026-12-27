import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 6124994650483552600078) (lf 57349)) (node (lf 1368103) (lf 109956397858883) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 1008916274136809512) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 1044920335097200652) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205138888510980100) (lf 3293509) (lf 8560036929110215540756) (lf 9740205138888510980100)) (node (lf 34637770711055) (lf 94566456066064) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710733) (lf 864786794422992942) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 882796796832153638) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250851336) (lf 4496621584) (lf 1062946280089419812) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 8264925057125391384604) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 900825483825446976) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513108) (lf 1130538762238869612) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 237595) (lf 10939777064) (lf 1098986073030033476) (lf 237595)) (node (lf 417835) (lf 7379562407478526738462) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1135019264740130892) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 8781532959386884407304) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3260709) (lf 6789149494732342476814) (lf 1335435)) (node (lf 31338833174537) (lf 1117009266760155220) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 1117015860944044072) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1062934733740933134) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3359067) (lf 8560226080294565445652) (lf 13624500363)) (node (lf 131403384938639) (lf 105558351282192) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 9298276001523035996206) (lf 121510062301381) (lf 121510062301381)) (node (lf 110621361574202983892762670) (lf 138001864065092) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981046450943836164) (lf 138546787147792) (lf 8560226089090658467876) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 864776898818342940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1008911876090347584) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775538391) (lf 792714907404632072) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8117414155484147122316) (lf 810743601377476654) (lf 9002893914660080746552) (lf 8117414155484147122316)) (node (lf 2056363) (lf 1116979577060179998) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1117009264277127252) (lf 16980353229) (lf 16980353229)) (node (lf 1040481) (lf 8559928838321111941132) (lf 1040481) (lf 1040481)))) (node (node (node (lf 11074084997) (lf 3522861) (lf 7231952417295469838350) (lf 11074084997)) (node (lf 11745452171) (lf 138546921832515) (lf 11745452171) (lf 11745452171)) (node (lf 15436791942) (lf 864785691690139692) (lf 15436791942) (lf 15436791942)) (node (lf 2023655) (lf 1130533258775068692) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 3285391) (lf 8560036930209727168534) (lf 112711552835717)) (node (lf 12282405043) (lf 112158642372624) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 98964502855732) (lf 52232238784527) (lf 52232238784527)) (node (lf 1657385143260479568) (lf 1062950677531951160) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47830836371475) (lf 954852741669879836) (lf 1107982276497424422) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 963856090620674076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167561) (lf 9298276011418640646208) (lf 5839167561) (lf 5839167561)) (node (lf 991351) (lf 7231862342004387381256) (lf 991351) (lf 991351))) (node (node (lf 1581213) (lf 98966985883700) (lf 9076861048134287851600) (lf 1581213)) (node (lf 16980123837) (lf 900814488306286632) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 1130493675550572552) (lf 15101321375) (lf 15101321375)) (node (lf 3219847) (lf 9076536751577721241612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3309881) (lf 6789077440436839301140) (lf 9597689991)) (node (lf 130304007577765) (lf 98959536488464) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012041) (lf 7896161321232462676012) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 96768029392923) (lf 1925227) (lf 1925227))) (node (node (lf 81605370651179753903570950) (lf 3375485) (lf 8707745990788493377558) (lf 81605370651179753903570950)) (node (lf 93089501971846011145191444) (lf 7895918118056491204636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 9150485880549023481910) (lf 5436448841) (lf 5436448841)) (node (lf 112434676557187077582258228) (lf 1130538760359821392) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 118209782145171) (lf 1116982328389730334) (lf 9002947947960004640806) (lf 118209782145171)) (node (lf 106115288719541) (lf 7895981169550786134046) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 9298276015816687157320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775456441) (lf 936845488643768328) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 24741763391493) (lf 1135007172595253302) (lf 24741763391493) (lf 24741763391493)) (node (lf 4228243487) (lf 918834384642424872) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1071941932593037320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 8707691942095406694412) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 7674521152677973508110) (lf 155655)) (node (lf 88859811120682653817520134) (lf 954875282128011340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 869299194305118384) (lf 112155421147176) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 1098963530625744908) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083120300036) (lf 3457357) (lf 882802293920530452) (lf 9740205152083120300036)) (node (lf 11142328842320922066958) (lf 1116988373152940048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 1008901980485697582) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 1044926383417786406) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5570207763) (lf 100066497314832) (lf 7231952429390097743908) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 7896017197248293535772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 9150485886046581620800) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298262528114529304756) (lf 5534653800828964536328) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 864785697394393132) (lf 1071971072335528016) (lf 1269907)) (node (lf 1548467) (lf 7896071241543333707806) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1117010363385823310) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 8707800026287440527368) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 872488965) (lf 3211559) (lf 8707610878401625505806) (lf 872488965)) (node (lf 57728185999397) (lf 116556688949315) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276964864197) (lf 136347898544168) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986815079) (lf 738675560972320788) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888523) (lf 3539291) (lf 9003056024455457079316) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 1116998268757737488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 7379562419573154644020) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040935598) (lf 138004279984232) (lf 16040935598) (lf 16040935598))) (node (node (lf 14295408787) (lf 711654507528044572) (lf 9076734923155465437220) (lf 14295408787)) (node (lf 135802505339063) (lf 7822338307344378200092) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364884) (lf 7896161332227578953792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775308983) (lf 6051207670890045292552) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551816850382935736334) (lf 954858789453594670) (lf 8781695115361749106744) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 8265096195010743402526) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1117010363788755030) (lf 1826911) (lf 1826911)) (node (lf 8389599329) (lf 8707529812508821061644) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 9002839848374808018958) (lf 13221601413)) (node (lf 24741897609229) (lf 900805692213133328) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 9150449846254446313516) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274537) (lf 747682760361295894) (lf 7047274537) (lf 7047274537))) (node (node (lf 918828891447050372) (lf 3195253) (lf 828759098526203926) (lf 918828891447050372)) (node (lf 16308953267) (lf 8456355856) (lf 16308953267) (lf 16308953267)) (node (lf 12322920481182758551566) (lf 9150593965840568942644) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044238822162438) (lf 89620667678748) (lf 8707691956389057855526) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 9298275991627431346204) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967253) (lf 9150503904843137646664) (lf 8120967253) (lf 8120967253)) (node (lf 8121147449) (lf 8781388844198808289288) (lf 8121147449) (lf 8121147449))) (node (node (lf 123158188507292) (lf 1116991674574110772) (lf 9076870070726705397868) (lf 123158188507292)) (node (lf 12684992669) (lf 1116987273641295912) (lf 12684992669) (lf 12684992669)) (node (lf 794705) (lf 96767426232328) (lf 794705) (lf 794705)) (node (lf 3293443) (lf 7674593209172499939340) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 8707538824106122330132) (lf 11208351879)) (node (lf 103915460010125) (lf 112155286634512) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 9150548925446248644652) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 828752501791981604) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206178758790) (lf 3539325) (lf 9076861016248450646038) (lf 783713206178758790)) (node (lf 101716973740197) (lf 819740897712603164) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1008906378532208694) (lf 6510223433) (lf 6510223433)) (node (lf 136905641320661) (lf 1130534363923857512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237141) (lf 86869874860062) (lf 9076861025044543668262) (lf 1237141)) (node (lf 136902151184567) (lf 8264925058224903012382) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056413) (lf 1117004865827618892) (lf 2056413) (lf 2056413)) (node (lf 136905708437688) (lf 1098975075229401096) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88255274414894044227608610) (lf 105564055650368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 1116992771199516712) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1107970729612066824) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 9076734909961325903884) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 9076473702282449567758) (lf 1106053)) (node (lf 127005875298439) (lf 112161125810252) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 1135019264605519912) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130494775464869902) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3457359) (lf 7674674278363839266836) (lf 1138699)) (node (lf 105015240155303) (lf 954862082686615568) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 8265096203806836424750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 1071947981182058534) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161207443) (lf 112155286855696) (lf 8781478931584518651940) (lf 14161207443)) (node (lf 31339772796967) (lf 7379562406379015110684) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 7822338327135587500096) (lf 7852433477) (lf 7852433477)) (node (lf 66528440148023) (lf 8559919828922833928200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478020865789331144716) (lf 954857689941966892) (lf 1071984266475061352) (lf 10478020865789331144716)) (node (lf 1564851) (lf 864777998329970718) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 123153758814286) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 8781695088973470040072) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 828759097989333006) (lf 1409392645)) (node (lf 1400875) (lf 117656200593475) (lf 1400875) (lf 1400875)) (node (lf 1026937276964839556) (lf 7527082324569524437036) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798631) (lf 96766956363796) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3195235) (lf 792723704437309462) (lf 42334217707533)) (node (lf 105564995961004) (lf 1008916274136809488) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 7896071253637961613364) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976913) (lf 138004682637422) (lf 7449976913) (lf 7449976913))) (node (node (lf 12147925125) (lf 810737553593761820) (lf 9076897052742051069988) (lf 12147925125)) (node (lf 100617327796375) (lf 963856087936253980) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 954868682575216704) (lf 7986667543) (lf 7986667543)) (node (lf 1117028513516142774) (lf 7231799291609604079624) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10671546511) (lf 1116988376039227438) (lf 8707800059272789360708) (lf 10671546511)) (node (lf 4094074909) (lf 963857190132301854) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1135030259856408672) (lf 6510338079) (lf 6510338079)) (node (lf 8389402689) (lf 7674521151578461880332) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 8781587005880947834894) (lf 7231862348606289805445)) (node (lf 11068532857727317475340) (lf 864777994168942608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7047094345) (lf 8265042159511796252716) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 882790749182656534) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3211639) (lf 1062946279149895702) (lf 1171471)) (node (lf 31339638579221) (lf 117656200593424) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 1135006070600597556) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 1071964473856475204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 810737553727979550) (lf 7674728331454972461094) (lf 14429642899)) (node (lf 66524816023607) (lf 819741997224230942) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248285167688) (lf 1135017065582280776) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528306077753) (lf 6789149491433807593480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 1008901980485435432) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 882790748243132424) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 936845488912203788) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3375425) (lf 7231862348601457147924) (lf 1368199)) (node (lf 8707709976289488486564) (lf 136347495235600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 1008900882987483180) (lf 5167996939) (lf 5167996939)) (node (lf 68726792478797) (lf 1130517866685792292) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95668115988614) (lf 3441023) (lf 7674593222366639472676) (lf 95668115988614)) (node (lf 134702322573461) (lf 1008892084880736284) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 9150548930943806783542) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028069) (lf 1130538761970434152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1515671) (lf 105564055535656) (lf 1062950678941237304) (lf 1515671)) (node (lf 16711622837) (lf 7084360459103108497438) (lf 16711622837) (lf 16711622837)) (node (lf 2056415) (lf 954875279644983372) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 8560117987306438590472) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 1008911876090232867) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 105558351282216) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 738675560435449868) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 9076861010750892507148) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 7231862345302922264590) (lf 1138823)) (node (lf 8486322024707295297670) (lf 10939777102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 1117009263874179112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 882790748645785614) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3211609) (lf 9076626827968315326484) (lf 11476770955)) (node (lf 131404458762415) (lf 1008906378532012048) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 963865986225324078) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 101166881374235) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465171) (lf 123156241842192) (lf 8560172045895129923620) (lf 29139004465171)) (node (lf 30239992635415) (lf 7896071240443822080028) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 9298077853035035983936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 113039213253971786519593046) (lf 792711608869699592) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 85837127663780156267462668) (lf 1135001675037114412) (lf 7674728341350577111096) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 7896125284738862252062) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 9150593983432754987092) (lf 15101304989) (lf 15101304989)) (node (lf 8523849793) (lf 9076861008551869251592) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 1062946278613024782) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1135043456478969976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15436792008) (lf 8264961094718503436332) (lf 15436792008) (lf 15436792008)) (node (lf 15638257831) (lf 1130517865612050452) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 792724803948953622) (lf 81000834017446539126980612)) (node (lf 12886352044) (lf 112155421147152) (lf 12886352044) (lf 12886352044)) (node (lf 8707800064226900869260) (lf 900818889976905780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893033) (lf 882806692436803640) (lf 893033) (lf 893033))) (node (node (lf 117110136348821) (lf 918823944650850332) (lf 1044931881714122790) (lf 117110136348821)) (node (lf 135801968320663) (lf 9150539909450900865052) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038103) (lf 963875881829974080) (lf 14967038103) (lf 14967038103)) (node (lf 66528440393833) (lf 8781325793804024987656) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302685) (lf 95665967882286) (lf 9003074065242245660740) (lf 1302685)) (node (lf 8389107741) (lf 9298275992726942973982) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 698136016694919176) (lf 8523604047) (lf 8523604047)) (node (lf 794689) (lf 7231862344203410636812) (lf 794689) (lf 794689)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8781713106670514438158) (lf 2617319431)) (node (lf 97318390292621) (lf 1134993975837704208) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 8265060173910305767468) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 1130533258909286422) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789811215) (lf 3342711) (lf 7231952421693516349462) (lf 43432789811215)) (node (lf 64325255864357) (lf 136347898544144) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523123217) (lf 8265006136212335362102) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 1062963871671484496) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 918823944785068062) (lf 9002893904764476096550) (lf 12282159239)) (node (lf 66524816023593) (lf 1116979577059868702) (lf 66524816023593) (lf 66524816023593)) (node (lf 761931) (lf 9298113886230101524552) (lf 761931) (lf 761931)) (node (lf 991289) (lf 9002758780282980319240) (lf 991289) (lf 991289))) (node (node (lf 1400995) (lf 963870386754863158) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 1116991671687872552) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 1044920334828765192) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 1107982274752593932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541129293829) (lf 3178821) (lf 792724803814735892) (lf 22541129293829)) (node (lf 8707709976289488437388) (lf 918828887084204048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128656552321162) (lf 810743598894448686) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792233005) (lf 96768164585510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 89620666875920) (lf 828759099465728036) (lf 44531361898505)) (node (lf 134702591025317) (lf 7379472334386467536924) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097864) (lf 1008906380545622070) (lf 15034097864) (lf 15034097864)) (node (lf 136905641205941) (lf 1130537662727225452) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416360585) (lf 116559171977256) (lf 936856486444400708) (lf 12416360585)) (node (lf 499755) (lf 819741998834958366) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 9150593979034708475980) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 9076626821371245559816) (lf 2056427) (lf 2056427))) (node (node (lf 1026919682631049378) (lf 1135012670153392192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702584) (lf 1135012667535654952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 882790748511567884) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6789068429939049660430) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 792716007318929422) (lf 155653)) (node (lf 30239724216359) (lf 112155421147171) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559225) (lf 1117002666804314152) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 1130531059214909452) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 8707610881700160389140) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 918829986595848208) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 8265042160611307880494) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 1130511269750145062) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250834952) (lf 94568939094032) (lf 1071953479344177188) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 783712105525526556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 7822320312737077985344) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618513076) (lf 1099009161364930670) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 253979) (lf 783720904101576748) (lf 1107993272284790852) (lf 253979)) (node (lf 1007659) (lf 7527136360068471586846) (lf 1007659) (lf 1007659)) (node (lf 6510321749) (lf 1008922871206674510) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 9002893888271801679880) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3309861) (lf 7231871352502177021966) (lf 1335443)) (node (lf 57728185999399) (lf 1135023665269669972) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 1135030259721961512) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 1130533258372415502) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 8707800032884510294036) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 954868679756480528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 1116988373556199470) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040935654) (lf 114361021718608) (lf 16040935654) (lf 16040935654))) (node (node (lf 10182981059645083369476) (lf 10939777040) (lf 8707800041680603316260) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 7527172387765978988572) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1116998268757852224) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538359) (lf 6789068426640514777096) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302559) (lf 819750800632234030) (lf 9076680890955053170744) (lf 1302559)) (node (lf 2056347) (lf 1134993975838097438) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1135023662786642004) (lf 14832738461) (lf 14832738461)) (node (lf 1040449) (lf 6051198665889813790732) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 7674674275065304383502) (lf 13221568645)) (node (lf 15772016811) (lf 711654505045000208) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 7822284272944942678060) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1071941933398343700) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 3408241) (lf 8707610882799672016918) (lf 112711552966797)) (node (lf 12148170899) (lf 123151745400848) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 8265096207105371308084) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 1130533261190987832) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327047) (lf 963856087935901724) (lf 7231952430489609371686) (lf 30238650327047)) (node (lf 9076653869361651826838) (lf 9150593952646429409308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272585) (lf 1116998269160849472) (lf 6510272585) (lf 6510272585)) (node (lf 8121147449) (lf 7674584199774221926408) (lf 8121147449) (lf 8121147449))) (node (node (lf 1843357) (lf 954862087988478004) (lf 8781713156148537688168) (lf 1843357)) (node (lf 12685058221) (lf 918828887084204072) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 747682759421771784) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 792724803277864972) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 7231799298206673846292) (lf 11208302727)) (node (lf 103915728511117) (lf 100059182333968) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 8265096202707324796972) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 96768030367780) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 8781532967083465801750) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 8264852999531353325596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 900819989488533558) (lf 6510223437) (lf 6510223437)) (node (lf 112434528969722038816768052) (lf 1062977065811017832) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118208171532423) (lf 1134996726899245086) (lf 9076734924254977064998) (lf 118208171532423)) (node (lf 12416639157) (lf 8264916051025648255006) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1117002667207360584) (lf 1827037) (lf 1827037)) (node (lf 136905641238713) (lf 1044931879700856840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29140078338053) (lf 100066497904694) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 100060793061416) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1071931486360158216) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 9002839847275296391180) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3440925) (lf 8559964868217642598414) (lf 286727)) (node (lf 88859811120685952352403462) (lf 1008918477656555596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 954875276826345512) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1107970729880502284) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3539277) (lf 936845489449074708) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 1135002771930857488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 1116988373153202222) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598604) (lf 1130531060959739942) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 105564055535632) (lf 7674674287159932289060) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 8264952078723155656732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 9298059838636526469184) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 792710509358055432) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1098992670099800144) (lf 1269899)) (node (lf 1548459) (lf 8265006123018195828766) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 117656200593486) (lf 6241820701) (lf 6241820701)) (node (lf 1139548160517701820) (lf 8781587002582412951560) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 8781397854696597929998) (lf 1409359877)) (node (lf 57727112224777) (lf 1117010366271782998) (lf 57727112224777) (lf 57727112224777)) (node (lf 954875284611965060) (lf 138546921832488) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274535) (lf 747682760227078164) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217674763) (lf 3318163) (lf 9003074038853966594068) (lf 42334217674763)) (node (lf 8781505959783715618958) (lf 1135012667535654928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 7527136372163099492404) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902830) (lf 129754184507500) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339626131) (lf 89620666974236) (lf 8707908128071660404772) (lf 99516339626131)) (node (lf 101717107859607) (lf 7896125283639350624284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 8265096213702441074752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805995245751) (lf 6124994647185017716744) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960965571011592206) (lf 1008901980485435427) (lf 9076843020541638803512) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 954849990877544478) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1135024762298269782) (lf 6510338135) (lf 6510338135)) (node (lf 8389599297) (lf 792716007184711692) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 8560172033800502018062) (lf 11074183301)) (node (lf 59926403915789) (lf 1008892084880637968) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 9298023798844391161900) (lf 7047028805) (lf 7047028805)) (node (lf 7047258153) (lf 1130494776001740822) (lf 7047258153) (lf 7047258153))) (node (node (lf 918828892453707914) (lf 3277173) (lf 882802294054748182) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 1008922871206674448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 9298167918430513791028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 1130531062973005892) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044239291965446) (lf 89620801191966) (lf 8781478932684030279718) (lf 10256777044239291965446)) (node (lf 31339772813353) (lf 1116978477951549468) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120868937) (lf 9298077857433082495048) (lf 8120868937) (lf 8120868937)) (node (lf 991349) (lf 9002749773083725561864) (lf 991349) (lf 991349))) (node (node (lf 1335331) (lf 1135006073083625524) (lf 9076897092324469669996) (lf 1335331)) (node (lf 16980091053) (lf 1135001672419213352) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 96766151057416) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 9002758782482003574796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 3506491) (lf 6125057704176870785044) (lf 1171591)) (node (lf 130303739076749) (lf 5234819088) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 963864886713696300) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 1130504672546062372) (lf 15772246187) (lf 15772246187))) (node (node (lf 86871016292486) (lf 3359103) (lf 792724804888477732) (lf 86871016292486)) (node (lf 134702591025331) (lf 864776894657396764) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436416017) (lf 100064014483510) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320629) (lf 1099005862830047336) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659209) (lf 94568939094056) (lf 882806693846089784) (lf 10134659209)) (node (lf 16711622839) (lf 9150368773764572102686) (lf 16711622839) (lf 16711622839)) (node (lf 1810587) (lf 112158642389068) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933496) (lf 1107982274484158472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274378863047984037892) (lf 105558351306816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 100064014286888) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 698136016963354636) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 8707908114877520871436) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 6125057700878335901710) (lf 1138821)) (node (lf 1035927981531652258) (lf 112158642372675) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412161093) (lf 112158642372648) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 96767426281486) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3539279) (lf 8560117993903508357140) (lf 1006739467)) (node (lf 97318524477583) (lf 1008905279020367888) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 9298113871936450363438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1130534359494672422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161436819) (lf 10939383824) (lf 9002839860469435924516) (lf 14161436819)) (node (lf 31339772698647) (lf 7527136358968959959068) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704818709) (lf 7896125303430559924288) (lf 5704818709) (lf 5704818709)) (node (lf 69826975260727) (lf 8781280757807751200776) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10478164980977407000588) (lf 963864884028997667) (lf 1108013063494090856) (lf 10478164980977407000588)) (node (lf 1564843) (lf 9298059819944828796958) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1135043453861691470) (lf 15101305045) (lf 15101305045)) (node (lf 8523849849) (lf 9076842994153359736840) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 882802293517877262) (lf 2483134469)) (node (lf 3154485291) (lf 1117015863829921888) (lf 3154485291) (lf 3154485291)) (node (lf 15503909065) (lf 7896017206044386557996) (lf 15503909065) (lf 15503909065)) (node (lf 16040927463) (lf 138000521658388) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3309923) (lf 7231862349700968775702) (lf 42334217805837)) (node (lf 11879694508) (lf 1117002666804314128) (lf 11879694508) (lf 11879694508)) (node (lf 130306960629901) (lf 8265006135112823734324) (lf 130306960629901) (lf 130306960629901)) (node (lf 909417) (lf 134152231018612) (lf 909417) (lf 909417))) (node (node (lf 14295408773) (lf 819744752848519196) (lf 828759099599945766) (lf 14295408773)) (node (lf 135801968418983) (lf 1008892084881047580) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650899) (lf 8265105220901695832128) (lf 16577650899) (lf 16577650899)) (node (lf 9150697582724241866934) (lf 7674521149379438624776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12819095695) (lf 1135002774548742190) (lf 9002947964452679057476) (lf 12819095695)) (node (lf 8389107765) (lf 9150593953745941037086) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1135043453995942008) (lf 6376054863) (lf 6376054863)) (node (lf 991329) (lf 6125057699778824273932) (lf 991329) (lf 991329)))) (node (node (node (lf 1105927) (lf 3506485) (lf 9076734911060837531662) (lf 1105927)) (node (lf 11068532865973856059404) (lf 918821190502694928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436416009) (lf 900814491930394668) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 1044920335768289302) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 17043571204107) (lf 3252619) (lf 1071953478404653078) (lf 17043571204107)) (node (lf 29140480991253) (lf 1117015860944044048) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 7379562420672666271798) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 1098986071620747332) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 819744752982736926) (lf 8560172046994641551398) (lf 10671546503)) (node (lf 66524279136297) (lf 864777994169024542) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248956272712) (lf 109959619133512) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121131065) (lf 7674593206973476683784) (lf 8121131065) (lf 8121131065))) (node (node (lf 417827) (lf 918834390481076278) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 864790088797028392) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 1130511267736879112) (lf 942181) (lf 942181)) (node (lf 3514795) (lf 1044931879969292300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3408193) (lf 7674584206371291693076) (lf 1122313)) (node (lf 8707655931444491223180) (lf 8456044560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 1116987274044571692) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 1044925283906158628) (lf 8389501005) (lf 8389501005))) (node (node (lf 783713206178758790) (lf 3473791) (lf 8560036937906308562980) (lf 783713206178758790)) (node (lf 103916265447589) (lf 1116978477548240924) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 963870384271835190) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028053) (lf 1071986464089030764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416376969) (lf 109962102112296) (lf 1071957878195994680) (lf 12416376969)) (node (lf 16711688377) (lf 8264952079822667284510) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 8265105227498765598796) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 8707691939896383438856) (lf 1040507) (lf 1040507))) (node (node (lf 125906229502117) (lf 1008911880586788928) (lf 125906229502117) (lf 125906229502117)) (node (lf 864796144030826654) (lf 954868679756480552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925283) (lf 96767426265100) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 5534689832924518449166) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 7674584203072756809742) (lf 1204359)) (node (lf 31338833174565) (lf 8456355907) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 116556688949288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 936833944174329870) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3277145) (lf 7674728321559367811092) (lf 13624254603)) (node (lf 131403519221903) (lf 100064014286864) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 9150593962542034059310) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735087) (lf 101166882185272) (lf 8523735087) (lf 8523735087))) (node (node (lf 46731190509587) (lf 123151745310736) (lf 8707745998485074772004) (lf 46731190509587)) (node (lf 65424633258023) (lf 8265006121918684200988) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 918839885556187200) (lf 134704470319301) (lf 134704470319301)) (node (lf 113039213253971786519461942) (lf 7674485120582419595272) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10537312397) (lf 1135001672419401772) (lf 8560172056890246201400) (lf 10537312397)) (node (lf 1466523) (lf 8265060166213724373022) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 9298167936022699835476) (lf 14832804045) (lf 14832804045)) (node (lf 1040505) (lf 9003083039456151584776) (lf 1040505) (lf 1040505)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 1071953477867782158) (lf 4630814725)) (node (lf 11745468587) (lf 136350381621368) (lf 11745468587) (lf 11745468587)) (node (lf 14362935430) (lf 819749698637578284) (lf 14362935430) (lf 14362935430)) (node (lf 16577847527) (lf 1044920335634071572) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 3342697) (lf 6789149499130388987926) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 954875276826345488) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 8265060178308352278580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 1130517868027969592) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822230220957683957892) (lf 918820090991370268) (lf 1062946280223637542) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 954848891365916700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 9150593972437638709312) (lf 16577650839) (lf 16577650839)) (node (lf 8121147509) (lf 6125057697579801018376) (lf 8121147509) (lf 8121147509))) (node (node (lf 15100797085) (lf 819754099167117364) (lf 9076861041537218084932) (lf 15100797085)) (node (lf 12953559221) (lf 1116979577463177246) (lf 12953559221) (lf 12953559221)) (node (lf 6375989279) (lf 698139315229851656) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 7674584201973245181964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3178809) (lf 9076861011850404134926) (lf 1543626759)) (node (lf 130304007577771) (lf 86869874556944) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495625) (lf 918828890439909420) (lf 13490495625) (lf 13490495625)) (node (lf 1117020816129425608) (lf 1098963531296833558) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 43433863553039) (lf 3449251) (lf 8560117995003019984918) (lf 43433863553039)) (node (lf 64325255864341) (lf 138546921832464) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 9298023804341949300790) (lf 6510223439) (lf 6510223439)) (node (lf 68727329169461) (lf 1130533262801600592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 954852741804097566) (lf 8560226090190170095654) (lf 14429642887)) (node (lf 11511308765289750364200) (lf 86869874638878) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1007709) (lf 9150593976835685220424) (lf 1007709) (lf 1007709)) (node (lf 8121032761) (lf 9076545756577952743432) (lf 8121032761) (lf 8121032761))) (node (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 98964502642728) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 1130531058946473992) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 7231952416195958210572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40134925950981) (lf 3195205) (lf 6789149498030877360148) (lf 40134925950981)) (node (lf 1433647) (lf 1008900880973791248) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8264961095818015064110) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 138000521805862) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44531361882121) (lf 85766403489808) (lf 882802294994272292) (lf 44531361882121)) (node (lf 134702591025301) (lf 7895981168451274506268) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1116992771602710582) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 1108015258624950299) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1515657) (lf 123156241842216) (lf 1044942877501489220) (lf 1515657)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1008918475173527628) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701))) (node (node (lf 1026915284114751620) (lf 1135012667535679552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 105561572507688) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 936833944040112140) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 7674512145478718750734) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548869) (lf 3326231) (lf 6789077437138304417806) (lf 548869)) (node (lf 88858040197222780681601030) (lf 112161125417036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559217) (lf 1135017065582231592) (lf 12953559217) (lf 12953559217)) (node (lf 7315693637) (lf 1062934733606715404) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205152082650513412) (lf 3375437) (lf 8781397857995132813332) (lf 9740205152082650513412)) (node (lf 11142112669538808283150) (lf 95662746484752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 900815591442022446) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 936839992360697894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 95668450738192) (lf 1098975077108449316) (lf 1204243)) (node (lf 9002857885867424759972) (lf 7084360458003596869660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 7896107289032050409536) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618382004) (lf 1108016360619688046) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1286299) (lf 810742501865848876) (lf 1044949474571255888) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 864777995108745246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1117009263874179150) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 9076680864566774104072) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 729663413244969092) (lf 3326245) (lf 7674593210272011567118) (lf 729663413244969092)) (node (lf 57727112241161) (lf 1135023662652096579) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 123153758814248) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1098963530759962638) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3473755) (lf 9002947938064399990804) (lf 1155085)) (node (lf 8781505959783715651750) (lf 963875879145439248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1135002772065714222) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 138002669371472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645553156100) (lf 8456265744) (lf 8781587017975575740452) (lf 10182981059645553156100)) (node (lf 135802102669491) (lf 8265042150715703230492) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 1135012667535769664) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775440087) (lf 8707529810309797806088) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 34636696838159) (lf 864786796906020910) (lf 8560226100085774745656) (lf 34636696838159)) (node (lf 9224227824150015983770) (lf 86869874950174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 8523620417) (lf 792714907673067532) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 8560117990604973473806) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 85764591550480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 7896071249239915102252) (lf 5436416069) (lf 5436416069)) (node (lf 1892519) (lf 1098963531162615828) (lf 1892519) (lf 1892519))) (node (node (lf 774704907278172292) (lf 3457393) (lf 8781397859094644441110) (lf 774704907278172292)) (node (lf 16308936883) (lf 136347495546896) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407095882) (lf 9298113875234985246772) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7986913395) (lf 1071957876786708536) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 1008895937198424092) (lf 7674674288259443916838) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885321) (lf 1135012667670364224) (lf 8120885321) (lf 8120885321)) (node (lf 8121147497) (lf 8560027915313891016712) (lf 8121147497) (lf 8121147497))) (node (node (lf 15101075613) (lf 963869287243235380) (lf 9003074085033454960744) (lf 15101075613)) (node (lf 12685058205) (lf 94563234840616) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 6789149493632830849036) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122439) (lf 3391803) (lf 7674521155976508391444) (lf 1122439)) (node (lf 130304812916909) (lf 105557411561488) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 9150539918246993887276) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 96768030105636) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 3416479) (lf 9076680872263355498518) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 8265060179407863906358) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187076642734132) (lf 1130533264412213352) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118209782210711) (lf 1134993975838007326) (lf 8707908129171172032550) (lf 118209782210711)) (node (lf 136901614297269) (lf 9297933719155262193694) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 1135017065716875336) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 1062946278210371592) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 55528894341157) (lf 900825483422728227) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 954863182198259752) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1130534357481406472) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 9076626823570268815372) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3473693) (lf 8781325797102559870990) (lf 548871)) (node (lf 100617059360903) (lf 1135019267223158860) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 1008918473160097832) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 698139315632504846) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004101) (lf 3359055) (lf 1044931880506163220) (lf 13490004101)) (node (lf 11142328850567594819598) (lf 95665967710224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 1135002771931119662) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1062940781927301158) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 105557613084688) (lf 8560118002699601379364) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 810733703289798684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 900825487046672448) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 94568939372588) (lf 1107999869354557520) (lf 1286173)) (node (lf 1548443) (lf 9150449838557864919070) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1117015860944044110) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 9076734907762302648328) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 9002758783581515202574) (lf 2483101701)) (node (lf 57728185999369) (lf 1135024764781297750) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026932878649892996) (lf 8264925065921484406828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986864231) (lf 1130494775867523092) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957921293) (lf 3514795) (lf 9076861015148939018260) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 105561572507664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 864790089736650804) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 138004548419692) (lf 7449976937) (lf 7449976937))) (node (node (lf 12147990677) (lf 774708756574732316) (lf 9076843009546522525732) (lf 12147990677)) (node (lf 135802102669479) (lf 8265060165114212745244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 9150539929242110165056) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805189939383) (lf 792716006916276232) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613777399830) (lf 1008901984982138926) (lf 9076861034940148318264) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 8265105202209998159902) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 9298276029010826690656) (lf 6510338127) (lf 6510338127)) (node (lf 1024097) (lf 6789077436038792790028) (lf 1024097) (lf 1024097)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 8781532962685419290638) (lf 13221666949)) (node (lf 11068316684945203691532) (lf 85770362912784) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899512329) (lf 864785694911365164) (lf 4899512329) (lf 4899512329)) (node (lf 8121032745) (lf 96767426347030) (lf 8121032745) (lf 8121032745))) (node (node (lf 7527046286980775231620) (lf 3309941) (lf 936845489583292438) (lf 7527046286980775231620)) (node (lf 1482805) (lf 116556688949264) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407095822) (lf 1008905281033994292) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16577880275) (lf 1062957274601717828) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546515) (lf 774708756708950046) (lf 9002839861568947552294) (lf 10671546515)) (node (lf 66524279136309) (lf 1134992876461064220) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549291054145634376) (lf 918844283602698312) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121131065) (lf 9076536749378697986056) (lf 8121131065) (lf 8121131065))) (node (node (lf 303139) (lf 98966986276916) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 94566456066088) (lf 16980091037) (lf 16980091037)) (node (lf 15101305041) (lf 138000521560072) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 828759097855115276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 792723704303091732) (lf 11208417415)) (node (lf 130304812884109) (lf 116553870016528) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 9150593961442522431532) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 882795697320525860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 3383707) (lf 6789149506826970382372) (lf 95667109314694)) (node (lf 99517816152213) (lf 85767141785628) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 8265096208204882935862) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 1130537662458789992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376981) (lf 95668450738216) (lf 936849889374634040) (lf 12416376981)) (node (lf 12953526453) (lf 9297942726354516951070) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 8265096220299510841420) (lf 1827027) (lf 1827027)) (node (lf 136905708339384) (lf 7231952413996934955016) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88255274414891845003001860) (lf 954868685058244672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 900825483422728232) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 698139315498287116) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 8781695091172493295628) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 792723703900438542) (lf 1204357)) (node (lf 1035923583015338118) (lf 116559171977294) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943860034904130) (lf 123151745400872) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 828747553117241358) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3424597) (lf 8707691946493453205524) (lf 2885804043)) (node (lf 131403519221927) (lf 98964502642704) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 954858786970566702) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 1098969578946330662) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7748434236364146507923) (lf 5235040272) (lf 9076626836764408348708) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 864776895597117468) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433429) (lf 8265060184905422045248) (lf 7852433429) (lf 7852433429)) (node (lf 69826975162423) (lf 6051171642093026263048) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 1071986465498316908) (lf 10478164998020038606868)) (node (lf 1564827) (lf 900806795349000222) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 136347898544206) (lf 15101305037) (lf 15101305037)) (node (lf 1040509) (lf 8781713103371979554824) (lf 1040509) (lf 1040509)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 936845489046421518) (lf 4630618117)) (node (lf 3020251147) (lf 1135030262339436640) (lf 3020251147) (lf 3020251147)) (node (lf 14430052487) (lf 8264952087519248678956) (lf 14430052487) (lf 14430052487)) (node (lf 16577798375) (lf 828747553519894548) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 7674584207470803320854) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 1135017065582231568) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132676) (lf 9298023803242437673012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 135251742646390) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295670933) (lf 864780749122306076) (lf 882802295128490022) (lf 14295670933)) (node (lf 105015642742935) (lf 85770363322396) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134423) (lf 9150548936441364922432) (lf 14430134423) (lf 14430134423)) (node (lf 1112522164304265398) (lf 8559964864919107715080) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14966579343) (lf 1135002771931029550) (lf 8707908145663846449220) (lf 14966579343)) (node (lf 4094009373) (lf 9298167906335885885470) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 129752774959212) (lf 8523604055) (lf 8523604055)) (node (lf 991297) (lf 792723703766220812) (lf 991297) (lf 991297)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 8707908115977032499214) (lf 1006706695)) (node (lf 11068532865973856010252) (lf 1008893184392282128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7047028745) (lf 7822338316140471222316) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425608) (lf 1130531059885998102) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 17043571204103) (lf 3277175) (lf 1098975076168925206) (lf 17043571204103)) (node (lf 64324987412517) (lf 1135030259721961488) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 864791189248278582) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867093) (lf 1107993270875504708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224791) (lf 864780749256523806) (lf 8707745999584586399782) (lf 12282224791)) (node (lf 35737953542185) (lf 86866653413406) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248956256328) (lf 8265096218100487585864) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 991337) (lf 8560036922513145774088) (lf 991337) (lf 991337))) (node (node (lf 1351843) (lf 100066497511478) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 954862082686615592) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 936833943771676680) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 1062946278478807052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 3473729) (lf 8560027921910960783380) (lf 22541129293831)) (node (lf 8707709976289488486540) (lf 864785690750451728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1135001672554086444) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1062939682415673380) (lf 8389500973) (lf 8389500973))) (node (node (lf 9346855575561) (lf 3506559) (lf 8707610890496253411364) (lf 9346855575561)) (node (lf 134702859493557) (lf 85770363011100) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027423944) (lf 9150593966940080570422) (lf 14027423944) (lf 14027423944)) (node (lf 139104933028021) (lf 1130534364192292972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220745) (lf 112161125400616) (lf 1098979475960266808) (lf 1220745)) (node (lf 1116998273120780468) (lf 810734802801426462) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728715) (lf 9150548943038434689100) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 8781478916191355863048) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565637) (lf 1008911876090257472) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 1008911876090232872) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 96766419492876) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 6124985643284297842702) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 8560027918612425900046) (lf 1335431)) (node (lf 22542605918217) (lf 963886874261880867) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1117010363385823272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1044920335231418382) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3293529) (lf 8560172037099036901396) (lf 11476787339)) (node (lf 96218744414351) (lf 900825483422728208) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 9298167915131978907694) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 138001058758712) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801187861) (lf 136350381572112) (lf 8781532974780047196196) (lf 46732801187861)) (node (lf 65424633159703) (lf 9150449837458353291292) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 954868679756595264) (lf 117112149942421) (lf 117112149942421)) (node (lf 113038991888536552793096246) (lf 8559928836122088685576) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 103914386137229) (lf 94568939765804) (lf 8707746009480191049784) (lf 103914386137229)) (node (lf 2056371) (lf 918821193858514974) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1008922873220038740) (lf 16980353237) (lf 16980353237)) (node (lf 8523817057) (lf 792711609138135052) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 1098975075632054286) (lf 9463472261)) (node (lf 11611234443) (lf 136347898544195) (lf 11611234443) (lf 11611234443)) (node (lf 15436677254) (lf 7379562415175108132908) (lf 15436677254) (lf 15436677254)) (node (lf 1958119) (lf 1130531059751780372) (lf 1958119) (lf 1958119))) (node (node (lf 112711552835723) (lf 3195245) (lf 7231871356900223533078) (lf 112711552835723)) (node (lf 3691421747) (lf 1008918473160097808) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 918833288486420532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893009) (lf 1044936279022436408) (lf 893009) (lf 893009))) (node (node (lf 1237015) (lf 89620667285532) (lf 1071953479478394918) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 9298167925027583557696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393785) (lf 792723703497785352) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1581215) (lf 864790095440904244) (lf 9003083072441500418116) (lf 1581215)) (node (lf 12953559213) (lf 1134993975972691998) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 698140414741495816) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 6124994653782087483412) (lf 2617368583)) (node (lf 103915728511141) (lf 94560953106448) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077641) (lf 1008900880974069804) (lf 15638077641) (lf 15638077641)) (node (lf 136355080093896) (lf 1107970730551590934) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 43433863667727) (lf 3187075) (lf 7674728322658879438870) (lf 43433863667727)) (node (lf 33538661720085) (lf 7084261378811794538524) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412305) (lf 864791192469504054) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 1130534362313244752) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 963857187447529502) (lf 8707800042780114944038) (lf 14429905047)) (node (lf 11511308769138242404392) (lf 7084324430306089467934) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778315) (lf 9298167929425630068808) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 828759097586679816) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 1116992774085738550) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 864791188308672552) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 1062934733338279944) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 7231871355800711905300) (lf 40134926016521)) (node (lf 25841409253391) (lf 1116987273641295888) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 8265006131814288850990) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 828753601303609382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1224988445433233416) (lf 89620801110032) (lf 936845490522816548) (lf 1224988445433233416)) (node (lf 134702859460773) (lf 8264916049926136627228) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 1135007170112225334) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 1108015261108060268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165137297544) (lf 136350381572136) (lf 1062957276011003972) (lf 101165137297544)) (node (lf 516139) (lf 9150404802561591132190) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 9298276018015710412876) (lf 1663131) (lf 1663131)) (node (lf 8389566573) (lf 8560172030501967134728) (lf 8389566573) (lf 8389566573))) (node (node (lf 1026919682161262724) (lf 105564056043584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 918844280247222312) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 936825696562053132) (lf 7852597349) (lf 7852597349)) (node (lf 3162391) (lf 8707529813608332689422) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 7231799294908138962958) (lf 90119)) (node (lf 88859811084653856798556166) (lf 112155421147203) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953526449) (lf 109959619084328) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 1130533258238197772) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152083120300038) (lf 3391821) (lf 828759098391986196) (lf 9740205152083120300038)) (node (lf 11142328850567594852390) (lf 1008901980485435408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132727140365) (lf 8265060175009817395246) (lf 51132727140365) (lf 51132727140365)) (node (lf 130307497500845) (lf 1130517866820010022) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 98966985670672) (lf 1107982276363206692) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 7822230220953321111580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 8265042170506912530496) (lf 14430134419) (lf 14430134419)) (node (lf 9150688575524852891828) (lf 1130538762373087342) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302683) (lf 819749701120606252) (lf 1062963873080770640) (lf 1302683)) (node (lf 1564861) (lf 7822284265248361283614) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 116556688949326) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703804) (lf 8560226073697495678984) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1089541) (lf 3162407) (lf 8560036925811680657422) (lf 1089541)) (node (lf 31338833158153) (lf 116559172321364) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 1135043453861691432) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 698140415546802196) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3490139) (lf 8707908119275567382548) (lf 15944059559947)) (node (lf 8781442908838841073806) (lf 1008911876090232848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960662733) (lf 8264961099116549947444) (lf 130306960662733) (lf 130306960662733)) (node (lf 131407344877742) (lf 127555161251944) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925139) (lf 734173611149213724) (lf 9002947946860493013028) (lf 12147925139)) (node (lf 105015777091751) (lf 900805695837372444) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 105561572622400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440055) (lf 8781316786604770230280) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 52228882882575) (lf 918829992434565166) (lf 8707908139066776682552) (lf 52228882882575)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 1008923972731666518) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1024121) (lf 6789068428839538032652) (lf 1024121) (lf 1024121)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 8781478919489890746382) (lf 11074117765)) (node (lf 1417261) (lf 864776894657298448) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 8265006130714777223212) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1107970730417373204) (lf 1908841) (lf 1908841))) (node (node (lf 918820095354028164) (lf 3482023) (lf 9002758787979561713686) (lf 918820095354028164)) (node (lf 12282388627) (lf 138546787237904) (lf 12282388627) (lf 12282388627)) (node (lf 12322848423588720623630) (lf 954862085505450036) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16577896691) (lf 1130517868833275972) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777031044682629126) (lf 1134992876326379548) (lf 8560118003799113007142) (lf 10256777031044682629126)) (node (lf 1515577) (lf 1008892086894460956) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 7822338331533634011208) (lf 6510256201) (lf 6510256201)) (node (lf 66528440295481) (lf 8707601867903835865096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843393) (lf 1008905283517022260) (lf 9076861061328427384936) (lf 1843393)) (node (lf 16980091061) (lf 1008900880973791272) (lf 16980091061) (lf 16980091061)) (node (lf 794717) (lf 96766150270984) (lf 794717) (lf 794717)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 8559964871516177481748) (lf 10134610055)) (node (lf 130304007577741) (lf 109955994943504) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 954857687458938924) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 138000521789476) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 3473789) (lf 8707908120375079010326) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 711654511487467548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448785) (lf 963870381587415094) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028083) (lf 1071984265065775208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7896026205551422750854) (lf 89620801896478) (lf 9076843010646034153510) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 774706005782396958) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 1008918473160114252) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 1071953477465128968) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88253503491431971867082756) (lf 918839888039215168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575607) (lf 1008906378532012072) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1098963530357309448) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 8560226075896518934540) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 9002686725987477143566) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1135019264605519939) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 1117004865827602472) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 747682759824424974) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3408207) (lf 7231952420594004721684) (lf 109960357789828)) (node (lf 97318524510375) (lf 864790088797028368) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 95665967972398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 1130533259983028262) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 112161125400592) (lf 8707691955289546227748) (lf 14161191059)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 918839882334961728) (lf 5704933397) (lf 5704933397)) (node (lf 69827109511223) (lf 7674476113383164837896) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537050976269) (lf 94563235029036) (lf 1062977067220303976) (lf 33537050976269)) (node (lf 2056381) (lf 9298023791147809767454) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 1135030259721961550) (lf 6241755165) (lf 6241755165)) (node (lf 8523800687) (lf 8707908112678497615880) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 9076545759876487626766) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 117656200593443) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1026937276696404100) (lf 783720901618548780) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 96767426330644) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 3162467) (lf 6125057705276382412822) (lf 42333143965709)) (node (lf 106114751783085) (lf 918844280247222288) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 7822284277342989189172) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 130853696135278) (lf 909421) (lf 909421))) (node (node (lf 14295474325) (lf 783715955829489692) (lf 9076861023945032040484) (lf 14295474325)) (node (lf 135802102669463) (lf 918820094346887196) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 9298113881832055013440) (lf 1761367) (lf 1761367)) (node (lf 1117028513516142806) (lf 6789077433839769534472) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 10551960982613777399822) (lf 1008901980485607470) (lf 8560226106682844512324) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 9150548917749667250206) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1117015861346893920) (lf 8523620447) (lf 8523620447)) (node (lf 1024065) (lf 7231799293808627335180) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 8560226076996030562318) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 86864103194640) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 7527172396562072010796) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 828747553654112278) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828892453707908) (lf 3162487) (lf 1044931880640380950) (lf 918828892453707908)) (node (lf 31339638579237) (lf 1008923970718318608) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 1116991672091082804) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 1130533261996294212) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 783715955963707422) (lf 9076626837863919976486) (lf 12282159251)) (node (lf 35737953558569) (lf 783713199668396062) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272724) (lf 1117002666804363336) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131113) (lf 792724803009429512) (lf 8121131113) (lf 8121131113))) (node (node (lf 319523) (lf 98964502765620) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 95662746484776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095056) (lf 828747552714588168) (lf 123709958095056) (lf 123709958095056)) (node (lf 3350935) (lf 882802293383659532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3350935) (lf 6789140490831622602772) (lf 1237127)) (node (lf 6936768500368374268044) (lf 123151745089552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 9298167914032467279916) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 936838892849070116) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988618) (lf 3408255) (lf 7231871364596804927524) (lf 95668115988618)) (node (lf 134702322573477) (lf 954848888546983964) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 9150539923744552026166) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 1108013062084804712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237129) (lf 100066497314856) (lf 1044936280431722552) (lf 1237129)) (node (lf 136902151184565) (lf 783713205037154334) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827019) (lf 9298113888429124780108) (lf 1827019) (lf 1827019)) (node (lf 136905574121656) (lf 7674674271766769500168) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88255274414894044026257412) (lf 954868679756505152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 918839882200645672) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 666609718919331852) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8781713105571002810380) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 6789140487533087719438) (lf 1335429)) (node (lf 1035927981061849222) (lf 138546787237955) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 8456355880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 828740405016592398) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3178841) (lf 8781478922788425629716) (lf 9597722763)) (node (lf 105015240155279) (lf 864791188308672528) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323595) (lf 8265105211006091182126) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 1130538757541249062) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 116559171977232) (lf 7674728330355460833316) (lf 1220629)) (node (lf 65424767508503) (lf 7822284264148849655836) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 9150503900445091135552) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 6124958618387998687240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020038606860) (lf 1116987276527599660) (lf 1108015262517346412) (lf 10478164998020038606860)) (node (lf 2056383) (lf 918821190637289502) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 138546921832526) (lf 16980386013) (lf 16980386013)) (node (lf 8523849825) (lf 9003074032256896827400) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 1044931880103510030) (lf 2483200005)) (node (lf 7181017131) (lf 123156242088032) (lf 7181017131) (lf 7181017131)) (node (lf 15503908999) (lf 810742499382820908) (lf 15503908999) (lf 15503908999)) (node (lf 1908967) (lf 882790749048438804) (lf 1908967) (lf 1908967))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 8560027923010472411158) (lf 81000833945388945089052676)) (node (lf 12886352046) (lf 109959619084304) (lf 12886352046) (lf 12886352046)) (node (lf 8117504253868195217548) (lf 864790092957876276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909393) (lf 138005219508342) (lf 909393) (lf 909393))) (node (node (lf 99516339626117) (lf 864776894858919964) (lf 936845490657034278) (lf 99516339626117)) (node (lf 135802505322663) (lf 8265096193911231774748) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716439) (lf 9298122889031309770816) (lf 16577716439) (lf 16577716439)) (node (lf 2039929) (lf 8707538817509052563464) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 95668451393582) (lf 9003056050843736145988) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 1008893186406088734) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 698134917183275016) (lf 6376054815) (lf 6376054815)) (node (lf 8120967233) (lf 6789140486433576091660) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 8781695092272004923406) (lf 1543577607)) (node (lf 97318390292645) (lf 1116979577059786768) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 7896125292435443646508) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093924) (lf 1062934734277804054) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 25840603766799) (lf 3309943) (lf 1107982275423682582) (lf 25840603766799)) (node (lf 31339638464533) (lf 123153758814224) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 7822284278442500816950) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 1130531063778312272) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429708439) (lf 864777994370547742) (lf 8781532975879558823974) (lf 14429708439)) (node (lf 66524279119913) (lf 1008893184392364062) (lf 66524279119913) (lf 66524279119913)) (node (lf 778333) (lf 9150539933640156676168) (lf 778333) (lf 778333)) (node (lf 8121032761) (lf 8707610875103090622472) (lf 8121032761) (lf 8121032761))) (node (node (lf 1368227) (lf 954863187500105782) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 1008905279020367912) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 1130517864806744072) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 1098975075497836556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133315338247) (lf 3547567) (lf 8707601874500905631764) (lf 40133315338247)) (node (lf 8707709974640019669132) (lf 900814488306286608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 8264952088618760306734) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 1071946881670430756) (lf 7315497005) (lf 7315497005))) (node (node (lf 44531361898509) (lf 10939293736) (lf 8781397866791225835556) (lf 44531361898509)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034097868) (lf 9298167919530025418806) (lf 15034097868) (lf 15034097868)) (node (lf 136905641205973) (lf 1099008061853302892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1515669) (lf 10939383848) (lf 1107986675215024184) (lf 1515669)) (node (lf 516157) (lf 7084369466302363254814) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 963882478899740748) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 9002839845076273135624) (lf 2056435) (lf 2056435))) (node (node (lf 810742502000967812) (lf 1116998271643877440) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592313) (lf 1116998268757737512) (lf 4362592313) (lf 4362592313)) (node (lf 1089999768121016482) (lf 828747552983023628) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3195157) (lf 792714907807285262) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 792724803412082702) (lf 1204363)) (node (lf 57727112241189) (lf 1008922875703066708) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 117656200593448) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1130531059349127182) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3342681) (lf 8707745989688981749780) (lf 13624270987)) (node (lf 105015105872015) (lf 918839882200645648) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 1008901982499110958) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438094895) (lf 107763951951940) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801122309) (lf 138549404860432) (lf 9002893903664964468772) (lf 46732801122309)) (node (lf 93696104730989123407855654) (lf 9298023790048298139676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 963875879145553984) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213253971785714155574) (lf 8781289765007005958152) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 121506572181645) (lf 94566456254508) (lf 8781532985775163473976) (lf 121506572181645)) (node (lf 1400987) (lf 1008893184392675358) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 9298276022413756923988) (lf 14832803997) (lf 14832803997)) (node (lf 8523817025) (lf 6789041407241773760524) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 1107982274886811662) (lf 10000343173)) (node (lf 15772000427) (lf 138549404876924) (lf 15772000427) (lf 15772000427)) (node (lf 126458200129670) (lf 7527136367765052981292) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040911015) (lf 1062934734143586324) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 3260783) (lf 7674593214670058078230) (lf 112710479093893)) (node (lf 3557187603) (lf 1135019264605519888) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898083468) (lf 1008905279020580916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860241) (lf 1130531062167699512) (lf 860241) (lf 860241))) (node (node (lf 30238650327059) (lf 85767142006812) (lf 1098975077242667046) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 9150548916650155622428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 1008911878103760960) (lf 6510272597) (lf 6510272597)) (node (lf 8121147497) (lf 6789140484234552836104) (lf 8121147497) (lf 8121147497))) (node (node (lf 1843359) (lf 918833290969448500) (lf 8707908152260916215888) (lf 1843359)) (node (lf 12953559197) (lf 864785690750451752) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 738675560167014408) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 8781388846397831544844) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 792716007721582612) (lf 2617434119)) (node (lf 97318390243469) (lf 95660598951952) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 94566456344620) (lf 14027399305) (lf 14027399305)) (node (lf 136355080077512) (lf 747687708499165220) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 8560172038198548529174) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 8265042165009354391606) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389300) (lf 1130537660848177232) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 118208171532435) (lf 1008895937332641822) (lf 8781587019075087368230) (lf 118208171532435)) (node (lf 11511308769138242388008) (lf 7527046288075924013086) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1007711) (lf 1008916276150272072) (lf 1007711) (lf 1007711)) (node (lf 136905775554745) (lf 882802293115224072) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29140078370853) (lf 1116992771199623222) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 900819985864507432) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 1130533257969762312) (lf 942147) (lf 942147)) (node (lf 3326217) (lf 8560117989505461846028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061023700435124228) (lf 3260741) (lf 7674593213570546450452) (lf 9740061023700435124228)) (node (lf 61026049810447) (lf 1135001672419213328) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 9298023799943902789678) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 1130504672680280102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851340) (lf 10939072528) (lf 1044931881579905060) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 774704906270769180) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 7527172407557188288576) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 1108015258960576620) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 138549404860456) (lf 1071964475265761348) (lf 1269787)) (node (lf 1007679) (lf 819742002056183838) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1117004866230616140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 8707745983091911983112) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113556504708) (lf 105561572532288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 109956397858856) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 1130517865075179532) (lf 7047258181) (lf 7047258181)) (node (lf 3211543) (lf 6051207674188580175886) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p31973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f2412c6270bfe002c00092250c9e02c445d81eb0f9f1f3c41240a38316028a75bc261057138ce8158bcb8a2602ea59cc291051e0e92152d223083502ee00680010bfe189c3ad8bca800f0c3c00382a5017606fc27b42a581f601d403b805700b2015415287c302d205c459c8053001a000421d843d0a761894322863720fe458c8ad85130e8a38b62ff8bcb8c9e480420d4b39882203ec03b805900e6014c004800108d618dc220852f0a76495483f914522c6144c3a488918aa2483c44c88df015e1fdc09042a580b2014c92b40bb800e02ec15284f500aa016402b845d1122400480582950d664032448c05700b20a6c14990c50d664302152c0bb000e05a40b884f7038617342e584f5061e016402a805308ba0a94448816724aa110400f8189022238442f5889b88f215fa448c05300b20c3c152841100ea01dc02a853b0a6a1db429387e320423fd4813902f0eb6144c92780af16711f8e18787c780a64952152c41123fe0a6c14980eb0fa2007c0b3853b0a6a1db4293857f1d2639fc7458e971c5a1d6c3c785131b4102ee003807500ee015c02c805500a60a9427992450b9a172c0b4817100a610ec21e863701750a9602a805700b20a9492f90b88793230444d42a5861e05a40b887c70b9a172c03a807700b20154029845d0176059c220801f0c8a03ac80f40bb80a64974297853b0a6a02ec05782a50afe1f441e442a59c660a9475440bb80a6497405d8eb70afe40fc3e8c09f01d51f1e00384f687933fdc81b82a58a2617fc00680090002106c43d887f0f821f1c44c87f90aa204843ad9086817742348b791930a261d249074007861e03ec02b805900aa014c00382a501760f243e1d009052642fa1e4c1b124d102ee05d90cc854b06fc27c847b00ea01dc02b805900aa014c15287c324aa0f223e1c07500ee016402a80530362055c0b892552042117422090270c4a1d6c90142a580ea01dc02b805900aa014c15280bb8362055c919901e800f11ec3e8841101f601dc052805700aa014c0038247015a02ec2e281c30b2a1f0c25b857508ea03ac804816902e23fec29390430a262c5c1a892188f8713bc58887a3164d02ee187807500ee0ae405d43c9a002117414d90c12496431205dc47b00ae224427c81c908f6015c02c805501760a9685c924d200502ee2d1818500aa014c0b481a1070e0e2c1c79255054a18f42d1818508f6014c22e84410a7214ec29a857f08ea03ac92940078fa20c3c07d80a5000e1654208807500ee016402a805324d613bc5f687a3180d001e23d87d108220c3c07d8077014a015c02c8053001a001c00081c9030a06342d180bb24521f8c3e1887d083217fc306926d079206840b48bcb24de12fc13090b4a4df13e492a845d21812f2e02b805900a6224485c8bcb248549b60e4818d08f6015c15c889109f22f2e02b8bcb08ba05a4867526b896e11d40759269a4aa4092933c51321012f2e22e851321191f4605280750fa22f2a92fd00308ba0a8486786b321a53ade9278eb6a4bb47fc7094bcb80ae071c92e83e9061e01640298bcb077a08ec13781d5081205c492f52618b6216ec62e4bcba4c20f040e38bcaa4cb007c0b34bcb978e1eb45e5526180a6016402b830f038e4974930926387d21022930c17112d6497e90a90b8a4bb0abc5e387a11799496e2639259a426205a92bd13724ab191491fc1d7042d1f460de923f01f601d405687d124a922460068009000243340b4908b0a26048491084168fa307040e3805500ae495c0c185bd0352205c3e888910f422ccc34c84cca4af07040e387a115c549560e08af4a4a740dc81fd24f207d494633286a2a49f1d143149202a49b117415090cf21a6492e3aa9224a47f01d491f83d307be2fea924c7ad171d491e1499006a48b42e4921c645087949063218216a47f06f41ee83df16b548f60df81c315b948ee0948133004948a60068007000202ec9148416a473166c29352378c82110291ac1bd15c548ce3228440a463075c3228218a45f06f45b1522d90f6237c42e522b8b2a13bc25b522990fa489e46987e2a44b189c901488d91da2232911c123244321fc90fc8c10ff148762ca84b6a41348243fb521b8eea1e2a90cc00d000215549058416a42f237c43d52158c8a085a909c7d1112120e64728838a40b48145c881c115cd484644088ab104547e61de91f8a41f00340008417241b1544905c87b2413237c44c5205837a4812903c84f11b6202a8ebc5e123ae21e2902c1b91641480e00680010bfe1064327920190f6237c45b51ff830e062c075465f8c6a195232ec65d0bc6197a8fec5ed0be21a8a8fdc5e30bca1a8a462c7d111891fce0ec81db07491f562ac87f309961f5444951f9847609d28fbc4750afd47d63ba83cb0d121e328f9c7d10fde03fa404c8730fe3239440447d38fa61fc28f8c873109b239442651ef818207c413b51ed80de10f28f5c67504a547a616091e784760f0c1d251e5830216440ca51e3857a0c828f0c61d085d22be40e86ab91ba209a354c6a90bd61aaa077c0ef003203c23dec7bd115e17828efc8f3108f231c423484391da210a8eec10b0049476e27f852891c7239447151d990e2204e4768812903322b440c48eb91da23aa8ebc8dd115d47563e9880ea3a70604056819723a303fc8e7c80911ca1fb28e6c4730969) (ReplayFast.packedGroup 6 0x12863ad874522ed06d630984288367185432c40f187921f6a03bc60103d5002e0eb832b042d001e00580fb00ae016402a8053000e433485f87c31c6500363e587fa800f002c02b805900aa014c28f90b9200240248608007218a18f414d86a70cca1ae48614007800e016428f800b00ae014c80487552181001e02c851f0016015c0298055200240248608e4b2172392439f80f101da06cc0da8013013e001c006840700ee42f422b84a1087a10ec2bf85e324b91cfe02c851f0016015c02980552002402486090b9052e001c006840700ee42f422b92570d5a430a03bc05700b242e403a8077244a209424690af1d6e430a006c05900ae014c80490c121720d0c85d8641087a115c85e903f24524172003c0590a3e002c02b805320124304313800700ea01dc39f8bdf02ee115c82e800d21791cfe029800b00ae016428f9009000e01dc39f90bd08ae10f467087c78c821db239fc05700b242ec86090b900e640fc0be451f8e7e002c28f805300aa015c3e38e338c8a300e0eb82148f8f0a4c14a900c8e7f147c32281d70016015c02a80532006434c15082148a3f19140eb8053042a147c005805700aa014c14987c70e6e4954448900b0eb64014196873f2021224622e865c8f8f147c149800b00ea01dc02b80550f8e2244196817706d640447f98c030c5a117422b900b200e0036289800c9123147c149800b0c8a075c03a807700ae01540398053201210f480584570c4e05f4803800d104a14447ff900f0096187c18081fc8a3f1914005805700b2014c92290090882115c867852f2196002c02b807500ee1d5431381d7240600344128891091a1444858905f21a2435402583010c2e07f228dc51b0a3e15fa716c1d70c72085242fc71d0ba6193a3f1c6110cad02ee00f80ea801b00340008e2c801748b407d807500ee016402a817101761f8c81291450eb205c40b4907f10be002a5e5c59b0975002e0d8914500a6431c22080eb052e0a6c2f185ef0c8218dc009801f22be456c0b3800b067a43c416081fc90bf05c48a2816920fe14bc44891510a6a14e429781b11d0e3a1402990c701d61f4414d80130afe40a48af47e382e248b402c805500a6217c81087e30e921d6c81790270a7638ca3f1d22d00aa016442f8171204205a47fa8bcb0fc538ce22e8beb8c6e10fa3f1c05500b2383c708807500ee014c80487e30882409c811863d1c652f2e916805500b2217c0b48ff51c1e384403b80530a5e22443f1902290bf05c4916800700ea016402981b10fa240248ff885f179611043208beb228e1d148a74beb8eb61d248b34bcb82ba2f2c5f585cd0f3a2f9a5e5c5390a7614d42bf8e8b0e8a3a5a42fc053036203ac010801f002602ec863829b052e40240b88169245a001c03a807700b2494c220843b02ce178c3208457067a0b040fe885f2286451c8a5882521d9217e8428bcb22a6420442f90f2a10b455c842885f21ed2f2e5e5907d104a41aa5e5c00b179643ba929c053201205c429d815d249b1db45f440bb82e205a491680fb00ea01dc02c805500a644dc899907924a6144c80491390eb602ec448913d0a5e4862923d22310b948b602987c70c8a0574220485f8c1a0034000851305ae106c916835a894f230442f400781f6001c253830f00ae016402a8053248e433485f87c32461491e187805700b2014c92390bd08ae10f431e90c524ae4934861525d89fe10ba926c05900ae014c80486ad2181491e02b805500a61914918924d248e432a927c1d5009e00928b1c4ff0afd0bf617782fd0749002e16b800b0002189c3ad8601249d129e003830f01f6016402a8053094e48c48b190c72049458e1879231218e408c7088e0f0fc7115c21e843b0bc617ac29c8535094215fc24a8479002610b2250c5cd094213ca253c7e3000e03ec03b805900aa05a40b884a722a244dc812907f228a06c414d915f1d0e3a14187805301d61f44009801f02ce14bc29c853b0a6a458c2bf8749205340a48b0915d0d5a456c904c4591ff5458630c84ad086140a6285851f24120b6c8b044a780b201540299253094e408c22b805900aa014c804843d204e18f481586ad2052495e25184f4894f0c3c02981b1053603ac3e8900923fe004c00f81670a7214d42538457087a178c21684a3094215fc7498e8b0d5a3a3a253d1571d06454c2bf86ad0b9a129c8aa5253a26a39e480f8e7b08ae06c407587d1087a10ec00985e30a7214d4216842f0b3615fa904c009000248223fbc8df0fed23363e588cca49f193c0f69223116d493622b843ca4971884027842c894f129c27b522980b2015c02980fb217e4024860875b00ea01dc2898891017614bc86292198c7a1102003c007061e03ec02b805900a648649149231217d48a60b4817101f601dc02c805500a648c4812907f228a06c4074801f02ce14bc29d88910e92458a90cc30f000e486402b805900aa014c918900101de06f4029830f2462015c02c82b7217148660b4817124312246289800900022242904c12324121542911c8df103d4866029923100ea01dc02c805500a600340009009218e3fd481090270a2617fc3ad80bb083640ac43d863d0f82110444c920f8a5e1542863c1b101dd40fe03a807700ae01643ad80bb244a2094288848d215e431c86181d50096186c130830103fd402622e8ffb8c6e)) (q (ReplayFast.packedGroup 6 0x9409d8099033a0e92977d1290e9243f4959912522521e3c56c52ed867242d402b92e50c26184488b912725d700bc974d29f25cf431404052e58c6e195a971c52305f61c1a970c613222d4b7e0018148a5bb007c06652db844243c496bd0fd25661abc892410ba242042c3078ce10e6e4b5c8858763224e4b6c8788059010e1f643ef88df10de21ec44f929ca5b718dc38fc1d70e3d4b5e67087370c1e02243ec87df0fba237c43788ab10f6227c41792d721e2073c02c929d224e1d749609128a53b18dc9688459222e102c017929ca5a310fc907850b25a14b5e67092d725b344a487e92b3224a1e3c53952d783ae02243ec88df10f64b2e31b92c3042d4b1e0e78059258318c48af52bb861e085a044c08700020222670c63713bf183c32b48c9865a085a38fc36b042d042e8909123021643c402c871f2216021c3ec88df11924aec67087610ec644a489386c50efa1b7428585110a2a445c4ef907299c31f6446f887b19c14aee3ec88df10f61cdc670cce11ff6116488b840b005e106c2898ab320e644a418e908582da42d2559c40b1565338602c81cf0fb21f7446f88ab10f620bc10485dd0c6244a47fd8459222e2ace017841b253e144c922912705f641ca38fc0590c6e021c3ec87dd11be22ac43d88c9105e21843ac871f15660c4c18a90b5225214ec9604ab3839e08241ad85db0c6244a43ae91270efa0b6c36e90730a16144488b89df88b2184c842471f8e3e016404387d911be21ec3ee88ab105e1d644308ab3216a277c18a91290a764b2a4efc059039e08244ef835b19c218c416684592252491488b4ab380b2021c3ec88df10f61f7445587590fae23743fe886106260d6c1668ab28e3f016404387d911be21ec3ee88ab105e1d6443081cf0c6e0c3c38f820906b642d42ee8631059a44a496192c7248a4aea96ac53b2169042e31b81d70216442c00590b5042e015c187832d010e44a43eb853111ba1ff40a4810725a705dc839410b8216448a968c5110a2a445c8429072a59f1fc440a410b83ae042c90a52cd84860e92965c637087e1ccc22c86c7222e4afc893410b83ae18dc18787590e3e42d4198833502164b2688b84590879042e017810b01124316862887aa58f057421f410b9ce239bc205802f0836106428980890a16123483987dd1f76042c455804510c200941ad8099059a0e94962c19d02751c7e1878057010e1f643ef87dd0fae237c43788ab11ba21ec44f88d910c21ff41ae835b059a2acc96191290a62154c3d2871b8e3e176c38d52c38c6e1ca4960c75d087e449c22c9117257f00bc94f4ab380ae2acc88b840b005e106c20c92450a16144c246912920e63eec29880450292041495ec19b02752ace22c8ab2a48b00bc20d929f0a16449c3089244a577116488b52b9839e18c418e8208a56f18e400552b58412209c46e87d7010d30761b58c1ca5670a5471652b1809a05f2957c7550c9d4ab60bb910aa55718ac189875b1056430c95052a98d72448a12cc26304b20e92953c56f09694a9613380c908f612c488b802f08314a8e00880190bf6448c2ff8267222e12c406452a18bf6193a94fc40b0c124a76288841aa17f116c85f529b80e2490a94cc4ff0a794a5e363861d0bed4a560ba9072a527144c20d529180ae05240018084a51f0c74415528d805a00a47dd528b91720214944c8ab0fb90d0e3208065087d0d061a0839106854a1e30887630cb5404602d8093001d234e0e690109057073c94147e99056234c3f45285839e088410390cf01094a0e315805f04114a06363875f0e6549fe0e78107062608240a4927d905a49ee4608800861b01ac21e4309861a0e24184521580e2485293cc46324ef184c32a5275a4ea1ec43d28c2aa4eb308c3cc8c248e17075402381f68e0b036406d8b4e8d2b1c2c2f387048d231a542f28690a4e713bc2ca84be91cf239c41ec8c71079210643b8840a4e318840ff526f8a3a15fa936c6650d4949ae04b80c4a4d31b1c30e8702a4bf0fb419d505189be036c34e90509acf137c27684e71acd49760588b2ca4af21bc45d41eb839a00cc12581eaa4ab025c0745253812e0322922c6c70e0d461e8c391890d5a4612076c0ed047a025c13b48f18b261654218486d870a21dc4364321864223c442cc8db10b148b604b80c6a453062c0c280c6a44b237c464451f812e03aa250c4a10a3d480e0ec823d0049464e39d8de6a2bf0c54104514f803a17da87bc8211197230446550d585820e92869c1d70c7e17da867c6ab0fad43361c6857ea18f020c40fc81f218b237c3ec50c38d5622d205dc01b0175225646d8894a17f010c21750bb8bee1ddc366857ea10b0134217505f8c66195a82ec1cd242207ba81fc40b083140be2b5857d096d40a60e681ea8d931ddc3644447881617fc22384188d931b242bf501185ae180401b81eca01f17fc225864ea01b0d6c41388dd10b5402e11d809d01d1401e37f8788a00b11b42c28490819f055c2e181b68197032c00980cea003139407f4fff8b36107c25b4ff583060f8406e81ae9fe71e543d38dae9d6f1e545db4e979d2e34fc3ca8d3c9d2f1e8c725c7af1b611e2e2d0878a904b1dd43c4878b0d8e185c2fb47fb83aa010430f82f903f91f2e026842a8f871f643e0c00f0f821efa39fc66908f11a9e037853b246d147e8b787492325) (ReplayFast.packedGroup 6 0x4a7638e92f5106114b639483408a5714ac2b2852c91af144c01c85511132227446f88ab10f6235c20d85d30e3949961de826ea4132014437889e919f0e641514881a4aa406a38dc03d011d175e1c582a2866f00e428981070836052443c82a591ba1ff2043d121010e18dc15285f90bae0cdc3b191270c124bf488b45d7a4120a942eb85d122161c6c7dd800701ea4bdc80d90f104424a14042827b0fba22ac4178ab3041242d418791d703624994074471ba2160cdc39b82a51ce239bc4408075044243c487e81d725da38b490a8291119e1c6c85a48cf861e44a42e985d1027a14c419f871d05820b1c46788d911ba21bc44b88050aa20524285810720e6011495e4881866e482431b82a50bae174444090f100b202143ee88ab105e4b04104912923ae1d7421f912708b2182488b4881866e482415285d30ba24a7485a92c911020212964c1d70e6e18dc7388e6f0fba22ac43090fd1c5a085c148830f066209641ae83f505714a7639b920900ae02143ef886f11b24a748948317256b14c438e529d8fb2237c43d81d72595220602a8880866f0cdc1524ab38bae174445fc31304111a8602492b4854b0a9439b92c900f21a843b191270ec244a487e88bf21e22acc3188531063a4a7245fc63703ae002c9598217216a449418785310c5a4a72350d2c91ce239bc885822121e243f40eb863925ee38b410b8fbb05221a8438dc33125b62ce2350d2c9221643f411090f12566449415292d9203601d403c92ed225218b431c81d7042e38b4148830f04f61cdc85a833f0a620b2494e91270c2217dc3c786610e36235446c88c110de22fc40286a101b2052a94ec6c50e3a234446788df11ba21ec44b929ca5b7096497f52c9854a1cdc87e92db2592442c3b19127241202143ec87df11be21bc43d889f25394b6e02c805525d643c2964d209054a02143ee88ab105e4b2489492c121e24bdc96d8fbaa583073c96052db854a482404292c922521f7445588610fbe21bc46c863721fa1cdc7388e6f03ae085c71692b3061e0fb4892835d07ea4b6c85a833104b20ae296dc7370a624b563c7871aa5931f7c437889f0fb2237c43d92090e6e1d74893929da53a4a7c97051d7862a0c4c96a9128956705c485a4881a592406a3fcc87b0a26237c44c8554854b4b6c03a80790ff23eec07a92f721fa406c87881cf0442442c203863724ee445c152830f110244a431882b7053644948eb86569103088488581cf15662204455882f056e09ec14d820b0c5e44923fcd2db00f201d497d90f10442442c87e87f92601475e20586110c1e449c89186c5253e198e33191d6a60343c4894863124ee445c20581cf080e0a9418782b704f6082c41488df10f6106c28992d2854b102c1ba82cd02ee05c483990b5020e144c15247f9a5b649dc88b863725f643c487e8221221601e47388e6f156621fc46087f9080e195c15c8611224e14449828375059a05dc0b89073260242d2982c32506520962981c10702914c060838122a5f74bec87e52ff880a0ae297dd2b3224a18e44ef86af22454b6e96d805700aa001c85a901b25923eea96dd2db241318dc90452f781ea43f4975d2d920354b6e0429277222e18dc3ec88df10f64a7c3f19126a5b30a4c71652d18bde0092964c1b10a3d4b0e43d88df0fb2021295dc60f0092116495ac4b1085912be257849d0afd491602c81cf0c6a08241ad85dd059a491420cc419222d482601792c899c314cc2bf471982ee021401590728133066c02280c6810f448404c85f9010e0cdc38c91232586442c3b191270c124bfa38cc337010e180c893876325b6442a19bc5f925c9042e31c8656810f175c2e985d102161cdc19b912319c244a490490f100b24ad48858763224e18dc04386090fbe1f7488b886f1156116446c882f087e081c297827b0e321e3c9369124a56b016418a92b4a413338496c515f8f421c62670c10b0e6e17e431a875d224e182404491170fbe21bc44f845925a10cde08587370bae174c2e886030c0a449c88b875d0ec644a488580890fbe1f7443788ab11b220bc22c833721e201648af433783ae18e421f852f25761c72085cce102150cce19983370749042e89186052412445a04cd1210216026430792f72586442c3b1912725f643c402c92eb25ff445c31b92fd88b2196297dc763224e18e400590b525924be602b92eaa5874b0c89487370c1e088487890fd03ae18e410b821525660c3c14991250cb2406c02a8459222e00bc04087df10de23643c7871b0a5e1102961c60f0c6a1d84885822121e2075c10b8339258642d432c887b00ae116446f91170fb200bc04052f799c2026297ac86f11b14bce13d92f1880e0ada458c8df1162178296bc6350cad0266891863701321cdc976912925ae43c4110910b0ec6449c362877d25924bbe0178511253e1b74466c8cd11014b5e96b9122a5db18dc3b0910b044243c4974c1d7042e1ca422040998c6e49dc88b802f013243c402c86570c224ba48934099a5da44a493b91170c6e448c0eb8217042a4bbc18783ed2216002c19190b50a620262976d277222e00bc97690f100b2088488592e715654bb631b81d725da085a93bc6370833116493b409980ae39c4737840b005e02043ec87d711be237443d87fd253e106420d8149224e12342858513020a3eec839804505f6))) (q (q (ReplayFast.packedGroup 6 0x75c3228215052a449490a830f2606201443788d925a90c8e83980871e86001411692ac842f075c10b821506462ce210cc1d7100100167a1808708aa3d0c8eb90f100b208643df9073210a1efc8398f430432475c8789295010e18ac87e928b222e001432792a10bf217f4891912710b64a3404287dd115620bc94791290ebe218a002c7bf20e6021c7a1871923ae43c494a862b2516445c02681cf0a5e22dc45a88b911be2374455887b0ffa209c3ee8207010a022413d800500064a3444081468f7f3d0c38c91d721e24a54043862b0a5e495c3ef886f113e22ec46c85530c9e174c3df90b50a76457c89447bfa1fa3d0c38c91d721e24a54043862b2516445c92b87df10de22ec32785f90a5e4a84891885b1f76073c3ee88ab105e081c13d85d50fae23743fe87d911be1efc0158107001e051c80880910346406c03580e8a3af086438c852f24fe3d0a60ec40b0bfe4a4a42fc02f0109086638c852f21fa3d0c043910b0eb63074029805900ae015487890b52036075c322853b052644a410c830f02ca217c43787df0112001c92a8fba983b30740b48719010e442c3ad8f43216a4af489491d70c8243f494892f70c4e18ac89290f1052a1a9433292a8a5ef021c94592f9222d4a460438f43216a1c6429788b51172237445587fd104e1f7445f929121e24b8e18792c8a503068c0e451d7a216075c87891d712fa1ca44b74c1da2163d0c043875b0e3214bc83992570fbe21bc44f88bb11b2154c0be853b225218a432785d322bd1c6638c806f010e110431e92e290b7021c13384b125ee1a3a38cd0b510b6307487892951e86015c9408718a5f720241fc5281810e18ac3ef87dd10de22ac45d882f0c9e4a3c2fe91292502449a60ecc1d10b54a0604392fb21e21f74455882f10560c3c3209280a5f7190c196928090b7216c0b492faa51700bc945900ea5f73d0c39e90f100b2021c31581cf10b601bc885875b21fa41cc0159257250a1f7c3ee827b10de22ac45d882f201e08249609117061e44a432092fb0046059c955c1bd056d0446364857f0222142242dcf432216021c3ad90fd216a015c39e90f1062622fc9558827224623743eb885b010a0d7494683f504ce0ae295ec53125794bfe00f813a821f043c2bf52fb8fbe21bc45d92f8a4df148493752f9810e193c95085fd2246449c94b92f78cca4b8e3599124a48301b40eb833924814af63a38317257a217e314885ea5b7145c20dc40b08354a8e0e78208917f073c31588be91034a8c0d180d711014a9607a8082a54743f47a1808700324a8c95292a890bf22ec46c885ea4ff021c22a81d7242a0cac187927f216a4af643787df100a4a4294ac755010d49fe46c88bb010e0c3c19691290c521d1442f432b83ae0caa60ec08703ae485419691290e8a14c460e5257805602126abc0591aae075c878512183ae0cb490a4d5780b2015c87890b506570cac90a48c980d61102431c6c70c3a4b8a400c64311911cf6038923282f3495c3ef4087810e110c890863724fe1cf489088010ec6449c3b091290d8a355c318873700be14c418e871d11b221bc402930320e6218c0bc8f4290c7448431b8087088611344314ce18a6e338293fd1ed21694036037853b087d355e8908637010e110c6ab90f08ce319c436e4e718b3614a239ed1210c6e021c221873d1cdf019421e473da01a43c48858087088644847a1805904424a54008806f216a0c4c73791290c6214c4226873d24fe445c89390730c26148c2174e6fa52a007400892bd1e86448431b8087088639c4737844d222e184c217842d0b364b6c29985370e4215fc23985f6a5b74484043844324894b4e221843ca57b3d0c0439121257a184c2269116a57b448431b80870886195239ec22100b218c439e92bca52b021c2218ffb224140368908637010e110c6abc071087922f6319865890c7445c30986589003021c221865d22411f96021808e8e67182428b86e28bb3088420cc315201a4b0219bc8dd0fc90c9693f9294829723b44318384810f4484043805300e201bc032806b21e242d47a1901b039e106419287370ec21d8c8949127063a18c429886c50e3a235446c88c110de20b43ed8805041605240a5800301ae0202192c41900d6406c0328f4300de42d403890f10c6e014c87e9277222e176421a832522520c742988657081617e419b92d2864b39c473786570bce4b6c39980f5064a0ca47dd82590cf7101c15c45d99ce2196c943860f224e448c3a5877d0a2235846ab859d0f09106603890f1039e01947a1806f216a014c00880192216088418990fd083220042ec85d10bba18c4894875d224e05f497b82051052209c46f88dd117a21ec3eb8085005e4a34952911703360314891861308b210b4123877d08f619ea97bc06f00ca01c48788f432216014c85a88010c5e449413d86a8a48b18dc21c4801862608840e786370412209c41688dd11821f5c4008085252200bc297911708b210e220cd0f12216088485a831308321744318912924ee445c01780850fb21f7446f88ab10f620bc4308759248910661108313039e18dc104882711ba1f5c042802f08314bd608392ed8a2600e409152eb8a2a1542970c6c70e5d4b6e3098611222e4be48934087a242021c9658f4291af102c46b52cb8c6e118421e52c983ae485295ed2c10d8a) (ReplayFast.packedGroup 6 0x300c0fe887b03f5017631081fc806311a432c400f80ba45a484291c900c6003c7f8803d011e118422f91c70d6a4702007c05d22d24b24187806302ea42b4947905b012600c42ef845f087e023c2978043008205748dd912f21d2102c0e6805b020e003c0a445df80ba45a484291c92382220423086b5238d175612f81fa80bb01748e3816b80ca4b2a02ec7e5251e017410f912f00820194047845b02d5017631587e5251e416c02e8175215a22d489780410bbe46b43ad82f1237618840fd825f1fe2024c018816f21d2041c2ea45dfa51e416c0ba90ad0fca22d489780410c5601740e787fb23961d3c28a85fd05e2193c8dd88b70c4248940fd81fd04be0b347f886e3012600c42ef87c1020e05cc87448b58c56017401b86012522234c03b91ad048e4abc45a86ab040e09ec20382b0a52318ac91188b7255d1f962219291238e112c8dd80650fc94a46221928f20b601740e78175215a4aa48dd80650c6e023c32c8041007a18448978ff123960b7c049929111ab00e4205810711aa4bd2954c06525514a4e0328ffaa51f4a3c94980611e023bf4956912f00824adc8e3822322d2085414985e3246207ec0fe82c104ba095c1d283ef01dd4ade230929300c2023c020912f02f646b4956c2290436471c4189168a52b487c410529380c205d48569295238e4aa48dd803925260104897860d02f646b416b81ed1042487c97a9290a553010c233808ea52b4a3c94a8175215a1d6c17891bb00c2010c950c45b011d4a4e0309293238e118404752958c4a18ac10a9168a5274a4c35f91c0a527018422f808ea52305bc8744209890a29a20b5d1bb2522416c02e862b02f646b43ad820905e20c4c856816b21d14a46111928f82f646b28f5c62b044a081a25fc059044a495a25cc4b90ace12fa46dc03923d50a8615088daa51b1b9c2fb48d78e92235a945c6c5253e1c74450887ea50b0f9c2045283907a20d293fc6b5220549f61608302a4e3144c83a52438df61be4218523d8c66277a90ac483088d48262898550a3eb101c7db51eb8a26105a8f4c61123c318d43ae8656a3af16542e751d38b2e1e128afc6bf000944a602f8826a24f21a440347f98ff221ba892c5930a4d08262ff875b04111d462fe87510c9d2ace01a8ab2a247182420d51178a62441a885c387068943f631a87610cb543c601c929ea187018c04750bf8ada173a85ac6350eba4b8246fc8df21f1421603188dc8a1f143c839c81b0ac117560e78313104e088c10488290baa1f02291c52323c1406e032843a97d701945f5500788ea028a007d27b001d4016242903e9aaf183c32c4ab3890a111a476c76f0d8e1db2472c61908591fa607187e9040d237e87f822321d5237614a88db8c7e300a46ad21f001d10fe322843e918f113497748c180b24a12459c3b523a51f7631587dc8bb301642ec48ab876e47aa454c05f156501de0e68076914b1dd480348a389a2401243bc1c7247906560c081948353060c0d441af830606ba3bfc7710efd07a60e681e883df07340f741e7839a079a0f6c1cd03d9065e0c08196833306040cc4191830206420c9c181032510562058414882f102c20b441d881610720d6c183035906ae0c181aa8417073c1054205839e0812103c1cf040d1e463b9879090df112c6ab481b90ee206a408c87710211f3643787cc8fbf21bc3ef47c991561f2244ec8ab1139200e45588029113231c44447ef918e1fba427c8db109d20ce46d883290cf239443347c591ca1f12443c8e5110d21a6476886890ab23b442a48a1918223523f0c8df0fc11eee46e87ba8bc322cc2f0456191521582435c8a50ac121a6450856090cf228c2b0438590d60e12432c867070920d643483848f8b21941c24239906a08e2007c7c5001d1eee3dd800e8f931f2400747cd8f9a003a808c63d087140360ea927083d7181c0f540cf830e033a3c5c7750f153fd62dd8ff491a708a4469400b80da002a7ddc639036504560c481148da31ddc368424583b20912109c1d7042506860c281a083ff07540ff41fd83aa07f20fcc1d503f107ee0ea81fa8cdb1de433647898eea1e223c3c7750f0d1e163ba87848597076c16541f783aa07da0dbc187036d1e363ba878c9e87190480648a780da4ada418c06925b1201603892308ffb16848fa4323894a10b2043c39907260cf2002c00502de021a0a6c14d00490bc622587fc841318ac0e78323041109e617883a4842b018c0eb82930429021e4028005010e018c418864525a509ce139838b04f1021e402808690c715841c28863114d307602f81cf260649f494148bb88963072192c6410879021e00290b521e2017c043862b221620c41118443064a3eec0024831a16a0014043910b0eb63d0c87881cf0c56088c1899283106221bc44f88bb201e193c88b85f908b642fc28585511f7714bc298834322513d0e87e81d70c8a00140328215052a449435980869aaf00e460e48d9803e031245fc065115b18f421e488180ca490a350c6190d4121ee1f691e8901f203c1c28863915a21aa42dc86f1061209e11188be900b05ec00248018cca17da3fec039201e480460e47dd84461d1c9608323a186193a002c0871e860014116910b1aae0c8a3dfc46b08791c66904814886470c8c0028f43010e08b4885822521e201c410c91290e8a0cac85a853121fa)) (q (ReplayFast.packedGroup 6 0x416c02a87d725121aac45c882721d203b431e806f25a61d6c3274a67a66647048cb90ad001e3e6497991ad264645a4110802b20b61f943eb86ab056e09ec99a47e5801e3e6402a8a67010a03d422187e51fe14cd69919169001e3e64110905b00aa081418990e908ba0ba2999c00f1f32114c97991ad264645a40078f99044242b4015905b00aa03e403f87d92666471c0768633242e22048dd92fd8c264bf2999c00f1f3242b4015932322d24bcc8d6822120b6015407c807f0fae1aac8f59331a32e4c2613d82b6a5e7003c7cc90ad2612471c8cb932322d2115425f905b00aa1f5c35592f323d54c662fc86010bfa44bc8e5804f26354c463109318a6134c8c8b4800f1f324c24897821d0056416c02a933126220212998d3110fb2485c0078f9900564cc42fc8613265d4cc6076863320be19643b1845923964a7c8dd530981da18cc0078f990056416c02a8615232e4c2482f87370ec6472c28a933101021f643ed921707924a7c2aa91bb0b9222448e05331801e3e6407a8ff104be19ea997c88123754cb602592c2a5df1b2c16552c5808a4b1214bc29725de44ba995c621009e177a14bc5f90c42187c14b91baa653012c30f830103f94c8e9919196a64f003c0448f98a64b18840278430a64703b414a93218d5203b298fc5f10bca1c1a98ec29305654a9601480552549001e0038088a6370be40fe5319809e10ba98bc455238d4c5600784551f314a5694a81eca393115c98640eda39203b435991c6a627184c231930ca61f0134291530d80920c8a985c493111221aa97cc613064d4b6e3eb807ea58718547ddc2f703f903b6076919690630b644184a67801e01fc7cc42e980de3fea122c60d207d085e31b92da841318bc01480f5048903b60078f9901da3fc417491c101f6085c229820914cd20c630581ec85d3003c7cc82e9106246ec3098637112120c60078f9901da3fc40148831042e4b0c104800f1f3203b47f88029253e472c3089306841308248978fbb0886003c7cc80ed1fe200a4418821701f6020c3ec921725f211648dd52f98c1a4012104c6370c2a19641048fbb88ba4702104cfbb2376003c7cc80ed1fe2085c26782089f774c2c30a80ed1fe2085c0078f990c6e22448e080fb08b2299a448c4630cb10d6e09a830684d311cc336426384f60aca104c4b901f60822076c00f1f3203b4013802d04d244ba076d30d1062085c8e4800f1f320d6c8b4862f01da1f5c04284430c6e0c3432c905b0c2a0a0c897930f040d03b68e4862f25f246b441882170d564b8410390e904f60a0c159905b04be098c03380ec86b74be48d6930d1062085c0078f990c724c4c04287db094e117444892c91f76196439b830f225e18441ad82d923954c4e31c84430cba3eec32c8737225e17e430892c923960c3c16c81ed248f491c1ad4831801e3e6402c805522d220c482d5311801e3e64174d309089a0ba297cc177215a101c15c92f904be44bc123800f1f3200ac10b9311020e1d8c8e5860b0a2a0b7c8149295a52a048a988c89126194c3e0078f99005a20bc944808508861f9622691bb00921f92986d1c10d6e4722982c1b100ce147a5efc31317bd4c0600784531f31100631b8459250d0ba630991ba84bb18bc02c80f9048b0a0c04190cf040d085e8e4800f1f323c0477e8245002209748e3930d05d23fc4023912f043a089c8b49197235a18e410b840104c60ae2179c44d23750ba68cb825d238e009c008800f1f320ba48b4821d225e013c02591bb05e642b297cc17121d10bce0078f990c6e0bcc07d80f52382416c96dc45d06190bce0078f9900b202043ec92172012470424288da85d3003c7cc88311c5a416c13d8055012603d404087d7066e4c0212ec0270022003c7cc822b225e013c0258047237642b47f885ff001e3e64227822b225e465c11691ad044a45a47808efd05d2191482d821700aa03d412e82f3010207e43ec861f242e0a5e96d91ca848b47240078f991e023bf41228ff1052e4be4897930d238e08941169169235a4c148cb530da5f244bc985c6152613110c983c6370cb14be60078f99088608ac10e91c722d201c47fd4297801e3e640148f011dfa0a5c82d805501ea02043ec87d70fc20cdc97c91c7044a08b41159169235a465c897930580e2191410b825d05e607da97cc00f1f3203d4049805525f244bc10e916900e238b413d930181c6130c80491c0a5f318dc0078f99005218540fd8247017211ec19391bb090a47041fdc45d0cb10c9e22c842c852f0ba414b91c685d301ac0078f99044a45a48cb82931c650a5e0078f991e023bf48cb883122d20874110912f235a18540fe81fb04ba095c17483a5052e0fec15b4245801e3e647808efd048a44bc115821d044e471c8b49197235a18e4193826300e2085a193c00f1f3209148979197044e19ec8d64245801e3e6497c91ad048a45a41128326a5f3003c7cc822d064f465c8e3826984be22d2122cf011dfa465c134825f03f61c2c2f185e505d2085c59c80190426091419383a484d30bcc13452f78eae471a977c03905ae07b2970c05f06264a8a96cc04125ab187c0fe52bd85820fb419f52b78ac614f2956c5e308794a3e0a88114916b18540fd47cf8076183444082d711061f3c0f648818a26106a007c00f232d09a613481f68fcb184c19145dfa47e) (ReplayFast.packedGroup 6 0xb8a948c61b03f5093e0a58837049d495e37a8304a48f47ac1455197875e0af41a581df05c2465c12a520d8c3607e28f5c819109147761018284a3970e041714199907e47540cc51c78c3e186c3c651c18466094a8ddc6790b1a1dfa8d6c3cd2435465e427883a892711b424951698dea1e22106c20d24bd44be3e485e0a2470b0418350e98de642b2862c56f097542b61e5905f8b2e1e22247c46d091d416e09a8528a01b187421650018c7e084a7f8c21d22713e66137861b03f93c060968306863f080c18f4eff88da132a41ac2bd040620d442382869df7190421c4beb873209c25bcc4ff0a49299e2ae849294bf481c17342d585aa052a480c3af0b1202cc472c11d033123064368198917b47ec45e48a98c72084a436c889101921163208e6e904f14a4292804d11c91f9690984c68eaf18540fc45fd80de10ea2a8c0b101ae06bc80085238fde205a290c5130072483420d451d88c22faa260c83105b2491a243c6110c2646e223ec045027606140cf857e86bb019c8ee4327821a0b2a17ec8232512001e003808485e7211414540ed908e20d2007c0ed001e4c8414d9196854301ac45642978056495c86288ba831b1d3c97541198a2e448a04ec013013a0bf40fe40b580d20a82007c00f1f324c8c8b480b5023208740c6804b225d046605a817702310a06315875b201d046617991ad0502003c7cc905b00aa04648dd802f052e020c3eb86ab264645a419390e906264cc4102432782d202d2179c3f5235a0a040078f9920b6015408c91bb005e0a5c04187db094e1f5c35587d9242e02d4991916902d2071c8748341062622a454c835d0a92106a14bc29720b6003c7cc8281023246ec01780b5264645a402a817702d206fc04291ad21d20d043eb83130d56081406d80d716f10a5e0078f9920b603e48e080b5050204648dd802f264645a402a80850fae1aac0bb8169235a43a441391c708ba13e2140c00f1f320bcc08cc0b5009a063408c427d8c0200b431580550fb21f5c91186ab00ee07b48f592a3057a0ebc13e828104c7052c41b8252831b02d49919169001e3e6410e8221044a44bc8d692c3238d046608c8ff120b6003c7cc8263238e4c4c8e080f926020632131c1191fe202d49919169001e3e6482d845504c6063407c91972382066c25280cb048e097c897802d252201da0c6c18d264d098e08c8ff1016a01342fc86010bfa44bc8e5830103fe097c8cb418da64645a40078f9920b601543eb86ab052e471c315818d25464c6413191ac852f1f6c1e481191fe202d402680ed0c66184c98991c126021164291842f2396142c21c852f0e9615420c6d28911724c8c8b4800f1f3218ac22a92ae823302d4026932322d2416c0078f990232471c112862b031a148c8e585fd08aa1d3c95281790c9d06369919169001e3e6408c91c70c56416c1128443254a1f5c35580552546098c0c691ac84c74c8c8b480b5062605a4874418da64645a40078f9920b604648e3862b044a4a9494488b926324aba08cc613016a03b4319804d08b210bc28e81190ade3fec21c806f0a79046605a8613009a11642178521064e03b431980a51e023bf425d926f087216fc27c41098056113444040b5a15a003c7cc92f3235a4c8c8b482210056416c02a80b50212470407c807f0fae1aac08c820704c6465a08cd05b001e3e6402a932322d242b401592f3235a088408491c101f201fc3ec92170ba2114c9978119238e003c7cc905b0212470407c88c108b2071c2e48ab08233003c7cc90ad00564c8c8b492f3235a088482d80550212470407c807f0fb6129c3ec9223016a23041fa88d3225e013c80682cd0eb60d7a084c0b5215a003c7cc92f3235a4c8c8b482210056416c02a811901ea3fc408480850fca4c5a08cd0ad016a23041fa800f1f324bcc8d6932322d20884015905b00aa01fc3ed84a7023244bc0c6835f059a0b6c8e5818f8c3e07e20c6c0ed0e6e1d5c8e3861520bd0496310804f03f504663ed84a70fb2488c0078f99005603b416b88d303da0d7c8e3860d0e6e18cc93c91ba82131f64911800f1f3200ac084912f05ae234c0f691c70c1a4c4c8dd41098fb21fdc0078f990056011c08491bb0c42129480680cb08620b340c6850b024904263ec9223242e003c7cc802b01c217e430a8297089e471a070c04703f502d646083f5215a003c7cc92f3235a4c8c8b482210056073c82d8055048e03848e09197021201fc48087d90fae1f6c3f09223094e079c897825f1fe2024c0e380b50f7629bc08c87b306bd042612383f5001e3e6401580f51fe2097c89782d703ce208441184a725120d7c3f292f681c3465c856800f1f3200ac97991ad264645a4110824720b6015407c807f0fb2488c0f3912f11820ef47808efd055e095c4808a5f07fe09f414083a50576003c7cc90ad00564c8c8b492f3235a088482d805501f201fc3ed83c90fae0cdc3ec87e1039e3bec77f824704be3fc404980b9016a1f0423d848508fa121c0c78109023646ec436924b0ac2110c26080e10b6e16c42a648c194ce1744856800f1f324bcc8d6932322d200ac8cb92d3261223020f3c2d703cd4b4e53385f901da110c98a88bd238d299e856800f1f324bcc8d6932322d20884015905b00aa299c8e392d308aa0212969d32322d2299c8e3862b001e3e6497991ad0442)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c18e8ec1001e3bf435f8ee2a00b4c6c0fe82f70a513bf631e876125fa195c76685f920091746746802900aa48f422992a50fb21f5c90b85d10d564a8c18792088ba3174431586311dc63bf47a18459200a3b32904c0550312061c03781670a76003c96092088fd30a0c31784c30fd148f67468221241305c476045dd8886020219bc4cf071a15cc2b5921b040b173c2e484071d2d037e0e783370d56081c10280df0bba04fc3dd50d3843e39d275ac5bd035d3ace74682251dc503ce0c5818700d203ca726d27517e9386e0388e329bf715cc2bc80710c8a0cac5574deb9bd637ec07a80f71ba937ee6db80f91bf537ae6dc8deb01f6386a721c1851a8f061c0e44c619cf208947534c4f86da1022457c01d0c6622ba619c63d24d930c63b092d69783001c6f9806b1c2603d40328dc8918f18640218465118d2abe10c8c4e94ef06240c58043004929265578a49016629da52eca4514d202cc52e41199da22ca4762811926923c0a594ce771d8a4cb47214973a42e1f0408d841691ef1b9c36848b782ba05f2457c60f073615e4332923d0bee1d8c3b086d090031b9c3c4431b915e081a155c02d005237c20e5c04b055502a631986a2807f0c0409d40338cca434a003c2fd1be60c6c75380a91d3600cc6e48029045a115400387d92512485c91188b90eb600fc74f85ff253e0a048078c331d6639e431286271d6a185c36381d710023aba01fc1890316493c5948e63004a18040eb864f0c5639e2019c31b1d4e02a474d875b1be60bf41cf838d11ee00fc0ea81d704de398c73c80330c0208a431581cb12e6193c4b588b70166485c81f845b1d3d00fe18d8ea701523a6c17e88f7007e06240c58024807f010c020803f1d3e398c71782290f9d23de2258d4724f1072e0c281d51256087c73140a99be60c6c75382fd178249e40b88e4d073e06241c68185031600940ea81cb03ae09bc7318e790066087c02f817b02ee37247178007125625ac47b81070fb202a43e04bc186363a9c6f985730af2318473c82191d6a0cac726853d1782110c21f4bc18a621d146188bc102f637225e0cbc10312062c1158e63249e012c74f8e2f0212482c9044c31978230c461952798886112c2288e9f1d4640be30c88c698c3318422a844b1b92351e0218e9e98c331843158bc11be64abc618c027116e22e490b92891862001c6e44c61843e089473180411b91313e29e8440986718a43a2864e9863010c01f8e9f10de38ba5e0c5ff0c023a7c0278e629653013c0268e6311a638ba463c4a308590c6e0c4818b0636231c0124abb844202124c5c6f30f11231e46392cb1b91231e6f981d51cc6075c73c838d073e09bc0c2821d12d624ac05688fe884b06240c592d086370bf418d83fb8c1e18dc1fd431b86363a7c2128dc9002e0bf4307902f0c6e262c332923d0bee1a2c39b86c30ef61b9c7598609118d262e75786b71d45109617e831b1d3e010401f8e2f071a0e7c1378df3030a15ac2bc85130a4e1094751902f090a30c459480ad157510963078469260d0c6e17e8df3073e0e34027826f08b218dc0218dc9009a15ac2bc831b094649e40da86910de614a218dcea301f6114c75185730ad617242e78ab085fb0e7c1c6827506363aac6f9898b1d3e010c6e482fd0886115462742fd808637240268e2f009e398c1258027030a15cc2bc82fd0456089c10e84251d4e3a6c73c8219114e18e475a853d1c9a48fc2988afb18c204741b18c3285fb0bf40f54425808637240278e63009a15ac2bc84250a522f041158227043a3a9c74d8e790c724a1a4c5cdf31d560c6c013857d030a15ac2bc84110c0a123425e898b0496398c020804b1b9238bc293844d0212144c4418b291a8e1f7c056808100b2015c73c8e4d246610cc0ae923e989f3fec753498b8ad615f420884bd1be63aac246831b071a0e7c13a8c4f009638bc208856b0af2262a627c56b0afa104425e8df31d56123418d838d073e09d4618805102ee3724731848d1d36089c5e14c319cc600fc7178c3105ae05ec74d4c31871a0e6c6184af994ee2be40578c4e9cdb47fc710408988860222618cc3102f60c0a4c5c5270a263152448c891009e010c6df48919ba20104736448980ae4c0a18dc38d073e09d42be81890ad6062c7558df31316398c125831b097612f401281d71cf217bc2f4896b043e2244753431b9cc6092c0c4818b063612242468ea31d3e00940eb85e91cf210b42328dc9043a25aa4c5c18903160754012431b8312062c4c5802484c708cc3b9825304c620dc47588430f220c6c14348a58b3a0f1c452532b8c8a01c4995534985f207e29a1c0b3032d134626885850166065c43693428cd31de4334857e82c707640eb82a282bf057c0b18024a68f16bc3b981810b0e219a155c30105554d1612082a8a687161424953418dde1bf42fb533f8bda178c383533d88d618dc220533b8b0e4ce205fc0bf034109562ba856f0a79094612a837904a14ce61da80ad032d4cde8b5844d1eb94cd62cf86f326614cce3338478a6630f343c451ad8b4a46b2997c12d06114c9e1d591c0a6473d1c895822521e90aae30f81fe854f0aac1c982a6a64313f4434412f825e149a98cd175031e43e298bc59724354c560ee824ca603190c10952f78a0e0452979c3c124354bae2b2853ca5a701a491852c3909e) (ReplayFast.packedGroup 6 0x218c02a88bb1c023b2471d844d01ea02043ef888311b611ec43e86909177015422a822d1c6a37dc75c886f01ea4b9a43ec87d071a0e6c18386f50d6615e42b585271d7a3b2471d85130eb2368434c8d8486470c8c6ec8dc30446373a43ecec5045a3b9a431ce1d045a38523f3c7e71b7e370c10d8dce90573a4410e8e76897f001410e8e8488fb12fc23e8dd890472334399447f84c21a32191c32308fd1f9e3f382270442397a3f3ce7d043a39a23f0cebd045639a215fc22d057d12fe25f8e89043a39ca25fc2250456397a23fcebd044a39f223ecdc3043e36fa191c22d04423a2217ec229045a36fa15fcdd9044e39ca149c6391aad037e30d826b03f500360b7817501be0032124c1890316276401240df81be11840e5c065011d037e04680b6801b05ec06f8041001a072c75e8e7304363a220e5c1cb0452088c72f41cb9cd2087c73e400d807a01040218027001a072c7278e35002200f400380431d72009c45d8879054a38cc964923305260c3c2978e1503df016c98141cb8022010403982291c5222440d3c5ff0eb6112c290852f246500361c6839b0606394c71d8ebd1ce6380408382d71d92183471d81850ad615e429392ed0a2600345488b07104602b40f740df82f606240c581cb1d7a3a9c06f8e730436069c74441cb82f6072c1248e7904463a6a124c1890316069a0e5c17b0312062c06f81cb0452087c0d38e7c839706240c58e690446397c0d3c1d700c6009206fc041015502de307930681570984948403f816e3b6406f832303963b3401f8e750076037c22180b71db21174771822b05fa021417e84bf1c7e00fc73a80b71db2037c22e8ee30456072c766860d0076073420584431b6a0e8c2be818902fe06142b98579030e1f6490b9223083640fc0f680770a16162428682cd075e04ec23e80111c0a0924058847f016602ac3e082bf23fe388452181a702d2395a0d3c1a5034e218a25fc03f1cea02dc76c80df08ba3b8c11581cb1d9a110c14b82fd80a60154736403f83963b3406f8443016e3b6401f8011004e011c020804b05fa377471f845d1dc621bc3f088830fbe12fc0408e8d00aa38cc1498e208fc300fc0208ddd0022011c70280f51cd900fe05b8ed901be00fc22e8ee2807f037c05b8ed9007e0c8e22f8ddc807f072c76685ff0c8e075406f8443031206140c5802f089200947598053052e38fc04287d9242e106c95f850b007e3bda18dc61f2635072e05b8ed908ae037e0e580df10f90a6e30582df2529037e0e5882b0fc23b340e58011016e3b6406f831b1bba00b40148e751c0a188419140df83961f9c3f08ecd016e3b6406f80f50536381206fc90f0fc23b3406f8eb312e718dc97e40df921e072c74687e11d9a014c05b8ed905363814049897301be4b6a4b9c187149e0374535490f80e2072a43ec06b1c411f8675581cb0fc21f9e0328ddc8fc3072c3f080711d191f860e587e10fce20ae0378e568fc31f84208838d0ad615e42038177243638fc29385131a061ebc6ac47e7827a1f84100839507363b0419d822117bd1f8618d844d1bb90c6e03281cb83963b8c45686b31de50a6e02484a5245109f61cf838d030a062c06380cb008e09c20e5c0b720123b62079c2ad056502de0e580b71c0a0124079845b00ca109421e40f39bba114c0e580b71c0a01242248e8d1bba0c6c14d8e2100aa03e40798e75005a36d40bf808304ba09f47798ee30c7a4bf2224c1890316075c0388024866f00f4063431b81e60cdc73a41cb899e15ac2be84b51d9a0a6c71080f31cea02dc70281cb2452091c01e8ddd01f2112402a831b066f087411582271d1a3b8c3f48ec08637183401d90c720510a6e0798e75016e3814267857d0ad6062c0c38eab0396091c035833701d23b3425a827b05360a4c01d860d24523bcc746803d0c5e377410e8059063640a22e8c29b01dd0cde05b8e0500923aac0c5818700d603a4212829b1de64bf441541cb8afa06142b5818b0196031402484b481e702dc7028047030a062c755825f018902de05b8e2100d602dc73640b9852603ca05bc4cf0afa15ac05284bb0312062c04980f7016e37740e58e8d066e130c779863d00ca174421e8ecd08c200d42428ee3156621f491380b9048e1f8448780248fc3061402090d314b91746032804314ee116c2f4842c866f02dc6ee8065016e377407b84cf0afa15ac05284bb066e3b342428ab8866f02941cf8189071a06140c58a77249e24f45028277016626320e5c0b71bba03dc267857d0ad6029425d81d700c629dc17e8ecd210a121477984c3157102de0528337016e038e0388006816f0cdc014805501ee024c267857d0ad6029425d87e71d82174477984c301c6485c3f08aaf15da08b47718bc51d9a102c2428449140640fc05b80b90c1225cc1238ef7039638fa5e2c45924952bb6267857d0ad6029425d8189031630242428ecd00e2493a557c0a5073e0e340c282771cea089c6048aed01662f12415c6b51dc517462e883368fd3229c31c85730af201c455747e79bf60cda2e8c2951c35038e3f380550986038c13d8e1a866f3a342e882211d820cdc75545d188a64a94867809301ee015474687e91de6174472b8029099e15f42b580a509760e541cd92a50fb2485c31e9209254620ac3188ee3001e3bf419d92fd17c2121476652098052)) (q (ReplayFast.packedGroup 6 0x107c23540a9815237240d3803f040a110c1048007245203c425880e28413022c102c1a70395074e0b7853c834f004401e800681c7398c74f803b01c504660c4818b12da0092078c1850316069a071c00d007e06140c580c7018a11ec123826b1cc6183481f9211205102e6231902e815302a401f80b908a6113475181091d3d02e608c806b1c260e540548449073e0a8c73c8059017218dc006803f01c637cc10481d281c704641ca80a908920e7c03582a31cf2016405c8637007e003407180850fae1aac07881d3a4da3aba08cc0a9089239e402c80b9001a00fc0c481850316001c01280e32576075474f8e630c1a113404287d9242e488c122902908f603ca054c011000e012474f844d0022001c0228e2f008e398c0248e9f0172003405487e90f9e3a6a054c011000e009c05c800d007e0fec73c8ea301523abc12e81d31c2502e608c8455023202e401f84430d42113476441199d4e02e408c8011009201140068e9f1c5e074c7098055052d074e0c3851e831b1b1c2fb41198172074c102803f030a062c062811924220632102d2290171074e05c80e3007d069e13580c4831b11ec25584b11d46111c74f4119801a00fc123826b00ee398a071c1850316038a079c2470199038e013802f005a3a7c73184b104d6033205cc0b9000e01c4071839500d60e7c1518011001a00fc619810901e639e2084c457205d03ce75782ab000e014c5e080f1105e4a240418ea7089e3a7a078c62f040e0a0c70940e3872a001c035839f00e20a8c029800d007e02e461980811d5e3a7c73c8e131d4e37cc22782088103115c04040b99d4e1afc75140818946492a006c03f010202e40068c6101e2037c07140f19d4e08ac731400d801a372205cc00d0172037c6e480f3000e01c407840f381e6183c61840f381e6003405c80df1b92001c036817101e103ce31b80b901be001c008860f03fa03cc1b8865681e7183c05c80df000e00440fe800d1b9207541cf8395073615e419f89df01e201a410982a90cca17dc37586d081e339e41108e9a81bf011c06f40b9801a372400680b91cc6089c3f48e9a817339e4731821d1b91020601f800d0102183c07880f30fce063431b80b901e203cc00687e7071a15ac6ab87890212117425f41098ae615ac267820481e7042408c869701e209840558011073e0e548ff80f2821303c4307800d0c6a30c432b87e70eba02ac025810882330464054c6650151046607880b90c1e3a444158f05043a08840558261034a3b14594802703f23b449a482cd089a3c0c08c86c50e76208a078c60f0c72195c078807125d103c62b986390af201c4964844102ba14f205cc60f017230c40788573114e15e429e807103a502e607886390526110c00680b91b7215f42b58dcf034e36f40369241256648fc6f48de1061e18b40e9852f08b211742248dd11baa235c2618dbb008a36dc25b84850f1e35aa0e9c6390881069e078800d02fe4b2400682191b7e04f46e7860f01e218e432b8189071a06141ca856b07360cfc3ae8de7060a1e2416c81d3027601346e88511034d074e07882930ad615e422c852482ff04f40be40f1801a183c0bf80f102fa36f46dd81071b86017c6188de90c620c7429881491006101c4179309041503c6006817f1b7a370c3078573072a0e6c2bc82190fce30c429e83451bd218c418e853101e209244578de119e61a6467340f193b200343078c311bd2062c0088027009a374407881d30cae33c48c982fb24764cfa0bfc00d02fe05b43f38219809602aa0e9c7370ec64a2c6f3417f801a0e342b5839b0af236ec0bf81a50fce36fc200830b1bce14a428a82df0f12069e66387951989069602780aa82ff00346dd860f1ba203c40bf81a50fce02ac00891e11b9e370c0c483950736061c19e8de902ce0c54318852f11ad0696307818d8ec64b920bfc0f1001a36ec28980390816370c0e7860f1bce182494f887910fe232c0848c311bd218c48c986c50e661b743de82df0ef6198423f8dbe821300341c6839b0fce0c1c130875681e3110c05b4081807e00340c48187034e0afc0ee861b0156098402593490022009c02781f9059a020407888911bb236ec6f385ff08962204289874f10fe487c1e488cb25ea1ccc6de86c51bd20cbc907816681e303c408481711ca5042611281711c9103c60788e3b1dd63b24304810881e3089422a8e2b1d2a05fc7404081807e0afc30d826103f20b340d393490156013c025852b004e004402381dd001a15cc2bc832b0172086429e869101e2020470e8e0d1c4a386422a817f82fe4afa078ce531ca2389c72e80f11cb5020604085311dde3b5472385ff021304240bfd22125e902060bf8185030e02040e881d31326250c4ae8a2f076a06943b9824e8103063472380811c15063602a852b030e063471d8e451c6e37b422a86290e8a4afc288928b0816024c4418ba7027e1f320c6c0811c0238246fc80f188aa1d1495f86c51045020602a80f5012623547648ed308aa063407880808d2315cc2bc853d004e22446dd8db71b7a36e46f4840b25ea144c083809300b614c43fa8a1d0f750bf613384ab01950afe006847d1bf6069e00681a705fa0afc3f042fd9b9e0bf46ec41a7801a0c8c0ee861b0156098402580470022009c02781f911ba4c7434888911b9e36ec0d38dd88d23) (ReplayFast.packedGroup 6 0xcbc8e780fc9c231c343b441539d363a441ed82030f2a38445a38da7176e01cc1dc8c09102a1fc40a9817c9c231e546d38bb7181216dc06b88170936211c35b828c9c1f384470783a49d473a3473a44018582100274dc795193d3a563be8f769d231e5467c4e8d8f2a3092744cc030c8605bc19f4e859cbe3482740c7931a75397e34f85b91cbe477c3c84e7d9bc21f3a73bc4df1a4139d66748d3d06da33a469e83c31cea2ed473b82c107ce10241578c9d07c236c42de8a0314ee1a6c40c820111ea0cf438687909cef39d45da8ce91a7a0f0c67b83dd1cfa10241f48e769cfb39d45da8cf707ba33a469e82af1cef32747048db114ef035c501869b14ee205a43dc87b01ce062c0548bc1004a19bc060827c9b7b0f0c1d28dbd0262480a73acce9037a34f2739c0d91b1d39b6221864e99d30fd443c4101820233a272fc69f1cbd04e62cf81388203036c26c81009cbf036c1464e278582378443d87771c4d39765018bb49c97045c7254e5b81b216ec24d46e3a1ee1b8a704ce0919ed395e34d924697d704b41e38bea9ca7326c5018bb29ca32d8c25f8ba89c9702940c84e45a59e280a713c2c110f60fb43bc87e690f31e8c43c4e159026210c5018bb508020804143869f1b1d383637d81350611351e25f8d9a8f3f1e7c6d648799c4e392c37a88790c5a351a6f9c66f0f0d351e37a8c71168e02b41e383fb0f1219bc2c085a11c1a35ec4068889114e364243cce4b078e389c37a837110f204b45f5c5a5265e0684135878c90f3389c5f58e4b0f5e38545a388791a8e33e243cc6f50ffa0f1c3c4856b1c8a21e25f5ce2706e21ebc5f582c11b621bd41e3852305020c1c182811703aa2d1c64f8d9d075a162c0ca880d107a0fec3c4866f0c3616846bd80af264e37cc6384beb9c4e2fac7258e4f8dea18b2723c83701fe1af48e04beb943a389c72586f5078e33e45a38c9f1c8e31c405683fb0f1219bc5f58e0c9c9319bc1294e47968e0eb437a87fd1af60aac3f8887307f239161a78c248abf137c2af4e3f89ce35ca2afc8af01b236ea185c4e70b120c2a18cc81301ae0c642af81ae9c6f4b3c1554e33a59e22ba43cc3ad1af621e4717d2fb055538ae33f86850bed38a661c84bf19d938362d0859d1c19389e3da8dae9c4302bc8e84e1d89be03fa70cc39304ed38563ba8db09a8f351c43d4e1387f2130c1d68afc9c1b0eb44ec82ab097e3162705c3ad055538266118203193938165a182ab1af138061eb88ae9bf721c440988af1b2137e62b28575097937ce6f981c89bef158c8624df3830e0fbc0aa833f1bd31f3c6f3c779047e0e926f0c3c303e61be418243198306204c42183190295280e2de8a029bbb31c43fa8b4682a7045c8f2414d82a6053253bc8470519030e0618a769bab2b8c06b8b009b8705d41844dbf8dd60c1a6dec3c3074a0c0c0f892029b7747cc40b4db78fa620fa6dacb630fea2b8a6c2cc2d0fea2c025efcbdf187135665718c09167933ce1f081ae99cf06e45c54cc581b63482073c1890586479a072c0e701c904de0f88131061102fe09b80be986740c496991329863205441c87c5049a0aec0ee83029813035c1f0889097d74c9c5f0c83d10192f7e3fa8b0e978b2c3c1558ce4974f45c43be9174825704ac09b802494872dec67485bb16f6290c0d74b9f8cca09c2594c4df1b052c1e11883a495db137c08040e581ca009255dcc5d01b22d8a557c2c50da1235e1828307009607ea440c8d711012a467fa83e1248d0c6614283190351221e44387ec94ef168c0d04a67874a08c41294a5d809211aa521cce901b22dea45ac047116928761ea8a1c945f01a491f4a1d87a631ea501c0d7035d276659b82ab1ad9264e64d80d7176525765e88c151fea2d5a487c90f191203645b44943981a0aac578490f81ae036c5cf47058e0a305246dd1d907f1235e3d788d68d9b1b342fb48d78f4e0dc469d48d588d6019422048bb80c648c2457c0d90b7606ba09cc1390341229e26a84928f9b140429246798cf21f32134c23f04d122064408cca912316dc0d748818f5e32ca43ec23f0cd921e61ea83d3193e21ec67c47ab8f5636ba2eac0470ba920ae0a285b70359208e2ba84b48ff304d429547f58b224ce23f4c41f0a551f9e2fb87cf041e0cf23f0c27304ee08ec15b47cf8e461c9c2fb47cd8162094a3dec12d078a06823abc0db1b2102760c5809c8aa30f842a846298b4218a2268c3b509a11d1602c8aba8e67112c3fc412f89fe04ba140c3c51e0108e6111828083cf00dc0f341d183a208e238dc3b50af90fee1e383fa865f0ee4197425d80ca0972122c03b04891b7630f9348890f183c2434691889a4afa344c3b7237519861e093168c5b1694998443f80e210fa314c77509461254866921a8c13472c126457d8b1e4d0a2b9c58f25f64d0a291c3c7026a1bfc18344c387560fe225fc58b26710aae2c782aa895b1bec294449b835e148c080447f88da16242b044478df6416a200c15507de0cea1fdc6f50f0d0e6e1e18beb06090cbe2c881968657139c07f43118b1e02bc185c0ff0fd61fb4409888714ce06ba15fc6890f150aae0578196852f0c441424293893612b42bf419d808a067496e92c484bb117c38d42499e3240dc112901e8433405480f821d1e3108261f1828a840b19940d3c63d0d4503c6008843c81c7))) (q (q (ReplayFast.packedGroup 6 0x201c672c3e317d7204c5014aed901a02b4119883d049921ee1f383eb246203a41ff8e2510f62f445808c2d015a3f341108f0a90f7389443d8203178e2bc43828aaf815a3e7243dcbe716f6035c6dc44318fde040a135c7b50f4636ba106c7ef198a03fa0c9d1cf020501260c98879009101b603690ff1fe23d8a036c431044a08ac875404983260124033c371181901861ee849a809301240c98879181a064c43c89f3155e0182024c0670092064c030877510f227cc03682c110f605660ac820c80db064c43c80610092019c0368d3b03262bb2036ccd913e61dd4073823b0dea1ff45f581371a2a072407284e7030e0aa415180cf23ce18fc69982c509ee34fc39a87172319019e024819300c20f0c1c883f104d50126024819300c221e45fa8c7d00da019c66c820322660d4c69d86f50ffa345427384f7226d01261c8819300c20f0c02483ef04d707242d2812d03420c0c13591ac835303d47ae410b81ae30ca024c393078601840d482bf114a01241c8819310f22fd463e8cd9040633946de86f51a7619341a9916f021644ca6dec3c3057e34544528d2b0c5a0c1458d826b015e3f5c2888fce99cb0fec606cd3b15db1e6c69f44319e7a087c7a7419386da064a024c431264a012413741938786064c4aec3e9055e1022474c79b18411bf66728cf8832706f40c94311902625720d4c3c30dfa1a143c34193832601845768c0300c20f0c15f88e903260ffc0e08c0d07c2035c5768dbd146e33e46bd8b470582139c057831101fe19bc3f5878725e6204c2b581a91812379c09e8da726821cb419f4dbd81ae0f8403083c3057e280c40a88170fe2211c3cd8e050d360de41044ce58f3633d2576caed03b62aba606c061135a327c557879b193523a6474895f032601845578c03976e1e6c5d948e987ba01841e182bf11d22f443828c25181a280c3cd84e7102e30843f786f501fe18b40578af091d30c3c0c98c0303ae084c96992310c720064008806107860afc0e088e9155e2d1c0638c9f1af636bc05780d70c9a3e82601c1931806327c03083c3057e35ec273820301ae28dc1ee81c1155e2d1c6d7831106a61abc8a585d12041300e474819295db0f0c37a83fb04c20c12474c3dd080201844d688e9155f0f0c37a83fb0d0a19fc1308305058a1dbc2fb86350ed1064e03083c303262da45db869b155e4a145bd4aaf96ae2da41e1830f040622ec899835317661bd43fe840917360e44557862d015e2b8a45dc213200222ec31c8f6722e608b48c84aaf878644cc7e1835317661bd41fd826b0609064e0c980610786070415f840907a20f9c63d8cf919ca2c3c06b8a03015e218e2738dba832701841e183dd03262f443828c251406205440b87f1108e1a6c14582bf06f207044a14193861e064c100821325a622ec31c8eb88327064c4748c9f10c636ba474c79b07ba326c200c20314ed064e03081c107ba0f0c37a87fd0f121e1c20485810cde0e44183811702ea1da4386840101a2064c5a38d7b09ce0c420c9c3dd0b7a3ad440a881710321fc442388f50f22190c0ca819306f2477464346438d362c020c9c0af032510064878db882af0ee4155406180c2055c1f48e96867303646904211877247920abcce902ae34fc3ca8e7482af01841fe8156831b1e545a3415780c20f9c0c6820102ae0fac73a8e8d04264b4c45d86391d6e3a6c06b8e8483e7141439086eb155d063673a806107ce0fac74881571d1a063475b8e9b0406035c80f418d80c20fac077415787fe01860308e96829f0364576406186da018209cc2c10675018603082af1d89018609c80611cea0b34440413986da0182061c2031e9d0276474877e80d33da43be8f6480c301a46748ecd00c201b663e89f307862fd474480c3058204e45c581c901ae061409682811bce0c0c0f9809d00da08440c6833e813b300c31c8e9d013a39f209cc2c118fa080409c806d067e348469f870d07c6397a09cc2c11806190c0aa833e818731f45fa821325a618e46628e7c80c333a4766806900c23364033c2c106762fd40b78de9080207240ac814f030a36f2030cce91d9a31f403483c317ea080c0ab8b8b0392035c096901f018641e409c806700c205fc85c41399cf239ec1e1900b24aa0e94137813905de34ac992913f0a2e44d20abcce91d9a2fd463e820300d244cc1ed81570e1a0ce20abd141062e34fc85c871702ae34ca766c0691d8b0f0c2044ec19e323e7407d90349cfb3c6473e90309d3b373474e822d1d513ae64878e849d1322ec03182c11d113a8e78c8f0b01ee3d82742cf19186639f611690369c4b3d3c80f80f51f8537a66f48e9c813b02740744de99cf608846e64db9a03e3c64110903090c7080c1a9913286733a1469f4069a5e239d46f481d71d720b0474692ab06720cfc3218c0300d2018c16083c310c636e432b81f30c220c126dcc86305820f0c6dc875d1bce003474d8eb70efa035c712486385820f0c4318de71fe636e61608e7c90c73a6c75b80d710c636e219cceb91cea37a403683391c5a3a8a75ccde91cea3aae10993010c723a8e3b68ff29bd33aac7518e751fe60b0419e8de106760f0c0b78169060e0c0c3ae81d5064637a2759c061011e004c0744eaf88d21972755d2ab1cea3a8c7488e9b04061e545db80d70d5203bc6c8869d20553a9e357877e81fb) (ReplayFast.packedGroup 6 0x1bd43c485a10f3e032c46b82c10b020fec33788a50e6e06f43bd82cd18ba366c7f1851703ba00b43058309026245847ed844d253e144443f88cb0dc9145e0248fb704a20494176883f1fb63e9c8ea851726722cda6cdc1bd06c201241e386f511ae0b040e087890b421e7c62e858107f619bc6cd880d107a09441138be716ae391c60a4d9ba672366a62ec04916c630e47238c5c991331c46ce8d7b168e12fc8e78f0280c301241b083c70dea1e242d0879f114a01846448d9b961e2b8c7238b329913322440687ef1ace040a030c04900c1091622182449103391c69046eb9c8e36321b0c6eb1db206f43758ed90dd62ed4375888106c20eec0248c6f058207047448b45076a363c06c84df116603fc2c587eb0fda366c4098839026a22bc181837d26291bae74b8ff311020d841dd82c10092235c06183ed0582012475c86eb1d4619d43ca800d18491bae1f68795146e1baa46bc8d7060a18543b74f0389ce02c40814e7787a60fe2440ce7700920ae44404e77838206f40248e7700923adc7488f018f2a3bf67428e471b213bde7f98dad0f3636c273bccf71d12366673b8bb480c32d8c61c926100c23172440cef71b320b3443c88811a793bde1b68d989de716ec030c0d909be0182777c0d91b213bae27f8ee7883e48e2771c6170d193b6643c8d3c9dab45c487c824b1f993b4e07581629da316f424d4ecd8c361a326cccd991d2d3b0638b87908dd70b0437c86eb0fcd3a8e3bc92cc9d0313fc73cc59b083e149273bcd8f1c8f036426f8dbb1a75331669d8b328c7f331431f4d998186351e1dd92629a770f744574cc5808a011c184463fa4d6031400c8241268a0a8c31f923e909331b40568b428f7b0f1c8b447ab8b36458a259c7890966032a3cfc3c515fa02bc62c47998f322c6a33cc6790f3d168e7518ec101ea03e47e840c38f5601242d180c310f206e41b188488f571ef42d180c310f231f41b18cd917ea080c1ed8049188e08cc58d83c7114a36644218cc50509168e1b680c2878b02b492e40bf8b460f1405f479f9b621e7c69e46798cf21eaa618cc710f32311a424cc7d188e2e2c66c8bf50466035c1f08203050a212440c8ff51a411ef6061836d1d2d0a2e283857e85033a741458bb281c30a040708302861716943de42818606187c18340c3861630c4140830b10f2030c31686f506161e6c69d4c3190f234fa140c2810372030a3d5c7ab1a7d19e63cc8e808503012418580c31c8e3a746188679050221e45c54281830608cc43c82811a7a34fc15d8771076e351c5014e478616391a33cc30b0da619e2618cc4718de1e64638467981860f140248879025a34f463e8c471a7e1dc41db823307c619e468a85a3037206845c580a5030630c45014a9184662a42145c0d71b5e0a2c8f58a029cbf1e6c6364e5781ae395c5014d4790320e12455c8ab18b10c6681c824b20290c2e0e080c39a8e39dc6a3831901860f1c3c485a1165a012457e80b10f0e19bc4528b3716022d1c1f1830b2469351e72f8d4706320f1c06188a50f0e1e2433785a11cf23b4272fce471a8f012472f8319078e030c45287870f1219bc2d08e7918b231c40578049114a318c1f1922f0617035c1854b07960e351a72fc049185a02b418c83c7018622943c38c910cde12fc406883d04a2077418283911cbd39e61da80ad04663224674cbe104a522ae4538c5c863322ac18c8e76915733a44554d47876a0c1418381dd022e39e40c848ab80920c6469e8c7d1156311a18ccecd037a0c62061c0c31a8e39de43c8b1a9a8f030c6a38e771da109ae1358c0c9cef21e463e86ff1a56162c6628e7711653b460248879188d391e43c8c7c9a8f030c74b48e78fea351a145cdaf07c61a6c14546898f36363233cc3b70d12239c33c41658b8605940db4db58c821cc214bc773052d030e0de80c2921f0f6c1f18cf88187243c0614a918d3a2a426ccc837100e0ed40568c8904a6300e337878a921f36d448786ff0dea3a746018e4701ae08cc1da80ad1b3236742c584bf1166201c4068843107a0a2c35882529b33280c40a87f1097e1e6c6cc4e47968e1e6c5a14c89876a12fc4ec490f9b6a1bfc5808c91015a12fc40687ef121e38746444e1587fe3f326dac6f5009231b43cd8c708f871f0c042431980923a7476883191b6a08cc6dc82c11da62d146d88bb51c2a3a241da80d71c8d3b4e768818d115708cc05687f5101a20f445543199da23a746da8319168a36c45da8e8903020ed434d85bd01ae03fc35e826286333b441198e9d076e3adc18c88070f2a3772768cc6f1d731e546384297852e280a73ccbe104990a5e40a88170f8a211c14b40c3837a030a43dc22922710276408809c8187012415983bb08120f9c0248ecd1d7221ec6dc83bb07220c0c09a80c304264c042f685e30c7239e2766ce9b19393b1605680fc9d733a746118bc715e230945ab8e459c8a1fd274ec3e107c62eda744cc6f015a2d12742cb47015a31c273ecf511e7608a47aa4e798eda1c02061c3ff02ea080c06190eb044e44ca73ac181101d39761019021044e404a6dac7eb102636d472e8db09b6b1fb43f887eb102636d45018ddc90f7012430f81fb00260044020804710f60eec72fc2b3081138162bb85690a4d37a664e8b01185a36146f3c0ad1b7b203441e82509b7333dc5ef8cf916f6)) (q (ReplayFast.packedGroup 6 0x204c5f383b704fd0f6e1ed8e968ba7213417145238c221c221edc06100920ef420283db00c210141de80490a462c2c5878afd0696077c87c818f241a2e9a291c061077a0e9c2e9852318722f7c0ef80ad100e2034409883d049a0df40de8a428a4706f403083bd0a45174e0248c350fea201c4098049194e06f45b98d3b197d0f6e6658cf706960c421dbcd3b18290c7e1d8858b023a0652188cccb18de3a240ef82b19f9a1c2c87c429787ba20aa13fc1bd16ad084e3d78bf480c30d840308e9681db1e8c58d406180c20fa420482af01da3a240de8d9919ed054e31a873481db01841f48409055e06f4076410d89be32fa076c52301d904060568dbd0fe903b60248ca7161e30e45ef867503be379a04ece47197d01860308049013a0a140768ccb193a2d1467b8d3d057a0f6c1d683f910e2215418f870d1b621c3c3b48dac81db012404e828500c203b46538c7b161e33641d98a1d07f221cc43a87f10fde2f148f28117023a33b43f48cdf00fa0402076c049013a018415b80ec80bb013c02e40ed850a03b410191332602084c31c87670cf103b63d78c7c813b02740de85d2813b012404e80ed194e30e463d8bdf161e0ecc43240ed813a018415980ec8217202c42782e081db10241e883eb052e1bdc8ba8e990efa03b41018859186644cc13f88ba81db30b40ef8de8813b3a4403082b1037a0274377810b07fe3a6c10183db1fe63adc0768231021a4c0410986390ecd04363be800d1fe6012473f9149074a098487682df20f605a408681530ed21c84165410b88120fac74d8eb70406042a158c061013a0ac474d42e5843a0b8a158c203229a4c0410986390ece3fca04ec34b0ddd0186369806105622f1c611809d15e10ac603086d3056230e467b809d161d0ac60248061031e0ac436986fd050a0b946658c6f1a7a0af40ef83af07a60fe48f882e285cb012414286d306220b941d982bd076e30c237ec6d300920fa418882bd06961bf46378e89168a077c1d782e31f6e39a4735885110a6032c41e91d504a2093447381910d7a1ae41188117000a44341d2931325de044c91c46fd8da60c441d9834b057a06341db8eb88a473c0475b43b783be1bf43fa43118092332c5858c35013b02b433a809c856301843698049076e148c1588285062244cc704879917be33643f88a1d10e6384a3ccc049040631dc15e8798876f01245eb8bc717a2308c5f38af1057a08cc1db87f507b61dc473a452380c20acc291486583be2bb242cc3b30ee20af44328385106a21648ea831f0f1e37723ccc3b3185a36140ef86fda586202a37bc04919962c2c63b8b73186a333474e8e448a470184024840907a20fac1888523052e44cc1018c77185a2c040ef80ad21f21c2c70a45239b7231ea14bc04906962c2c63b8b73186a33340c083b501ae08cc14b432f8c221c0a188d301042618e42f685e30eda1c0a172c799168d01860308e96850b0a14653835519b10a161a5834f196501864ae81bd00c103f690382e480c301841b082310092174c3b88e911d363a7410180ed16e62b8c5db83b303021a6c41a40ed8ee2060c06b86ef050a0ecc15e80ec80c3018436980490a4603f413b866f065e2f5c6118af1076616443bf831111c10cbe337800d0092174c748832f24623a6c1018eb701ae1bbc1a58e7f20420e94074801f25dd1bbe02486e58f2a3332197c5d31d3601ac19740fd8a4603f2370c6bd01fd18fe37b85f681fb02941b085d301fa01ac92a40fd80923a4474d8203065e48c475b80d71cba408407e834b16150cbe748804900364bbc755832e8a47012496a8013002a004407492ef24620d8429185d3993a36c41f185d28a473a4474d832f8406383c06b8eb680c31b4c024839307a20fac1ff83610a4619bc2e98e9100c209bc052818d013b16441dc809d065d018606f92d50082004c008923101d238940308203069631da2e9cc9d1c1236c453b8bb48a4709d4138804725a90d867468c22861716f40d641a98042005c06340e1988e02b458d40c38dca174c37040679fba3dbc07a904280c33f340d490308093018443c804906c20f1c03381b90616030c66c80a511022e2a061c2c106c60382033c06110f2019c024806110f2311c58d80ad018607241f88361078e1dd40c387f30572148c030804910f2030c1b082b9188e2c6c05681c9181a0fc41e386f50f1218fc2d0819a8a470b042918ea326822c1a030c36d00c11bae035851e8a470b041078139067a06c431d82a6833713dc6b38fd081c3066c07040c98032004406440618382030c1f48361078e1dd402486eb0582148c37e806118e230945a38e851b3a0ed425f880d107a1bbc337800d14cd1bbe0248c2506c20f1c3c58b4718e2367425f880d107a3a146448d7b0cee3f84113825080c301240e086eb00c21bbc46b804901860d841e383e905821dd4204866f037a23a40068b39027204f40b4830303ba397c128883710261e6c5d9872f8b7a0f940d646fd858203840988169018a497c19f818b04820cca377c3610dd6018406183c705820fa43ba84090f0e4bcc377856b167204e419e815d0c821cba375c049038206f43758bb71dfa33e2375c1c100c2012446b8061037a1bf43cd86eb1765235e3cd88488a2f0f9475a4061809207040de8361078e1bd446b82c100c201240e08361078e) (q (ReplayFast.packedGroup 6 0x20dc41f883910261f4c46181ad027a2dec0658b2d1e06139c110822d0d823ecc3c7828f06663f025bdc3c106d22d1643a82d1041e0d02594c20903be06f41e084d5009202b4382866f04a220fc8ea84bf1ca20f942af8d828e0b0f043c587870196063c7de86bd07df13dc00242cf878223841b480490502251457182cf078a1e2c43a82d1241a44543c791110c661db2167c3e50e090a0626a8049015a0a04337920d04a23edc41f82fd23aa001425f8b2885031e2c3c380cb031e3eda131c795041234f41b4806081db03b4135879b193631b411981bd050103b615980490f2a03b43b38c77186a2c2c66583c111c21a6c1f186e104c6329a076c795056608243b982cf01da07241e088e109aa1bbc1b983ef069630e45878c7b05e62dea1f7c3c1081208240248b450f161684906878921f21b4c0ef83ee968b1e7c0658e1491c30f0441ac3e711c103b61598795059e08243b980ed0dde06f458d8c4718fa33640c083b10d3608cc41a43ef95fa30e46318311857a03f2076c3ef0622311c1b580ec86230f0447042cf84121dcc0248b4518de34f464e8181076208cc34d83e3059e20d4188836919ed2f9e1e084d497bf14c40d64bd78c8242ea5e8c233075e1f1234fc69f09952f1e6db8252978b0e0415e8b7b105631ea5dace37115d20061e58800974f0d2446d4b57804200747694b398fe60f2c51a4b3387960e92583c61d0e0d299e30d868a81fb0ec407e831e91d349a429447058abe2cca109cc8707c22e6a104cc250e0a084c533820907960abc1f488e915e30dcc2044a678f462fd2109c7050412308c10981c9055e0fa41de879308120dcc6104a439ae602bc59e4943961602bc65d4757803e005406346fd8d961bf2382c20900921d5c5788bd70e0a30945ab83b10a2e20543f88943148628747264a4395e201245eb83b116ae1c1428b88150fe2250c10483bd057e1e5461149d98da60b9a4c5c3b1063e2762473c5b51d811d5e0de820911ce262c5a38c9f143a1d5c6bd4a1d87960afa404c809063d1d5e69f83ad015e0aac273880d0fde1d5c07f498b837a262c3d18c7c9317082447383cb057e06f43d1820d80922c6c6598d15076202bc15584e7041a2032487c7290ed9239e0de8e9691c30da420444d58b3a262a265c46d09aa132a07ec11d01f908261048bc691b3137c26248d787a60f6467c436190260d82104c20917ea1e8c612409d809202745b948bb8042005c06243b78b420eda440d26b0362011401e817c859f02b40c082ce8d2f1a5c3c8419b8196066a3f6c55f116603fc1be85590fd61fb4446883909961abc129433986722e2a43cc6f30ed11a5e34b82ac8f331b4c3cc48758e4e0b42104c20915e121963638730841306f41048b57015a0ed4432837d182a036426f88b301fe16043f692f310723922432c1bd16ae02b42af8c1490b3163c45348558cde4bca429c59d0f1121461e08788876f1a0c378878485a316843c587890cfa1a0c94642cf859e0b42179c0d7015a08cc1db87ed05e61adc07f482b87c2395a3f4c6370bed156e379878485e708cc2ad82f28f3319bc3c2455b815a1fc41db855b26710b4605683b503024ce40c8855b05a11d9e65987a319991c361f7816481db1c340768b468e1b1c3463e87a3193d1c360568181056a08cc1ea87990b421d9c38687e91bea0b3c7e6470d87aa08cc0568181075e12fc99c81910aae156c1db88ef10e61c3441582d185ae0b44941824c90570f542618d3f04d61a6c3c886f31c211fa60568181075e012440687f1107a21cc129824d0cde1e1413586f30fd220ac08e82d7098634aa415d0871c620b3a3f4c04511b24b123ccc3d5046602b40c083af019637d47e682cf055634543d18d7a859f0ebc16743d587aa0f8c69f4767846602b41d785a10f161e243378253107e475425f870d0de609aa386cd9d0f4634aa2bed1c117c215f2385c2bd101e15f237ec59d0e0d1bde33786770f162cb2377c90f18f60f7c64f4263846602b41da818104a6098c41f855723aa4ce2370c66f0cee1e2c65d43b7876a06043f888390f8a0644169824c86c321c426142cf900e20340a5883d07020b3c126420980922bc46118bc717ae16441d893390fe221cc104834704262d5c1b08bf507ae0fe21b0cbc704262d5c1048c2315e2164499c880710260d9c1db8be68413084c10481c88427308c0de821284130d84030c1bd00c1063630a81fc80c30824024818d19962d145da83b100c20abc6378e8903be363c06c84df01fe1fac3f68813107222bc1be824c810f0a3c043406180c20f9c20483bd1d1236c40248ccb18de077c7398517102a205c41c87ef0dc209420c6c2090dde0abc0c646ef80c20f9c20483bd031b06340248eb90dca077c080c67502010b96115916e851b33341ab8dae841306f41468c9d168a2ed46d883e101ae012466583b10d3616f4501879b14ee205440b88191b5a21343f7884711ea08243c883810e1a1da436986ef04420b92377c14f1b1d0a36377818c85130a341be82888ddf1bbc74d87951d6e035c07786a91b221a7482346ef80c21bbc74d8ff307b63a742c883b30f2a3adc6d380d7181216dc40a88170fe2238c42391e505b61dfc35786bd051a088424d43db82ba386c296427f8c2a09ca030c3db1c9a0f6c5788c2300c20ef45e387f5100e) (ReplayFast.packedGroup 6 0x280c06b8862813b02bc0c982aa80eb1e8c043807517ea09ac74b8a1d07963454273809d0b4a18b40bf823b03722e2c1f285bd0412074405280ec84132e2c4f9862d0de246b433f85a5100217dc1e58267034205dc19c849b00fa341c32887c683a30684994826e8337087c7c3417f8da634542738bf518fa0f540dc8b8b0b7a20ac50180d714ee0de41c088150936087411085d2813b021c50e8d1509ce0f2c26a8d2b163606041d882ab015e203440887ef01fe034404e81c90ee60fc40678d330b6a13f423f8d2081fb0f7c473409d841a31f203ac1c100e901e606b849a80eb021c1de879b00c20afc03a8079168635e41d882ab09ce02bc40687ef01fe03440de8993013308ec1f482a308120d9c9644079877a0afc104804909aa23841b981bd08120f441f480fd03a20ec44c5833304c6201c406880b10862314427809d210e385402292ff013101d604383bd00c20afc3cd82af00ea2d0c6bc8c9b07620aac1f18807102606f47294075810e0abc1de8061057e082426a8373037a074403a86ef178a03f41d8898b04c6201c406880b108623144278079013b0d2c1138221045a027463d4079857e1354131833300f103f61048b01161e1004571407984120ec44c580fd10161b4c427878705c2099c10e876f11523f1203ac3bd057e0abc26a81bd03a20dcc10483e7033601d41138221045a01e426a81d100e60ec44c58263100e2034405881310862314427809d16d20f942de817f03590746142898b0666201c40688130fde040c2738213190e280c5cd407587b6135415f87750412091c024811702ea05a41078259044201d4199807996022b8c1f18a7680eb082426a8259045a0884113807500f21dcc19b81810762262c403880d101647544098843118a213c04e89ab135e321c6488b69192e163c27e83e50b7a06b428b814110d2034c3e4846f03a20e1415d8e1b0675027634d83e3050e0a241c080f905ce02743604259850a262c1998807101a3c243f7830b0206139c643419b86e60abc1ed83bd07ce06f426a82bf0eea08243b9819b065609641318b2d0c862c0459b8ae3167a356419b84e70b120f8c27e81830b7a29dc40b881b0ac2089446284810d810cde5968b011baa218c6ac425989aa0afc10482591f4e03d41998ff90c86174484b42599c6a01cc3ba825f04b241bc10e907b066205f2195c20900fa0f9c1b982af0092045c0b4820f06560ccc5808ae31ab20f8c53b882b102a08741bc8381109a0b82199c98b015e201c1098c8717d62e6a195cfad06661fac403898b165a3754195433391d60c2c6438b69192e320c27383e50b7a14c47ee879108ba1acc7ef430b91d6204c34d83e314062eb42da82cf8a621e42107c045245205920cdc3db0f2a01240cd820f050a098e4c5811d04c50a165968b0115c6375427383e31da103f64c580fd04c7201c6488ce51751093e1f18a02841f3c8c0b79061041e3e9c521853121320d0c28e845f21261afc848420f84ce00f419b909500321af435c808f212211a4849419b87b61dd40ba81691b9e3cbc59c81651e1a290c2988f790e461c9c70d833b07320b1c09d804b1c5609da0b2c259008a0b1c09d406180c2082208fd259099504362e1929880c3018477b40878f46021a070c18f241a1e1a043c08701c2070413540e1810e012407081c10ecd03860438773009207044f889f517ea0ae46238e9703be0ebc1e6862d235a13540c7866f1a5639840dc8b8b07ca03841428cd921f20af40b881770ec61d7c12790b120da43fc8838235046e04fc0a1811f0c92192c389912e81c306e45c583cd0b4a311c4f980e106d6043405280b1034234540b48b44821b0f94076c55f1a4103866238c7d046620ac6734087810e09ac3cd88490f3606f45d983e50abe1a2204ec6d31be5021e0768049010e1d9c0708049194e2c2c61a80ad037a0272070c0490f2a332c1e08209186a1b8458580ad09aa330c25f880d107a09443f780e1044e043408140e186d201243ca8ccb186a0f043708b0b076a02b426a8cc3097e203441e825306fa08c412888c50fde201c4098209001a1dd44e380e1027a2dec0658cbb1e06139c115821d0d823f143c783331fc9038602481bd06162dca043c79504120124043816503362c6c14282b9188e038466c81df057a083c69586f30b3a1e14337920d232e3ed408b80cb096214aa107c3b1023a042c25f419b84120f0426a819b15fa30e463182bd0696162c18f80fd101a1b4c44487870f1219bc2d0879f1155066e1e082090092077c1d7819b161e0af41a5820f078a16843c486d305c6212c40981bd198a2b8a107c34b057a0f0437b83af03be1c14128920d1076213c17183730da612cc7db419b875e08240ef83c109aa012405687050cde094441d883f109e47540cb8e290b020af41a587890da60b8a0b2c2091a7a01861b98060810f03b4104804907da098c04382b9188e03840cd81df076e16841b581f91f6a07240aa8d212162137c440800502ca12ac69987852202445c35c90b521fd021e1e084d5037a021c57e8c6316c60c7c40388131576145a043c3c1037a23841b483ed0412077c1678b29128a2b8c1f285bd0fa60f1443a82d1010e083c3b686330ca20ab459280d100fa13ac24d47d38b7a0f9410483c10dee00344a288e10eea01243828251241a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b86329929289e3067436686130c1e185412384f111560ae40f0c19d0c26183c30a86530bf21d843ae873703c245c4415821b1eca44ec370851c83c307840ef86770496233446186bd231623148bc48cda66e089c7af8f69118b107446680c29187230c8b58fcf043600f486191349187107443f88cb018609747eb48ab8572440487d86bd089a001479e887580ca4022278c2470d9a184c30a875d09e221d415c90fa90eb1444440910489e31d743b086130d9a21d4113861509e20c24440817511533d7c2888f6890eb21d4440c247057121d68ba851122d513c63ae87610c2a184c440828709c31e8c6684287833a1b34309860f0c2a194c3b0875d235a0fec1708193076e1e142cb828709c213c43dc887511030d5445448759976104c33b82b922f913c627887b9198513c61aa81df221e19dc3dc8d6c89c313843dc8c6289c313843dc8c5889c313841aa87b91869138620984e109e24662143c2871886151c6234287850e32bc6888b1709d3077c15f4287850e19dc6558d1503be13a42788004850f0a1c20985471a290a1e88d8547050d0676366860f0c2a194c3ae88751102342c5f691ad07f60b840c98787076e2c446548d03187a33fc08e81df016619dc83b819d1f79220643a860f0ca61d744408c050f0a165c3dc8c0091031d743b086530c2a183c309887511021ee41aa88ab05c2064c3c285971aaa3144454c1df115122ae3d18d6491031e8c44048a9a226144488448819aca0fec65c48758d9a194c3d787951a19218e1608de09093212488d82271efd21568d0877d233921367b685111eed1bde40483f88d9b1b343ae860f0dee193456d81c70f422b52366c1c70d99212e7b986af1ee920ee10d8f528d9b2134030875d0ec2194c30a860f0d9a1bdc42584eb00fa215441d84f91edd20ee329860f0dee1d744258061109a19342a3883b1b45215632685470a86368c6d585d10e5233441a58cfc909b1e84030484b8c9a071c6ae87a11ac921263be8f83223e089c8d0443f887e210c10d8e9490871df47a5443f8efa10fc7ac483f87c2035c2d8849a9077184c3ae883782ea14aa419c8331e8e3dcc10d8f56906720cc113822121e920ce887821d229120ae11391008fa71eb43ca8ad68f3f1eb403047998b3614923b3c77d0d5e3ddc7a58f9b04360a547ac4705a0ba107237bc1c70f5a1e54377c06115ad1ba67a38f7304363d5c372c43f0dc31ca496446cd838e1b343d6806114dd1b363ae860f038e193461186c18f4230aa34fd0f701851a262ca92a70b9d19361e087868c97164c8ed464984224b3c0d6464385820d8c1ad463f876206520c9c3cb0325182639d928a8ba70ed40cb45d186e23832161c127058516ae2d785b10b562ec22cfc5af0b62296a2c1c0d719e515f600c8011018915ce32285f68ab708ac10e915a8aaf0f1c3c6427183aa09c2283c587116512ce988825f097109c60ec8270890316142c18d1088df186c34944018cde02a2161c50705850f8e7b08221226d0f56309842e878b2c8468d80af15590e161e393410f190dee2f485f30d250b0e161928e86671864214432b86560ccc5ac835116a10da60328041011d0d0e1a1837906d2087c1158e7c86f30d0c11682231cf90da679f822521d90d0e1a183690436089c73e4369a28e08747b84343a21a43cc1108f4486730ce48999139045a3d3a19cc3391ec6088c7ae4339844a08848b74337815e2bda199c359069e2df2195cb53171a0d4c5bb430b863e0bce967829685cf006c008813a85c71ba431f42e18b3a156a15fc0b30cee36f438d42b3816619dc2be42b18ad62154006428d857a2f42143c1df19650a1630f8702825f167c09742818eb21d2c82442638d661abc82a4259a5aa07f430d8786845f05ec036421380260044075420f8d9a15fa106d07b2126087c8374209a042405c10f904483a3187c2fb41938d0a1bc43c34165831e48343c241558eaa43fa080c367081103fe2dc80db0d3d03b61d8858b11c9021e0c0818315c501d637d835a80c3012403a8ccd184a03b45db80611a7e0ea41eb83551bf60fe2030c1c100ea03b45db8049199a2d1c1d88061010e28746bd84e7055602bc40687ef1dde03fa043c07501da01246128061078203845a38bb702020554146808682ab01d45a3804900c20f046668c2518e2077c74284d50e0a36743378dbd097d021e0248ccd184a31c40ef83c101c23a145a380871b5e19340aa80cb23ea3ed20aac1df07820ec42d0878b0f1219bc3698251106e20ec41f88131066213c8ea822f05c6065c10082bb06f60af42ab8cf9035a0d9c09e925e810f01246668c2518e2077c1e08b4706e60a040434101809233346128c7103be2edc64f82b31d3a399417940ed8372012403a8ccd184a06f469f8355075203b40c38b471d2e1dd450e83cb1af6139c15580af101a1fc43f7887302060fe4039826b07a2235c26a815506d613dc0be916d02ca3f72076c1b9009201d46668c2518e2077c7428b47020236c40de8d3f05720d5413580ed11ae0dac15840ed968e3a140248ccd18e20ebc709857310e635ec41c884d0b4209443cc8608810f33346128c7103be038426a90f91b3a05dc08e906c80eb012403a80870ece1b943cd8ccb199228740de81c100922dcc65d83bd128603b463b817f87d20abc57840ed87ca) (ReplayFast.packedGroup 6 0x7440ea8ea91d5a089430d85731cf507463a281d105e20e8c2378779034e3bd2237c035099e12d432743a38d6a00d2178c1d1006a133c25a8ee50d263aa20e8c03501021de43bb81d503a20bc41968ecb1dd218f42fb861f1dda105443f921f02de05d40bd8e551c7a3afc16d92f4865b1aec01a42f1806a1aec6ed41d18d6200d208ac16f022900d601a81d10e8a0bc42ed86af1dd10bc601a86b903a10a563bb8775101107463a281d11dca14dc75441d18ef2069c36f85371d9e3bd431382951bbe00bc0e88ecf01020cb477c9329096e390439b82f0865b4a7c90086e883a314dc14a8ddf005e02043bc877703aa1efc1128e8f0c8a4b2400581d1061e0cb472c8ef9001e14c4304429588be0da201ac7790eea12d441087451dae20ac1d18ebb0e8a3b5c36e8edf0e9e11bc76385ff01021de431e88490d4a3a9412f82951bfe3a1c370803487471d1476b83a31d0e01c43568edd11ba3a921d1c6dd1dbe3b1c1d187451dae1ab441843a38e8a3b5c31581cf0bfe102c04087790af61ddc1d185710ad207545eb87dd0bee3b8471c863d0d8a43c43318edc8dbb1d1476b8ec70ef215ec3bb83a30ae215a43ba81d50c3e4ca42b98bd70bee38e431287e91dc23a1c75d82230e8e0bc2237cec70e8a3b5c25a8775106e37fc2378edb091a210c76f86dd182219d45e14849845a088c7528dd7210a3a1a237c7790eea11ba421cec7091a1df43698ec70ad21dd42bb85250a2235ba41bc7451dae037c35c8eda906347ec76e482b8d5a3b7236ec61f03f61b740208ebb045a375a349c7790eea186c13086929043299c76d464f8ef21dd45334035806a193a25bc61f096d202630f93290fd30be470287088fbb012c7dd47bf9d8608b46ef476784424b1a25bc7770eea4ca47028700896b15ec2b484b701be12d2256c5690aee12b213ac5b524950206221827506d202022ecc7451d5116d62bd8569034a07a425d427588aa1d143b38ecb0ae207542b487790af60e8c3108bd71de215cc74584432622492c02e82750b6a3bb213ac2cd05f209d22dac2cd0aee1b4c73882f704eb176475f40818ece374c22187451bb611446eb84f10c7a379409286210e8a376c1d0838f01024c342da82748ecf112c3a2844d1bb6110c1b4474583aa185434f4743899e191403887be8ae71de43bb85728e0b1ad475846e98e9e403a370d201087d1b7e3598eb08d9b1dd46b087951ac51a7e3bc87770fd1180e023825f24a517ee27886210ef215ec1d185710ad207545eb863d0bf63c1c356800e8bf713c431e86031dea3a4c2fd805908aa1f72301c62108221ab435a86031db64b1c8e4882f1c0e4a2401484550e89193e246903e8bb31d0c2ec46039d0e3a0c0408e8e8a6f1de43ba85368bb71de40d345b58ef21dd43568ddf0a6f0984766451d889e217a278c7790eee075431085f6882b180c28884830829130698884ef2649129e30e864a864f19dc33a8abe85db0bb4193443f8c56193a1cdc0dd15210b661e3859722d10a1e306870484bb14dc77d420788e612ea0f4c25f0249067612f88b4818718d403486531cdd01a6034819d0d9a184c30786150ca617942fc87610eba18d439b825d0186081c0f482d907360a1c351884a87371abc3518f4885b31abc3518f9a850f00ec28882d90d3e20c20f4c6350eba1d842fc85e50ca6185430986cd033a01a4307825d0e6e030c1038f6d1e823e0c16c8f5f03d22084253835f0f462f6c1fd8c2a83d322040f44207889a0a1c21f8207073510fe35786a323790a1e35786a32239081e39b802d05b207b4260881d10420c3c35588cb0dbe176c7a192c9050e4b8402c820704f60adc86542878d5e1a8c8ab40c3818611348ce911b23723d0c01690e109820c3c18992c922a9030e7b98f971e8e3dfc28882d90076030c87b81ec84bb1e540f0c7af17f501a60ce86130c1e185432987610eba078412e828710921134374843f10861ca410d80690efa1d9c4028f58850f194c143425d8eba1d8432986150c1e184c0f0819d10aa113412e82878c6a39ba12ece950dd10786143819d0d9a183c3b0825d0dc20784461807d1555078612e8287033a1b3430a81e1099e2aac03e84f11a7a06fc5c7851d0e5234dc6a285b507ca126c06c8d248a3b06fc5c78aab00fa336c7798d2483c31b840f0825d050e0674366860f0c2a2aac03e84eb1f12001410d86af1ea63e2c03892b289e3151c2a18d2f1a6e17443948cb50696336a1cdc6af0d46467a0f0c19d0c26183c3b0880904ba0a1c0ce86cd0c26183c30a87610eba13c40f08c4b073632d41a58cdb0e5234dc2a08d2f106e3cf416c8f6883c31854309819d0d9a0a1c12e84f103c2233465a834b19b61ca428e41e18c2618543ae8f3d11520782278c227089a43ea12ec28709e209743d18c7490134cdc43a88aa84bb2024143819d0c26183c30a876104e620ac431825d266d20ae41588aba2e21af48b64863850e1d84415c7a310c520263b0860f0d9a067414382b91156231414387610f461ee44158863119a33440df880907ae2ef2466c6150ec21d746e148098752070c1fc8809169923163d188cd10c70d541a78cd110c633f2455c7610c2a183c0ce828711561e8c6d188c5119b2b6c03e88c2918b0d542e88cd0918747ec42548ab8eba184c14388370f46368a415c06115a9)) (q (ReplayFast.packedGroup 6 0x42b437983f910e221cc40987f1115e0c7c50a4265803a00840df80eb02f617bc2f48017143a031433d833d0b461d0c277865904c90cf60bd85ef0bd219ec2d184ef0cb209944b78e4712ed09960eb81d5045d06b60e381bf002e0754010893512160ec40d6836b12e227441ee89e91a762ed440a89e70fe2287429680c51312135417081df015a09947da41ad921624d400b801d004203ac4f480d9035a287406389e7015e3e7a0d6c90b126a005c01080c5131202b47cf419185e606440e3895506aa252a0c8c1c7068e208417985970eea005c01181d5004206b40c890ad143a0f2c37980c724361fcc09d866f001a25c41a48801067a0de4057874686f3075c0ed89d314220cec09e872e867b37b416b8df0832306b40e381d703b20cf41bc85bd07ca1fe449a898913a20ec40568191100e204c475872f0a2e093c18b80d10d2e26923fcc37907520d244c38933015a06444038813074627520c8c347002e1fec0c8811701710de64fe834913c50cf600b81ad038e0d1c0eb81db06760cf40b4816f0172005c01080c5068e075c0ea82b910561fe41bc874312f220c608e8fa49057165c2f985ef0bd20074010865923c21e14075868f09de168a0d6c1c7068e075c00b81db1216248c1a483d70b7a242419d813d02d206b405c880090430bcc1c384d507a2071c410890b0a5a38cc4f4482185e60e1c26a83d110021e8c49188af1431200640a87f10a5a200418f874690031e8c51347fb8a5a0d24499831f13ad14b649a831f13d914ae0ae852c85e70bcc4e181c31262071c0df89bd12a2241c1eb852b0ff6201a295c907097e382c29542f390020d1c0eb801703b6135499a80b9070e0e9c1e58931022e26140df816912a2241c084833b015a27144dd82f303212026236930a900320040df89509003071c0e189bd1262241c1eb83ad1002261450e8e2f137d14ae4c28a1d137d02e62cb82e10de614ac3b78529017242fa400c1bf12a2241c1eb84c310e21fee40988af13811fe60eb81d5068624aa3f4c1db03aa277492b89ba8f7f06143ba83cd0fe51d564cb89850dae26623a8c93d01b2249a3a3c7a312911d161c3833a8e8725ac056892a8e23159c336431186920c42382c4d31dfd1c061d4835507f11ba631b88c8864f02c40578afe85470c9c53c867314fd00ce154803305451b8600c8011018d0d360a2834d0e220f748f146df8982492c2e846dd826a192a265c4cb055513662d984d909991b362d885828d6b02b4674933a8213165c2df85cf05c21bcc3258b79009a04220f0c1e10f2a1e8c5fc41e183c230aa358c31706264502352d0d7062a42e2349c06112311476046808b0049099613283c1057110fe2ff8059044a14740bc843e86bb025c022835c8cc70f2c4008193243619fc2fb464f80d610ea17bc6650c7a17da014c05500520bda04dc667013611e2313c43d0bd611e230dd00900224be2304c0351cf6399c10e8dcc8c070e641c5830280d3197431a80690cb109460ef82508bf70d8c95e45df8dea4cba2ecc8df0bb2086c43d45d9a266087c8b742b3876a0aca2dacdbb035d15ee1e5921a80f30f8403c4577806a177a2b4c8730985124e269849283430f340d045378b421ef2183c3c7060d13c62ce85268997132c446880689831bec3fc44b7902211fa25ac2af23f112b6384876e88df165c231c5bf0b9d0a1e01d8286889316843c443a381b2145a1adc03d14b90cb62f185eb0d1d0bde07a807e852b149c806852883a34614114916c8107165c4284081809e00d4224932a806b020404180350e8a3b5a01ac081010600d427881d10c7a3b720e8c08301023a940418081006a06943568eda810300d402e86210eee1dd40e8932905f2020439b8701065a0a5417b432d806a0744040805d05f2118c17b4081806a115c04042f198521e5c6134081865a074401a805d01021dd498886fb05e10cb601a805d03a20be4994808109821bec196845724950cb627782950d9a0bde3ac87551d7d0bc66ad8d630f2e35820e8c03503a218843ee85690aee14a413a41d1806a074413ac4572621074601a805d071e0e741ad4083806a074404184cf05e21c1422d827485e300d431e84f083a3020c35e803503a2119c17841d1899e00d402e931104ea074409a838f073a0c1c37d865d1d51074601a93112496020c31085770ff60742041c6bd006a020c3a282f18bb20694772408385e2133c01a808305ed0bc617885d905e20bde01a84f10c7a1c12178c6bd006a18840ea81a51bbe3b0c3a285731dca08b42fd40838b6a020c9924295895a19720e8c7dd1ce1020e01a8621009e15a42bb9004806b020c3a281d100e61d0c01a408385e21d1401a80830d763aa2041c2f10e8a074401a84cf096a020417b8ecb1d1600bc302848300b240fc44187df065a020c1108ebf052a3bb43ba877d157d0cb63a281d1006a133c25a80f901f6387c3018e0285ef0cb4178c74503a200d426784b501021de43bb81d505e211bc7678ee5005e1214703804707463bd431e85f70c3e3be425b8e8f0c56089402c8ead0c06097c71181f701f2020c3ec9289242e22e487887511c820bdc76144b788de0e8c77a807111ba3ab21d1c46f0e8a0e8c77242f183a201cc3a28035099e11ac3a281d1006a133c25a808117fa0bc43498ee5044a4a6c74742f18e8a) (ReplayFast.packedGroup 6 0x43aa011c00707d2007401083eb01d2060c1f383d1004603340e381c105aa021c146824f123a1e7448c428d857a1dcc40a8bd106990336011800707d2007401083eb01d20f9c00b81c1018a0b54066898712120a3449942d5802e00840628985120e24c4146c0d7155d03363b98183000e0f4415e80cd102a093c48f890317ce0cf448b40cd800e0f9c1e880cd17a22f9c19d4023800e0fa401080170046260c4d989a1120a0a345f381c1135204ec49780c5015a20c2146c3e913621e740e389ac819b27844cc828d1395021e4ee879d13b5020e00383e907ce0fac1e880870106266451f89cb12c627844d982330ee60ebc0c182bd0f8a2054127891e8107020c00383e907ce0f443b880cd03060b544e6899d13c626dc1d98233057a1f1440a86cd12450b563cb8082819b020c00383eb0f2e259a041c087010602e400383e907ce0fac1e88995146e257c4ed89ad138e28d411982bd0766060c3b9814b100e03340e08944819b1fd448c4087810602e4369800707d20f9c1f583d1070e2f9c3c4862d0b4203344ca8a3713b626b44e38945010e287c5058773057a08cc1d7880f1201033636980830c5a005c0108007070e1e242d080cd00462f9c09d83e907ce0fac1e8833b05aa27344f18967136e28444a48a27075e0af40c18233120202cc08e88071bde052a16ac023002e04ec2d782d512a226844df8551120d0b563b983af05aa25644ad8953129e249c48082bd046639d216ac3af0ee6060c16a89411352275c50482330e150b560c183af0ee607541bc89a313a624cc11989010166047440382d51f450de619e892f134e04740598fa4867b0af40c183af0ee608cc5e8814b102a201c127831f11f10cee00383e907d626744c2894d13062644496831f100e204c127890281071b4c19d8083067a26741a6c9970f3a265219ec33b000e0f9c1f483eb07a20cf44e48a3b12c227744d8877303060af45e88815049e247219ec6d301060e1c19e87890b3a1e744e686d9144d0cf636989c70db2214c50f433b8da6001c1f483e707d60f443aa84c3067a0dec1bc8a3f1472272c4b189e113661dcc15e818317a2215c3ce834d0676119c5164379867a0f9c1f583bf0dae0de21dfc4010806130c2fa85ef0e621b4c00e802314760efc19d846702ce28ac0a2871721ad119e2cd8397072a13fc5bc85bf05250cf62fa83e70bde1cc42338675001e0cf43ca8a3a88cf28fc3cd8a388807277436b89ba8803258436b8950867b1b5c4e6870f1375001e0e3833d000e0efc5198793146d001e003833d038e1dd451f8a390f3a28d21dfc7a90f2e28ea1bcc79313990cf619e80070eea02e42008007067a02e43ba8379147e1e8451a4379800e0cf405c837903aa1e544e681df1ccd0de63ba897f13020d863cb897a867b001c1c78c4e830b1e4c4be4007802e076400e81db004206141e087bf074a02a4003866f0f1603320c2c33d03b200740ed840303090cf619e836113320eec1df899701720de21dfc9990f52071c4ca43618be60cf41b081d703aa143c2ec83bf0cde22ec346846708d212e433a867714191a3600b801d011d06161d281851176001a287c3bf07760d8445d868d0172143a346c5e90bea0754381868d0cde075476a877d0e9a28e2346cfd7049644122f9c361067a0eec36a868d0be6071c28745f38776100c36a868d077e005c01085f28d1b17a42fa870303ae07544b587550d191b5620183bb017210041dd80b9077e005c010850f0be717cc06286d48be7075c0ea824b0be51b560eb81d50d2f3f0c785821d1f69143e1df892b12fe25ec2c888ff2672201c40981bd129616c42c18b5712d90cf60ec81db067a0e92261c4c31472272c36c8a228987143c4e186d513910d8605487f306c2130a346d105227e08747b445f39e7a43e411090ea8a5b43e47ae821d2265143e36b86db1441130e1dd84c3123e071c48c87a91239130e48f80b90f5a24621b0c0a906c21fca200c99906f31eb44ca43618be617a434683bf002e008406281d703aa3f54880913b080645c410d8742867b005c00e8021030a0314003427183b2076c1de827108020e9219dca33138e1b5c51a42f387d60f043f942658b7e164c27f91db0ebe14f205cc1c7017206b60d689f90f4628fa0d6c7af0f2a27f20d4c0d91c3902e60e180b88323060c2dd880881d713bc2e740b9837e02e40e389550f46259a05cc1bf03220bcc0d680b901d5058e00b8021018a28740d440eb8f46248a05cc01d004206fc07582f30322058c0d683d7002e099450e80c501720cf449e892d06c222ba05cc5ef03ae005c2fa81db09aa02e443c838702d20cec0848734867b005c011813b067a036450a898d023a02b47d3433d9f3e3fe4056811d1321099600e8021037e03ac179819102c606b41eb80170046099409d833d0a5a24e219ec3d70752060c34b8589067a24f43a885bb115e11b470b850f1ff10cf61eb83a906f20cf45da84c313191a5e4a08bb5142914b61d486f7141109962f985e909aa0b841e5868e82c70dac0d683d70752165c0df801d004203ac13288f91212244c2968789215a0e1c1fc8871102619ec7fa8163120914b636986f30622245a132c36b035a0f5c1d482650a5a24cc49e88db1a7514b61eb83a907f20de61eb887110e6204c3f888af1c16281219ec3d70752))) (q (q (ReplayFast.packedGroup 6 0x1ecc51e430786ca0c1a28bc06112351246205840d015e163c24844c7838e131c28b89fe86ff103c20685bd01b216ec1bf86d68a2f071c263890d13d61ac4449881b0746145a3a6c31d18391d1e23981628e8706f44b4473b8b7e4a6237fc6ff0ff9131e0df84c70f462492263c4c70e761e8c381473b89d6137c5004735887210ec2f1801108591c2e21684668e0725a450d83d70b791bde320830c8dc710ac21486a580224ab22dec0d90b79131e0df84c70d4a1e8c4b446d98b2e173a352c1c70d491ac62dc840d0d322362352c4c70a2f06fc4ab44c78a2e131c38145bd881a16ec92d81ae898f145c50d83d70a2e24942dd84c68a2f1b642de840d0d4a133c2778a071222036428b46a58db216f41f2877303061c2c37b86b1140e22bc40a86a50386162c49d46b18dee1c2c35885bd0ee6060c207840d143a1cd4371898f0b16449c25f47358e1616f41f284c7881a036445788172426137c26346f78d621bdc50e85970b9e16fc2b7856d0386071c39a87a313dd1cd620f8ee71ffe05d4387c57d26791bde36c870b0b7a0f942068a0701b222bc40b92130dee131a385c1c70f46243236cc6d90b7a1dcc0c1840d122a1a6426984c5111e1a942c781c311f51b8e0e1893e8db311ec2de840d0dee1b8c36c8517898e224c40d85168dc7036436cc7a30db11ac637187af0d621c0e0e389fe8d630f942de87710306103c20681c713d61ac4486859120e622ba37bc6f709a6137c48846f7940e139c48a46e3942e060c207840d0b761b8c520877307ca070c0e385cb1242251c4fd88af075a20545da87f110ce283c2c5850f14491b8e0e181c71242251c4fd83d7075a2ed450780eb8b2a03aa36dc3ad17691b660e389ea8daf1f9443546b18386071c49b46798cf21ac43d887b70f4a36ca358c6790d6235043ce8d448dab03940db46d180922b52358c7970f52350a0c2c0af030a160a183c2c1060d1a96206840f10cd1a7e33e81628d272c7c3ca8b208d1b16bc2d88baa8beb17d46af87ad1ac9198e02e86fb262117de11d82ac8beb1e843ca8d5c806318d401880c31d5d174616f85d08be71b1439d92b48ba31b8c0f64007800e17421aec00706b91476003851c85ef001c17b45ef800e198a202c0070d3d0e160038384841f001c107412b800e04aa171c00705c50536003814c85a3001c16840e5800e03921bdc00706f50f6e00383da8537001c3e7415f800e057a0ecc007252d06b6003882482c7001c2fb4025800e009200ec05f2571005e027831a800f001c00e81ac800f06b400b8163000d005e0d68017121506b60d681c70809075628a8037053502e62df8440800f02e40ec81d524ca001a1a6d323069a459410e8f8e869b08ac10f8f5685e70f1c38340218752008205cc34d0172071c34940b981720bca202c2f30d250d3605c81ac85e71eb43d08a3e803b005c00e40b9802e23fc20282f3069a02e42f7434d802e23fc202834d05e71dd41794405880a0f2c15c45ef802e24743da890a8bd30fc408c434d802e0d3448c45d187820b422cdc5a10f1915ce03180410c3e15da163c2c725ed154631087dc8a57115c186429b820e0a6a19fc72305920cfa287c56f0ada3ffc7258ee68987163423685608983041c18b814883a30744002437989ba0de220ac4450829118e2c9846289670dac295449f877a2572233c59316f1026e24f809a83af075c2b942698d0209a2201c45f117d100601a8dc087d700d473343db87da1f9a1dfc26109650dee1b28e2680eb0dc403a436186d6243a19ec7a1183509c63d08c2884070b2436841db8ba2049426041198eea2cca010c3d7174e0a5a00ec7b90f6a246405c891c802f076c3ba8017003a00841e582030f7e1fcc0c38e4304e20cf41578a1d056204642768975129624ac127c0af0341080e1b083ff049e058e0e081628043005c0108203018a1efc1bd83ff000d0ece0bb852686f3036c283420383b6080c1bc437b83b60de61a6806084071dd41e08203049e0ffc19e87bf0fe60ac44a5892b12d6161c27688b301b225da1b0c33d069b1ee43d089fc867b076c349433b8b621542181c3b105550bce1ff82b10fe5076e0ed80b9038e27dc3cd89fc83b702e40ed42d589ce0a367108e0a845f08bc2ec40b985b202e2127c1d903aa0f0413780068407061c3ba82f283b71e8c3da8a3a83431b340c2c0d71b7503a61b583da819b4bac2e74083843e3712011c5a50341001e0038023019a0e1c0ed81d506de0c1418181690dea020c0eb80870eba17644c0897f038e0d82066c0830046001c1f383870bde17d40ed81d50e6203341b68169060503360eb836d010f021c06686a52191033618e86b12265021e8bb86b121ad020e011800707ce278c166838701061cdc1b787e913c21e5c0e389da81070f9c4f1879b13b9008e00383e70bd217d40ea808300461dec0668703010e261c4dd896f03be4412043c00707d203a44e68087133903a62f485f500461dec0668703000e0f9c2f7873101060fa40ea80e9130626844d8896d03be1c3c89840e98bd217d43bd8703030a075c101913e819b008c05c87950f5a28da011c00707d6008c1f4894f129a254411983af07ce254c1e882bd12ce1dcc47e81c70382257c4938181101e4cea011c00707d20f9c01189cd133a278c043c9b71302075c0ea820303be) (ReplayFast.packedGroup 6 0x451241dc2271075235e2e287e98a8e17d2256c0e9100a13b420386c11106171445d876f11da12b412b825f0c3e1c240b787e90586151c28e85f491ab2354288851302ea429246ad1b302ea145484d48cd844223342888fcb01ea40b2466d02301ea3f1a426c84d119a144482480f51fc523367ed80f520812316462907a9187230c83748cb8e4a030c32c48c58a26450a290c8c5044608a487781750a4241aa462c175118a086c9339152918b49c488c48c38a26442245fc21f2352466c1418513112922ee00288bb0452086c8ad48bba34a087c8a244ad8ede0ef43608343064600d412b861f07fe12b445ac2ef074922c6740826905c51b063d686c08e2306f4240468583261db447687250b8e1a142f7823f0e21214e3fc8852896b0abc11d83bd1f3212d2455d1fd05ed22a62b1856f0979179e2f385ed0cb114862ff85209137036464644ad91da12b244acc930f2e3252449c7ad19f9220e3d687a11b45220630f85c690f7070424048758f422eaa435c7a116b51b262e3876c8a471b242914869880e1202431c0d9191d217e3d08cc690af036c06b8ba0909711542258f7a890312043dc87b18f422ab2240c481143a16b63dc885689031ee442a87b909021f0442b44818f7221543dc88570902145e0f986f510961c9428b448189da1ee424087b10f42349c68d83c5106e16b42368807101a223444488a70d5e13123d8c7b910ae16942f787a11a6210cc3d848578f421eb46a248558f421ecc6a14853878647ba411c5651045214640082550a7a0a2c21a84330f861fe406084231bf111de23b8ce090971a141fd484980de4a62421c3d907a62dfa17cc2f90fc10e162d083848b87170c0d647cf8e4a1f3a41bcd31196e0c7c5904831999e368418f8b4a90570b9c0be48259a062c4418f8ca88bd308ec2f448219a2e02bc58e481b863e2a3a378c7a115990c461888a9a85170624145451987961bc428c47c38f8602f401244db89b6138c55c48099fd23e3407a905289674a6c25948018aca4ada3fdc66d02c51fe6343868102c51f0e3e180248fe71cb4395914e8fd3028c12a84770b8d1f9e328865302c5137626e84e51ad51b561f886d48fcb141429e47dd8e421a12334c66904d11f3e27f82e30b8e109c3cc47c3a406401a2fdc15d0bf51ec62a38d0c8eab056c3aa477d89ba13946b4475582a200923a8c7ad0f662ee22d5c7a10f5a2ef21f3c7a10f5a2b6a080c3e7020112463ee85ab081a16f450e87c903ca124424f83670ea21d543e187b30f6235d40578e468ea31ecc59f45ab8b7a07941e0817f092310343e485bd0fba1e942d58491143a17143be87cf030a1d423eec1bd03c91f3e3d08d768f9307040f247c38f6633c23dfc7b318d11ec63d98d888eab1ecc5d747518f4232622f0c2e110f219f414d41e58f6207942de87c30bc228743a8840d0eaa1efc05687a31b16157c5d847c5815a157a3dfc7a318d517860df85e08f6334e43e18b1903ca17842de840d143a31140568d1f037e2e241f2855e83cb07943d887a30f6a36a20f2c5bd0bc21ec420687c30f7e07940df875083cb0b640f287a31682362c5da81bf17611f0e0e185e08f830f2c26a47b1881a344c3d88b891a3e34e408fc0d90b760e8c34c811e8f63103468985e10b7a06ec58c8d391a3e1ec43cd8d348f63163c057859705b232c4181880d1112229c337867724360f2c62245e18eba1ec20f2c3ad07522c220f1c1e303ca17823dfc7a31aed1e36058867704a51a16342867f02c51d763dc87a11a7116f63c681c70b7a1d7469b47bb8762065a127c4e5049d1e362de8da50f4236aa2dec78d038e16f2018c7690ede00c403445bd8f5e16f23dbc35b24591ec6030840c8f530abc1b68d468bc31ac42f047a58f422d023c9d2cf26751e363cf840c8efb13b471f476b8f42307a3aec7a31b551d563d18b408ea30f641eb8bb086cb0d943e1474386ca1eea2f0c3650bc11c0e1b288b08d630d943e4466786ca1f02265c5bb01b2132a2dec7951a7116be32088d48ac3103c68f44c78f4231aa248c7a11761103e2dd840e881b2b4420687a3154910360e3840d15a1103e34e80dd1fea4964382440d8f422b3a205c3710ed50dfe30e842886cb1c0c1bf8365098d0dfe333840b0ac229043b8837f098e161c0c0840f081a0dcc49285af133e1fd424888068b5f0dfc26385870302103c20681bd093e25a435889b88ac3102c263866706fe103c2068797268e158440a881106e616f499d899b037a127c4b286cd136912463a188688817199c1bf84c70b0e0f045f38751101a202c4088889112a15845148491142616843de8789139e1b4c205449186fe131c2718491124915861bf84c70b0e0604207840d0ee616bc2b047518cce2f9c26387510f4228a23a8c66706fe131c18f8703139e0fec1b787bd0dea1684509871b133e064c33f853f0ed2171c51847438b621d0a381c7a1098d199e33384c70f4227fa164c2c911ed199e3dc84c68b8f1c9439081628b87199c90d45198d0a1e32205c37f0816103c08e85188a2f0dc43b4437f86fe131a0afc5c302be06da11ec23f047a226a1bfc5c70e06145c381893f0b9206f4494818306fe23ea381c7a1038206e44ff89251436137438146d78c2e1c1a358c5b120e61b3228bc7b9126d131e26385168b7b24843cb892486cb)) (q (ReplayFast.packedGroup 6 0x34da293c7a10f5a365a290c81911ea03f2248c37705550906120849087570eac1d48c3689e329d438d8a46860f1bd418344dd87b20f5c5ce41518f72054226dc7ad1a31130e0ef8a72877f077c1f7425784ae0efa25ac7a10f723132256c7a111250e662e287a107310ef63d083bc85871e84161449b8f422a02248c3ed21a912063d08cdc88ef1ee43d08b9088d31ee442a444f8f422d3212bc79d04ad10fe145802487ff1e843d68ca487c71ecc3d08ca2877b1ecc63943998f3e31d21c9c2b316cd0c9e3d98b4a85e31ecc67d42ef8f66333a164c7ad1b010b0e3d987ad1b650ac65728ba316ca0de452c4289911a11b4262427d84fa11e2140c327149a02cc540427d8cd60e92094c1d1025109663b884c2849313b426d420986e2177a101c3d71085080600a849083ff1c8c16441f5876a1ad20f9c40f1a4505b63d08b2082bf1e8469841518f66345a099c7a11a3504ae542869b1591019e0f986f902c5012e0958022808f07fc02580470045018e227843e802b120400a81bd0f52019c0314129951a296c06e8ac8820304045464079951203745624015890206f400a807881331e8404c410195923fd452d407980f228741f340998f662b6203cc08b0f4201e2045c7a1151901e65648a5b081e2b0200ac481002a018c38887a900cf01ac109851f0969018e15783bd013100561f1806700e6018c50e801501161202033c06300f2019c50e801509020ef413e816d037a04043a8880501ae092410c86150866195a03cc063143a0054240807900e6022e0de816d0ea213b441f407980ce018c50e80150902171413e816d09da13e481a82030b46035c1fe80c1017a057c3a8406780c6287400a816d09da019c0398711107e1d42033c01500c62874240816d04fa019c38880ef0ea2035c3668817108e101c04581c100f1022e0b6820105121ecc34e839880f328740b686cd102a1fc41f085b109da035c2da80a5093601e40be843502a2022c09481330f85054616181310f85022e50e808a80f3056c0a881690f863bac009842305de0e4c0f88695119a2132033c48100c6287400a85c50cba13e4276827d02da06f407787510b62035c0d08079209e0294039822d080e019a045c6950502022a031c015090206f4031820901de171427b81f484af1e845dd41f5881240d20b6c7b305e1018e24081bd01de13b42e284f7002a0ffc20381c104ae05b40b98409056207d48218005043608a4812904f00c638b212bc0ef09da171427b816d02e60ac40fa800508123c6c113904283eb1dd41de826104ae09649798787074a07d40f886fc88cb215c64580d916d510263d081d0877f1ecc5dd4287891a0a1a12cc77504c2095c1df825887c712040de80ee877f22d43c343999b2a1e5c6c9423f847e2e7a138d0371ec603d47e940d381aa034c35841738f6609c20b6c7510f661eb45a48ca1049e35f2028c17302da0142177c7b305dd0e4e0b4816f00a301443aa42f18f5a3282177c7ad1b3d09f63d982f0815302a45e0866f04f90b1e06d8b5484ff13fc27842778c1e09fa104c4dd0f3a1df204fc09f2665080e8b682770406461431c865b0c2a00141138f60840708b47b040e98a0a03a20bfd29b108a0d020b0c161058d03a6395820281171e84418401589020ef40bf8481011600541de80e908120e4c35486850c6e064c2f7856704121b9c3c087fa85db2c9c2a38b3a85c7035c44d41d183a2035c43141d1974a036c5b7408b89020ef400a88350b8a03a420483910d52022c03a81d1100a1b041718651116213b427b816b04ed0b8e3b783390bb2023496a41d189020ef400a80e908120e442e2808b00ea20d427c84ed100a1b0413b92930ede4b642ec408b890200541de887b01d21aa42048397072a0e4441a82e3100a1b04045826903a21184276845d04ed074610685d88117171427684f70b4e09dc0b78175011a022c97b802508c21db40e8847704190b8e2e287e9110509de1f1916c831b17142fa40e986e6120200ac481077a005435484070d0a03a432885ef031a08263c387dd0ed106362b386e70f0221f43f340e98d521a140c99306802b12042e286a90412005427b84f904d222c43e7865106e61db200ac4810d82082438880ef0d520ef41ff840701d2201400a82690f9e1db43b4863705c5005627f84ed04ee05ac2e4803504c2095c12f86151bd60e9400a8651031a17c433682ed0ace14a40be844702a24bba0c6c5c705c61da200ac8cb0dbe1da40c6801525dd09de27f88bb0ede098412b820d26521bec336805d0ace149a104c6a90b8a0bbc13483bf09f221a4104845d041b1db4440876e8413120438885c501d2201443483bf09f2110c26786c10d520bbc0778737077a14bc256807308d211940b78175011a022c3b688ed0f861c943fc92f7073209dc05281030fd6204c3298521041a082446188bf1189194e44a86cd10e912b627c845d06850efe24086c10d520bbc134871101de101c256803504c2095c12f83bf200e12e46fb8421084601742e3875503e62142256c0e9100a12b40b585c98b9220ec00244ad81d2201427688ba85df1c440778481077a171444184f709da1b041ff840701d2201425688d70ca62364002825704be118401a8deb074a0bbc3b487210a760bb40be42ef8d960bbc38448d988c220ee41d8f6f043a) (q (ReplayFast.packedGroup 6 0x113c1818807102611fc1de8201093e0d9c0de82f1052e095a0e8c78b143a19bc1de80ad0cb64cea0a9c101014a054c1938be7037a065c0e887a116062b9c597833b0a7e080457f41d182a61e84052832717ce065c1b982ed0a7e168c3d241978f422cea0a9c101014a0fd40cb8be7037a054c0e883c70f420f8c3a28b6687c70c7c40388130d9a1d1461743c78d1a0f8c1598303100e204c2c1887485671e846b841d183a21e841e382b31739074699d880710261b343d084090b0e07444594153814a065c5f3837307822874003878b076e19f40a984ad0a7e131c2e382c8895b1e846334153814a0f043c5866f032e2f9c1b9810102a60f8c29f85470f4232142d18c9887c71e8464a4197820202941e083e3032e113c181880710261b3424dc1bd04ad065e3c58a1d0cde054c1de41018382029404c8be70de206f42cf837307820b342d38101093e126c07084ad0a92032c05985c5049213dc6fe8005032e077c53544ad813202945f386f106e6001c29f840d07ff1c94164c6370ed904062d380a5013206f45f386f1063e201c40987a1020102960e08379037a02920c6c4ad1a76149a052c3e705860dcc052849f073216ac2fd8526814b16ac2d8858707ce0b0c1ff8583102a1fc4181863f26761eec18f82c9022e0e6405288830402150c0c6841f1dce138c28086810ff21f9c3e34337866e30fa1d4cd3b1c023372112c5311e5242dc11290ae86930d241d446f98b0e2bb499c45f186064cec2f846c986d60a6c3b644d19502134452641f383e62a2a2c2c5850162229c44381a88bf703643a845f1863e31521d4c3a91ced0bc63d082f08bd31e8466045df8f422bd223fc3b1016619dc3604197876a16140598197101a2224408818108fd14362c287a10cee124c693447f8a1a11fa085c10b0c7d17463d687a119a1057e29f815e88d311a436745a1863e35c2286c50d11450f1e1e38b6e824f0d8c09344698b4211a21f0c6f908d10616273818484d711a413542cb87ae0f820c3c1870bd102fe16680be8227044c16545c38ace170a2e4c0370ba1134656084d11591168e1e08007076e1e2c33e86510d91166e0bb80228ac34b2403645179ad603645604233a67208ca1f0c3e507c23202278c7a116e90f661ec8ba4821f04ec0c4810e89c737e491c44db85022b021e3c1bd19010e4e34c812a870b1e4c604430786e20f1c3ba8127060d0ac639485fa824f0b040ac81270483062c120427985fe09e2119c4f1153d06862f185e5070902fe100808b0e4602fc0d08233056207042d884e307262bec0c2840c87270cec20642b18e46022c05f81a1046616f40e082b11656315c2ef83fb0cde054c20642b18f920eec29b878b0cde0ac420681530f7d0ac657d839b166108ce1dd87c9081a16f4570820116c20acc0a98c031731068605f823301160ac400a81c10f42138c1c9828103410e4e3d08a8105662932158c233017e022c39185ab0382095c28b87a107262b9a119c2b1017e08cc04542c98f420b22227c7a10f6635fa119c015046615240e084db089d15263d08ac089b716c42c188150fe24cec3d08c5a889f1e845974233802a16c40e0823307ce160c1cc88150fe24cec1bcc7ad089d08ce1dd86fd0e2214dc3c582330df60c9a158c0bf01161c8c12b801509b600540e0853705621e5c5b38ae714b60de45d244db94a62d7c0e08adf06f22e5a104c7a116cd07ce06e80d7158d05466c385491b29025e04b8024817f022c39181510f7202fc2d18b890a6e15842f840bf8f5a1ee405f847703e6136c2078d2483e71e843dc86f50a2e18b4626813305662c8205fc7b90a6e492400a85c503e60f1c37a859b0392082405f929083e71d1c3d6839b1895054604587230b8a19e43dc87b3171a17240f981508b932874624839b1a45022e04587a118f1022e1f187230efa17243d0808b194a2f9c28b8c950a7e32622e4c77b07fd102627185c881171e0404584ed0812161c3d088b3185d1e060e087a116051df63d687230b8a07241f18e4f0f7231fa391c7230f7206f43d08c808e471c8c3dc81bd0d9f1e8465b42cb8d9e0b2a177c7a105dd1d563d08b0c8ea313b428347478f5a34922d0c5ad0b421be2391c7b90e4606f442a4723837a1ee439187a1155a16b445283fb1a6219bc0a98c4d0e8b14fc1004723837a06e40b6471781fa336a388c5a10f7a026237eca1d0a6e0ef237dc66f03e901d61e180748df31ef42d646438d3a365a0a9c23303e901d61b886fb00ea190c3b78769058a054a36fc3d70cad1b2e11290128d8309445f081968d6b12e45e584270e8d0e261c4910a8d631ac435a8223045a3d5a35ad16504423e3a305c6b51096182a35ac44508a2114c7be46b1a34e3dcc11291488d37013421643b382ee23a41d9468587121d12190c3e5028a1c5c19080fc8bc31d0488345a586d60edc2f043858d060e121a2c8cf0689011e1e685a5238e011a336c46d0cd5195e1d68656824f049c098802483e307c4012466b8b664c8232dcbe104a114a62c985288a43148414b43f9869e0fe22b4c25106aa20e42b445f58bea10e232bc31f06aa4bea329c58f0cee02cc38d886d0925182e8d7844d1f0d17d6327863d25360a9a2f8c7b91a25136e3dc84da8bbf1ecc6ba45d18c1617422e4c4ed1505169e3d08a4c864f1e8419345a38f5a) (ReplayFast.packedGroup 6 0xafc05f81b905862f9c00383b70cfa112412885ed07b61b4c08e831f0576297a098c1c103e208240ed82d106960d4c11781b90a6e0b0c32981d0825b0664203804b055e08240ed812d045e077c88781d1030e1e6c34c81b922224944319863b0ed904b6203804b025a0c240ee86f5064904b60ee818f026a04c409683bb080e0abc3c3825103e208243c4844922c20b0c06580b31fc614447ed418f825a07c409a82510b160eec157804b080e0664151811703b6003410483e904f208c41478243031e02cc16183051dc614dc192c325030d0c160ba883285470e743ba87791d863b8c18242538f2a065a0ccc2af041219bc1518675032e0f043c54127824e49f20c7c3b50332094a025c0a5055e012c0c7920d0c9a0772025c04b009207763e98196809701240ee83bb00960abc10480bf8f1646b416182bf03e1012e024818700961e5405f404b8092061c15782092522004400980df03ba012c0f882bf058614dc192c79b03710276273809c860f0df45e342f1850202b459742a385461984161867704110bbe3b09276858b0b141b88dbe842b191410a42ed8eb60052143c24b050d0b8e225886f24160b0200ac0150e650b4600a8a988593005454342c3802a2af2160c0150a990ace00a854e856300542a9429b802a1552135c01519bd095e00a8cf484a30054565424f802a2ea2126c0151a55092600a8bb28483005452a4233802a341a117c0151525082600a8a7a8403005463641f5802a2bf20f9c015164907c600a8a4a83b7005453741d1802a2b0a0dcc01515a5065e00a8ad48323005464d418d802a36320c3c01515ad061600a8d5e82e700546ad416d802a2ac20afc7af17ed05663d18d0281b71ebc3da8b4881a3036c3d380d082a70c9429e41518f2a2e3a0a6c7770ef2058a09bc5970bdd04ce379882705c1039621c8efb0591038600a8aa70f462b5a051c1c30145036e06d87af0f2a350a06dcdb30f463502067c7a7019d03463cd87b51a89033e3da8bf88147070406787a30145033e00a86ee8193137c05886770b12124c0c8888b070621043c640bf802a1b42024c01500910216221808480c300540308a86814b005403040a3802a0184553409989862a02045c31f1a21011e1e183630482049c160927d02b207c2011ca5900462db2019c2e303e5008e06d80d7174500562e28023002a16b413580331c9e1ee436740338f72008c023801508ee1c8c1f885ad0eea171413586cf07c21bd41fd85630ace0dc40458193030e08ec0738137058a1b540728033029a099c051408b802a05b401184690266022c0578587096a08cc40688890a19022e00a87b0808f1ee401180150d9e171413585ad1c9e4a0200ac015008e022c0de88a5013208043d0853f1755026600a8047013214dc04581bd07ea1e845ce920516ce194c5d240998936022e00a8047013214dc1248015008e02641fd8537014a022c3d4836f060e393c065866f0f4202fc57f8b2f0b0a2cd205fc0bf015e171427b8fdd019230ec7238c5e819302bc99d8653057e203460b8227086102fe62d85170a0d022e00a804701320294011808b017e14dc72788a50a7e1e8459d824f1ae102960238099014a005472787a90a6e0fec33787a109a1029600a8047017e22943d0853f159902662d88047002a008c04c81c106da0c9c05283bd0dfa127c22781850115029604c84ed01320704193850701b2011c00a88a50f42054200ac015037a16aa00ac047014a0b0c00a807501920802052c04707ce0b0c1cc80a503b607044418379097e201c40980cf0b7a0ac40c640cf808e0b0c0ed80c98a7e220a052c04707ce008c05f808b070a07041bc4047808e06f401184f0808f0294100853f008e03245f3802310bd0296052802303821d543d084ed186e141c06c85e88193008c17740a580461e8454a40478ba2008e05285ad0f72008c25a80150eba171413587c102bd008e3d087b9014a2fec052802308ee06e40ef80a50f721e8455684ed004611dc1d785c504d616b40b68587015a22cc36086f901a219bc64082e107e2057c06781e480470b3412380a50b5a038402391ad0c5a1ee43d08aad09da171413582b917f6077c002802306d6166c3b184ab019208bc196923e804702943dc87a1155a13b416682470b5a03840238bfb03be001415c85c504d618b436993190696120427b91ad0c5a185c1e6867d05a212ac14d80230eda05a4080c639068103860d185c5039202960e0815302e60c9c1b9849f014a1e8457f40a582e6029419383c1059a054c1b9849f01c2177c08085c503be065c27683ee832f02941e08173064e054c2ef81df059a0dcc24f80e10b8a2f9c0cb810109da001429f87a50b4613e20b9c0a502a604040b9837317ce06f424f81d103ea08243d085f1101a1fbc62d80af0352317a0fac10102e60dcc24f80a517ce07442f8880b109e203441e87ef037a0ec405681f5023a093443587a104ad09360ef8251049a19bc1c089d90c99095e056858709da22cc0d4851708fe305a0fac10102e60dcc24f80a517ce0f040e882cd01c21714159833d09ca0efa0e8c0a517ce0dcc00381d1095a14fc1ff84c683a302941e0878b0cde06f45f38373020202b499d81f5100e20341be8813107a094443588af067a14fc2a3876b0b462ffa0b9c587014a0f04080817303a2))))) (q (q (q (ReplayFast.packedGroup 6 0x43ac129835d145e38b48368331053a4bb400383a5059a028c0e3878304da0f3a1dec39b1e7a0ebc87d809d0fb60f241c9829a874f03e41d343bb8fb60f24158852f26790ebe1d490ff05d20ea422c90fe87530e6c79e83a921f60ebc03190ea875f4b240ae873c87530e6c79e82f30743115c8af439b8736116c1d043938a260e4a1d0c3a121f50e9e982901487430e6c23090ff02ea05ec83682ed21f10dbe14d920b06dd0e762df87aa873739bc1cd80050806440c31b90ff06ca43ec46386ad22010e6e16882d921f64aa487f433582aa0cd4297839b08c23cf41ce817721f21d4c85a91048737441c88b8749073642c21cfd12100d90e76353845921f618dc039906d02fa144c1ce91050d2221fc1e4874b05350e763b087e2873705c487c4399856214bc85a439382d241b21c2c5110d22482c14d41d98cca07621c1c01d063a4a721c0c79b0f6a346a167c1c7000d093e1278b870f462eaa127c1c7049d011e1f6804685770aec1518007059e2a8c1c085bf081a2a8455685c114a21a6429085a5152d0e061518a9f1542134c19382cf15460e040038aa10ac615b4379933509aa43a417085250a52291c1d38a750cde104408b80b31182123a1c0c58d0b1e2aac99a8a46859f001c2df840d0b82294455683e5154216a434c8383070223bc167438181460e045234383800e028c5238aad0b822944397881507030c9c3f880491035076631d81d886430af4190437d95ba02bc5c141898316062428e4379892222ba14ac59305290b0622182c08563110c15843738886106a1b7c443082d0db6221903e8537110c14d409d889a02721b2c44b013901f603e809c80f701ec04e435789ae02721a5c54b01390d16275809c867b114c04e43358a8a0272192c54101390bce22a809c85b3114404e428187460ea2085c3b10215076e14081da82630e8409841bd8b3a06f2073c63701cd05b60b6855680930b6402442898b760a220f1c1cd03c50bc61d786c0841f053410742e3a03649140d9403383ca2f9c2de40238066008a168c44501390b26266855d09910b1e90d82f30f090b0e0f292f30b7903860e380e0857f1c843f24263857e0b0c35782631f1e03d47f542c39f22415c07a8fec857f0b8c35986b920b203d47f7427d84fa15fa06bc0d7058e2d3a06bc0d701b22f3a14fca6b0d3229ca13fc4d9013909ae29a85390525094e14f8335100908ce81b8f6301f2461205cc64500e202e20f9c6bb1ec9076e1788c5a83a32fbc5a98bfb023e2fc2095c39302561a74546407988ca01e452b41c997e62bac08e8bd2837b1bb43e641b38c1611ac04e41a3971a1e8c5dd41858f6a076a0b6c5970091056601a924b2622050624a87aa81cf11740d940a5814a001a024c049000d0356209809c800f028c003404781ce011a04ec14102da34340a0816d0f2a342c04e80d4824f16fc27f84630c5209fa04ec14102da08cc0ac8a9d024e07248748c3d021202b40df809d0b4a2e040de8e471a0105660b68141046605640df8b8082b305b40a08a9d0346061440a81591a01061606a8127028205b43f8882504660b643ca8d0a82e702bc42c416d838e05b20acc14107462e020a0c7a30309049e0e1816c81ab1e6c06a81271a1103560e38172813b070c3d181c7037e2e040e4859705b2071c1298ca919fe3414181858f013a201c1858813037a1cbc09e8bed020211fc61e409d83920ec40c085970b6e06143b9815905c243a4099866f09f609040f984cf0f46279467f8c3d04a6163c985847f0e3622cc04e8471100e035415f802d10260d940a0872e830b06140df826b1a1a2e540518ab703920f5c0e88d530abe1ebc0568d65143a314a135c1c7030907460e88d4c84a7071c54e42418aca42fa066c5bf019908267ad85311e5507ce1688af883a30f5c0d187af014607241d68e0b0fe207cc3d18873014a07442cb87bd19721c0460341f38f6a0f5c6a481f303920eb45da8d4e83e7070c0b941d19a962e4c55a8bb51aa1072659381f3038e1e8c58841c18ec214f20dec1bd19a6071c13541bd8f46338a0cbc42d094e10aa0c3d1870d7e1af48c7416d814a05b2070c1c1014a001e1928007037a0382003c197058609040e881c9030e001c16441d1881e07420cbc241030e094c1648795032e287410442538392061c13d8007800e0fa457883c104a50826104839b03a101ae0359218814302841d2433ba4fe43fa19bc3ed06890bc612382f109b50b4612382d1149202b4591432d8eea0342026c04d0e150c9e15d82af8f5e1e8c56d42a385460abc5544305851e0cdc0568b12809b119c026864a85c71ae43598f9485a30a3c52442bb95561e5455642af8f462b62151c7b50f362ab2147c0af0162012a13cc51305c50946341869e8487010c958423d8f362e42118c7a3177908be3ca8d1a82bf1ebc6be40cf819e057c61341f583ea3c74813821d203907d60fa8f17043e3c520fac22b0d9507c650e80d0833700142ad819b1ea507763218ca483b71e8c5a541b98f462d320ccc3871c31063e1b188b682630e7c11e412d87a60fe2080c36b0bde14642f5872702021b22093c7b50f46358a05fc7a30f6a328a030c4ef0db1012e0258af70f462bfa025c1c703e9001e052806103ba0f043ba812d055e08240ed8407009607040f883b50262049c11781df06ae) (ReplayFast.packedGroup 6 0x4840dd824e824334c4551811f1a210416024879b1a5903a668c87a31b01035e17982d91ec1033e7b1833d2309026606784f901ae071c04c84b302ba4a6c21e872d0712417c06840d7819e026407484b3038e10dc27a810501a1033e07080a50b7e04842e74099814a12cc0ae85bf02fe02642c984632532071c395872d253610f400880d702fa04d43428127050a0cbc1a180ce824f486c12884f481af13fc2df815d2532164c1b183b302ee049c14a409982fe06fc259815d02720d8c1b381c30d2a165c99f9287263e16fc94d843d00224b5404c853d0712141436b921a813310f4186929b0b2e0ca40d687f307160f2c2be82b923f60aa4003806d0132035c13882f31e31026653080990f46299209cc17f096605740be81c3038e4c3c0f581b3253617341a0872d087a0b9c17f830102720d0c1ca839719c2170c06741eb8c2218dc32a417f82ba05ec0bf41df8ca62a020ecc2cf15821e8c54f40d594d2035453641c183820b3c53a41c18f6a29f2050c0a104f906f68ce809d1ee506de78f809d209906d601d841c836318c41c141a38b2602920cfcce11df504be34d926f0bc604bc00c843c83231e8c6ca418d8f5e08c20a8c151172105e63d18b5a82bf068c3da823c82ab42dc79a821d2181051e0a38f7f06ca3e3a0a3c09d05e646d20a0c7b51b250286050857e82771ed40af412f8bca109c23c4121821a02942cb80d0821b1ca40ae8800820b09448e940f3870e175a063c17b0365025e0ef8006810b05e404240958cde05ca03fc2d91e2101e678782f31fcd015e7c983651f0900be7c083651f21002600492448053144c01d8607039a016c03f40098a5e00bc10b80b70c6e002400381cd087a0ba4008805300ae0f540148f5f1b96371c7b28f191e5a00ec30680791e42144c03fc1070566226444b92170fee199c152841d25ea048404980952606051c24582d305ba1eec1ee880e80f300a431b843d00220f547af860d00764a6c7a782e91e5a3d9400d81cd00f243f47b580971ed21d8c17d813b235a1a5203cc0290c6e10f400883d51ebe183401d929b1e9e0ba47968f651b9a37240e685e50c223da42888079012e01fc7b540978a220c7431886c50be6234490b92250e0619c420e40799eca3d7c13b8f0b091a092c62a8c65115237e40e040298c6e10f400883d525360ba42978217013a45f48658ea11d3e40cc89a8079043a43f42f2861123020754844807f1f9e07ac40f802880ff18dc21e8011003201fc67084a9033e031a03fc49908f101e6016917d219644d48c18607043a0c74318801d105220b491188a103da17cc38e82cd23021b0c30887630e0d015e31b843d00a64a6c174802f042e02dc00484ff00f20274079810d10021cec02b9313219640cc89a91830a4a0c743b1809680af1cec400850b0a5e09cc02b807f04021d8c0bb91da80ff001c016824b063244ec00790d101ea087403f90cf0039015e34b8fc31fb2015c7d540f3801202dc01780790c6e10f400880192536001c177809d005a142c297917d226a181c0aa821d056604bc44c922303d640a40798fce80f318dc17482171b923734082876104ba05040aa80790e1a06dc432873107fa119c0de867880f3085c6e68dc90c6e10f400c929b00f233842c984f280f33c6439f82a700f105563b084ff0f32184432f41418282186a082c73b0149037623180a4812f0634124825701ba0cdc0c8402fa48a00bc034c0a508c616fc8eb81b480af0acc00e885b113d00be017833d05a23d7a017cf61013a45e2015c463048216fc149833280131cdc31b9277250e39bc004809d0e964602004c74b1ed1001e1cd8f3d000e1cdc00482f3013a43fc93b90fa8013001c2f0800921fe001c19a839b1e7a116487d802b220a1a44288887f07920b02015c00923d243fa004c0070c8e0552003c39b1e7a002487c802b21fe08b417980072162015c01780850fae1f6c35583c922520ac4875852f0e7900be1cd8f3d005643fc179802f074243ea02ac719056100ae00490f907363cf400390b100ae00ac8839117062e0154158845908ba225c44f90fb000a1aac15287df005e1d9c26081490bba43ac836810501f603e40388fb5202a011404b405587363cf400390b10056441c00490f9062e0cf404e800521f64c4c10b8fb5202a03d494d90eb06820884531402b801243e41cd8f3d005608848758055013a43ec372927680ab0e6c79e845921f60e148f491048057001c858802b07363cf402b845921f600bc1c28085220a1f6c1e4839880570e6c034400987363cf400482f321fe02744b990fa80130e6c79e80090c6e116487d8385220a1d8c3f1400987363cf40bb906d0056001c858805721fe005487d8457000a002488b839f010a1f6c1e4829b0a2a1aec19d910503b24402004c39b1e7a05dc836802b000e42c402b82b1112e227c15287df091202141878560800f0e6c79e83af21f602741d490ff08ba0014037802f00123ed407d800707761772003c39b1e7a015480a83a921fe01648759241220e02d488183af21f6027422e800500123ed407d8485036201bc00382530fa24872129c78f158100261cd8f3d075e43ec04e83a921fe1174002802f077a0e4c14d8899242e1fdc3488373220a181488083a70c6e01bc1cd8f3d005e02741f58e630bba002402a8059202a)) (q (ReplayFast.packedGroup 6 0x1e6c691405b8d1e1a2c12d811880ab06b48bd809d1ec5010e37180dd0e6900f61ab834514d500ee07081e4806f459482a82832385000600080278086019495040058cce20a4105400389be0762000c16f02f605d40df852f000202649648003000a423c86c9143004e0c7442291a2804f017c1b49109039a041c032808f007a3f6c01393030ffe200c333882f0126410475982a104f600ec8cf400580060194000808f007a009c04c92c906d205d414e816f014606fc070852f000a00dc87790b31f72073c02f8107062605243ff88030cce20bc04990191d660a8413d911d007718bc105403781c206fc051817502de0a74000809906d24b24032808f007a000c002802702f614bc16b803b065600dc1a5851500aa2bcc5ec8a7117d2046c184860300b60c4c18a8faf21ca02b405786410d8e2f244298c0e80b7073485e8fc70286029c0568743103a079a02ac2290436454c0f5915880770a741b492c9000a00ec114821b02d6454a01dc2d700762f5402481e08077019404780270e6e0b5c0e68073007629940e48b5315d60d7c024811b10ba21845fc922301a63b140f3403b83c201243d18bda800b418c838907d04360c4c5ee8ae916a2298c5f283ad0b160654403881305022f8a001c0650002023c01e809925920da40b7817b02ea028c1b2800302d600140e881d3007638ec71e9067210241d4670821b06261d64926403b800205d404c800302d60a740bd80e10a5e144c01b88450ed900de052803706b20d3c677403797ca0d4460c400586ca0b4404c829d01b612e400290a105a2144c16b80371f920a1c8ae4037843603546058be515de02bc1898fb0800705ac000836505a202649648175053a05bc0bd91a5228e3af475f909321b607440e9851319c21db48d58741063a33ba000c16f02f605d42978461011a117c06d8001000609e484a90930d764242001c00108be036c230817b2332466c35d919c8003117c06d818908c205bc0ba852f000600ec00090df020e00dc8a9831300be1d6402a40378a5e05d40b7846108be036c001803b0312000486f810708664b2418781610a3a024405a904b03de016c3ff80550ea646dc2b99119039a00dc33340b588be118405a8215030d0006219852f0eb60ac444c88970fee488c35582a511a608e488d90e1020e44a48aa92c90ae60c3c8dc930305b614540008122847314bc3ad82b1112e0a94355845f0d5a1aec11c90dd2252454211cc0650a5e4b24187823903de438c46e90ca847308e481980b522fd08e610a9085209900ee84d909d0d76427a001c45f01b606240468461086605d40b780a3037e14bc13c82770eb617fc1588899113a485c91188b9047200ec122800306e6485446a80050ae641fa001c52f0eb60ac444e88b90472000400186bb20ca41fc9718054848b14bc1588899242e17fc851908320ee41a455992c90ae63ea418790ab0dd614447fe837300b6000c02a403b8bfe08a4122803b205211ec12386770196428c5598fa884ef14bc0b78461011a117c06d827902ea4284853848304ee41d4122887f07920bba13bc1750a5e05bc230808d08be036c13c90a1214e09dc854848320ce0624032861f058109de20a875304ed0b068538605086614bc2bb90810626017c16082ef8eb20ac2160c899112e485c15292df06d909e6289827900720b0444c92170fee0dcc2fc860d0c0a439c89592f5059a07f2117c3d71cb503a611780e88567085c0ea41d38aea074a117c7af045d021e0438be309be298a13bd20b0561062e26f8b8482831e8c539410d8376062c8fb40db842e0acc06d82ef021a03840a0838101c2043415180e1021a0bbc06d814105f609dc3d38d2485f719bc17782d30146038406d811f16410b4e0b988851116204c40883788283345c5548d23023e350a09dc13b03b2137c687413b89ce134c55040db85de043405182d304ee04ec06d83d7075a2ed43d7814085f3038415142dd842e0aca0e9c217108a074a086c1bf01c2085c1368151021a0b4c10b826d01c2028c16e8b4d1a8a0f5c1d68d97176a0acc6c042dd821a0b4c10b826d01c207540dd87a305ba3462086c7950f5e085c0ea81bb01c2043417782d301460f1466e8e471a4d0bbe10b826d037e03840a842dd823e3492169c21704da0384193429d89fe0a72167cfed1e2608ac7df42b383760752154d04f05e63c6a153c2170a3502966968bf31a520d4c04c8cd6805700ac052429da24a029214ac39d014902e605c80a48527487405242858a52029213ed05f014903ae07580a4832f065c052404d809a0292066c0cd0149042608480a484ef11bc052406180c20292136c6d9014904de09b80a484cb474c052425784ca0292129c6dd0149093632580a484931a240524241a15a029211ec8f1014908c693980a4845b48ac052422190ee029210bc5bf014908062e080a4837f06fc05241ed89de02920eac5cf014907462e680a4838f172c05241c58b3202920e1c597014906ee2ca80a4835b0bcc1b28f5e831b232439e82a682db0f0c17c816c82ff019490c415d83a229920a8c18d02a1020e20080831bb504e60e280a4824f001c296821b044e3d3a090c0f9202a40dc81e8ff7200608ac0ea41059a3a093455183cb0b2e287490d8d110cde34c40908b1702e6222c4088303020a32ba090c24d143a) (ReplayFast.packedGroup 6 0x8a47b14063800e0b947ae405981c203a2016c7370c8e021c0358085013a018c05181b3018601bc003806d0c0200b403b8059016901de0ec8089148a1f649449223117201da037c05d009e0494310932506e2490c1e1823d026a094c2238503224601bc0be40778c0200b473680770c56091c05980cb1f85030e043864700c606cc04e80e10172020413680070456078205ad13701f203ec80f87b71f85018e323808508ae030c04e8737016a038c03186b9040a44ea071c737013a021422b8647018602d435c820522f902d607180630169038e359913c81874b241b0873c813b021c35c86b31eca08147b3408580d6021c27a80d680d7021c035808505e63722042c08700d6027406b84a3000a4a6c252864701863734785812f010a0174331840a810b021c070800704e601b41258084818701ac1794085977e1e8c5e6406b837607b41598647010e01ac024837101c21cf419c81e080d7021c3238085010e027402e81ed014610840dd864706d64b2415980f30c7a01ac4558118810b07b405180e303761db415986a7105648da02cc62b00b20214736409d8c8e06b4046c1ed0365021e01c84cf02d6009c0438011011a030c21d40878072133c0b581cb002a05ac01c84cf000205bc0bd85af0e7a054c0434039813a05ec0b58175004e117c0c34015836605ec0ba8001002a421c84682230e7a41e200ac1b302f605d40008039032e005201cc1b302f605d40c38001031245ec01c8513032a065e2d784a0832b0dbc14d8483090a22648c78fd3242e037c1b9860d000d062600082ed04461cf489a4187a2f246148b682ed211500568b5916f002a421a079c0f30d6e1afc8c840f3a30a1acc8c4406b80d618f490c86a90d4615f4079823e80df01bc0df816682ab05542988f9322ce08748964161814603840ae87a304062bd46098b5b0db6305a0a9c17b0681053e3ca87a31a49052663980ad1695051e2068a4f14c629cc530829f064104ee1eb83d88247071c2bf411b973a02bc5734043808606ca083c1bb0f1e06fc35b810714e60c9c1518049143a059454a82b9012e2a02083c1071722349c06c814f0b763bcc3f58cdd102602640d5853103c9041e3da87af01ce08bc07bc1bb1b2e305c6ca8049143a059466082b9012e317a073c1bb17762d6c5de8049143a05945ba82b9012e2d9a041cda30f5e34c2026c5ed23da0afa018c0b700a900a610b81bb006219ec203817b143a0c9c03e8171057e00a43b2804d0e4a1b94299830d0ff2020c334857f0d4612641314029917a00c433d8407056e08ec50e817702f614bc31b830d2536039c05b82ad000a0fc439b81e10d5e0c9c0a881b700fa060c7938f491e723e046f1802881eb349c6268b210ca6346a033c06705ea0bac75140f18cde0b4a06ec1bf14a1014e02982f302a9034e19e811b05b214c479a407980f22024154853101ea3cca03fc19b00fe07d2062c21702a5030e00081b280ff03dc07c807e8007030c26980028187038409d87a31592139c6b5409d80ca000421d40939ec208ac8c2407b9a4e1e5469240539e620d9479a404d809a0bcc04e8ec8809b37641b28dd0807f11cc23a8163086e009201bc7f90491007615c85f7056d003e58687a3160900160028411028e491431b82e9000a104400e81d1001e197427a80c30979003e7fd800f01461b82007c005009a3fec9228217003a074404e82e91e6e4a6c029803f08f6126401b82950cba3384007807b033a3d9203dcf57063a18c42088f470c1a01ec7cb85f30a22234490b81b480f71cdc01f87630a4606f441982cd08310076168801c809b02746ef402382521e540114037802200648d68a1d0189007604e8f88800b0134069814901e24a6c09180dd22ca073c02c801d00f60d34358918f2622005c2a881e9049a429c7f584390bfa193c8088efb0c4a439c82a8037001e0c7408380930009007694d9165037600fc19e91bf092a04bc007801d0bfa0b0c29890e6803b18c401f852f042e15fc29a90e7063a0074416927b114212242f990a7261e471206ec123009a034c0a4803f248a3fec00883d5052a125406e412381a646d431b82e921c2491429780f12536455402681bb029200fc32e87370186338400786590c2a121c88d86c5043a06c2061c217057e11cc12a80c302c50136069814901e200fc026833d09ea46c2026c735042e048c0cb8013002210f431385e30852146c02641499dca3b3c309840481e3034c7bf8f8f0c2618dc0a480f1085905260dd86131bbe00fc9228ffb042e00442178295092a0752069c03f0c8e0bcc7bf8ddf05b23e240698f97261e3c940b081bb092a04bc94d800f1eae0524297821702b215fc1a685350e9a3cda0b0c61d06fe10b400980110e6a189c15340d385b23e246ef803f01a6003c12e812f0c823bec091843d0022065a097c1bb092a067a069c2d91f12377c323803f0d8a04bc0dd849525363d5c0a4852f042e05642bf834d0a6a034c79b4149858617f42988f36825f1d3c6ef8647007e492c7a386e30a164a6c1a685c91e4a1cd410b812281a71ce40694123825e1f2a08dc2d9067a3e4a08cc4bb08e61a8a06acdf703a9034e36281b0816b1acc8bf40a781a6029c05a40d3814e463a05ac6b32329029e35786b9232102963398d1a8123070c90d408f8f5e1e8c6cb405f9a4e))) (q (q (ReplayFast.packedGroup 6 0xaea01bc1ed0a1d007601b803b07ca085c05181e50b521e8c0a78b15007e310400e82e11a3a12fc02088070d5e204c4758bdf0f21007601b87a30076053c01f8c410ac615b433780411a3a1bcc2928043026600a4251801c80871bcc0248cad01462c542b68e79005613a45f84041814600dc3d18b150076053c01f8c41015a0124656858b05e22fc201fc049195a085c0518b1503ca158c2f787c1032615ec33f810506160c9466a803d8ca21b2201dc01b0f46348a01bc3e5115e205c90980d90d32137c16440359902349c019c1c720a100c600880e48057076405180e9162606fc5c18d1b07ca343c1d1879b0abe205468b83050fe201243e0808b195500a6008876e804b070c0b2402380461a4a008c02b00520094070817b087213d421d85ed0bc600440048031094600cc217403183c2287415c8054805300ac012834700620dac1b8803b01c206cc2fe8439005210ec3278efb0bda178c0088009085e06fc01e814700f21a84019c2e103c100c6015901a805f2a5c3d18a9a80570384015402781061e8c013402b804a000410b804d005206ec00481bf03aa05c40bb825703c228741db82b900560154042930d085e084c138402b82822992014c4f5008500963b0876301c2491431b80291aae13d4132802480530ba406640278f2a34ba012c5e700120782011c7af03710076034924480371cdc3da805e802f291c08e8a8e802b07b416e400b8f462b22004c0170c820054322801b004e0384004843303ca002c00e834303da05c40aa86bf0335005e070800900361084013800b003a00540f681bb02c6005c23980290976036c39e401b8012002c00d822c803b18dc22c822d046211cc3f389de801700240f68023002a00740708025036612c424e8421083e0d6c15c8063037600a405c873d00e219149648e1b03ae002c14586d50a3e05dc0c7871f160e001c049802b0382025c54a87a3151d00ae09081f3046500a615c806c804b0ae40bd80010e7a1762011c01d001207b40dd816b08b2008c09c82b30e1d008e00484590c6e007400a81ed037600940b191cd0cfa199415c8023017203aa011c63702d607b40dd80eb05660804374818d00460862012c45903da183c124401d801207b4014801d0c6e00da00ec029017a030400a800903da00ac032802501c205ec0ba8001037e1cf40bf86eb0bb20074133839110460452015c029011a0022014c027002a12c40048459037607b406080bd08421274014873d069a1af40cd4029842e10cc21a814d087d005e0dd81630ff2081a00ac02b024a00240148015002e1ff402e80e106e20342015c00903da00a40638014805307b40dd863708b218540b18473239a037c149401b8ade03aa00ac00903da006c032845b0082000422085e303f600a400a401b80360022014c26104be08c200dc1ed036602042108423067217540558df701d50026070802b0012006c014802f25360da419c81f1057100be94d8369067206ec15c826104be12f4239820d1df61db2014c01b06d2002401581bb005200bc1b88031143a0154130825f097a0c9c2398171034e095437b8262806307e435281f6805f10ec21c80110bc60dc40fe402980360da4004802b005210ec21c80110bc600bc0fe81fb0bea098412f816d01a100a600d8369005602641ba81711b6a00c200dc02b001200a400080e10056002400d8029042e4a6c0dd847d068606cc1968035006614d4086857f0932014201ac1b3065a06ec3208ce108e6125c0b1862301322192019c09906ea00c610b92990376034450e81a1058e0ae4018402f856e0152014d29b20363bec2fe80e1005e079200dc00900564a6c0dd80290876406c77d82e30bfa006c23e802f0b7a0b0c0198775092e1424091402f80a60554298836505e63e12014c00900564a6c017863d0c82000401a83430cf6101c50e832700fa00a201ac001001200ac02a402f805e0024015929b037639bc0a6816308fa0d0c2398ce100aa05340b18473052a19ec2038a1d04d20adc3b2829900ce1c22017c00900564a6c2f18e6f068647ec02a867b080e1fe450e83270c4601f43af802980ae041c017400980564a6c922816b0c6e196430a80350cba00a40048126805318440144035805602dc124402b92e6009c94d803f005618f480888ad00de0044027806b08fa00d410b84270d6a13fc0a684ae80d7188498885d50d69013e45680112022085c013929b009e09d40ac832306361544126404f8bb6125445680112022009c94d847d052a00d68fd842e805700fc013929b037600ac2518035009e3bec2fe82c302aa0bcc104821f044a3d32027d29b004e11f41a184a50946125433d8199080e00743f0852b0bc60e3c14a842f037e084a01ac02b092a00d413a8621009e01740fd826902c619040358217052a2124212406b81c21bfc03a80d0805700fc0dd802b00d618842ea80d480d7009c015929b037601dc03582b30bf901de1598efa80d7066c0dd80cd00ed00ae013929b034a066c337800d0d420b6419e8ddb00d600ac3278efb00fe034c206402b867a009c16c8ddb005501ae13585fc807f009c01f84a300d500fe01f80a680ef034c161403fa536009c01f862100d900fe45680110036404410b929b004e1824217803f0f5631846e4406f8c320bda035c0d7019d018e0318007044e) (ReplayFast.packedGroup 6 0x16440318c4d015200143bf86870d021b4c2e38768815303840f280470132022c40b921300b606ec01484cf0d5e0b22043c0e100f501fe07081bf02a2028c011805900fe01ec0528079002d01fe3d187af00ee016c6cb405f81c2005606880e1037e00540af805f00b616ec05a80030146021c03f4015943a057c05a805f00d2005405180a8802b1e8c05180151639017e0c8805e816b0f5c1f28d4281670ed402e800b060e01ba043c087030a1e8c02a8d7e80a7015403691cf00a502be0578c8081631e5465a40af8f2a31fa049c0110f8d0196032886d0125002e3e2800a815b046c00540ab9cb6002a054c1490015029e0b0800a814b0b4c00540a186fa002a004c00904d90276146800a812f002415f407d80fa002a04ac28f0015024e0b9800a81230024098408d8192002a045c28100150226004810e810f2084005408584e2002a041c0a900150206700800a80ff16d40054079823e002a03bc2d5001501d6265800a80e30c0c005406f8352002a036ce0b001501ae07f800a80d3157c005406782ae002a032c2ab0015018e3fa800a80c30024088405d815a002a02dc0d90015015e058800a80ab02bc00540538206002a028c0090afd013e459800a809b137c00540298012075200bc0a51a89005600580ad02921e8c624400b8016038406e80a300160384151832700922a3c00a81d9148e00a42068017009a29d42748a64809b002c07082a3064e1f04026401780521034070800b148e005c19382a3002a076455086990ca6148453a8a97007b04dc0c9803b0cfe00f2014c009002a0764070800b148e005c151832700922a3c13684cf02122a8c18f880715421a64144401780160384556400b8016005c3d18acc802f1e8c15780a300521f0400b8ac880530fd4151400b8016028c1fa82a300120054157826d009213d4014809104fa185c369804f026e19fc32886c90f4629341888a94809f1e8c00bc015002e0762014c2af002a07641e587a3002f077c5264015802e00541fa82a3064e00240dd84d505c21bcc03083b704da0e3433e80290022125c43c8635041d005e0518015037e005c5668a5b07ea2934151832700922a5436f8a72802f1e8c00ac0e10546002400a840d002e038407583270b4a01361928aa2802b005404c801781c22ab417c80e115421a6454b8017154606fc528852103ca0424193401795421a640df8a51030616e41ef87730146291c2c5832700922874547801714ea0af418f83b1100e204c475814b0e5e1e4411b8235028604fc38983170e2a078c0854047801203aa01fc1c3020100ae070802a8077070c2bd40378c2e016a01ac1bb0979007600492ef0a120282004c0e104020074004815e805f1f041274009840200740a880a30ac600bc00487a3174a2b9c01a8b9d1c16194c4068b67111202542bd40358402007400487a302a21dec39b80e68067060427e84b701d9002600e82170146080456e815100922dc41d8818117221dcc5c2802f03ca00245c1858f08da194c1558b5d100e1f04335824e8013080400e8b91170a1a6410b80a315ba00bc0c5815103ca00242c58033049e484c2d288f301fa2dda004c02f003a085c051820115ba054450e8b5d015a2e145c8869903ca15b42e9880711d603f45bb81ff00122d4a019c5a90ab21312017c01d04020aec3d18a5a803b00740178033054600d405f802f040200cc15180350d5203bc0e387b520a23652019c037040200bc16585a9025206bc40b921300662b240958705064e28740ec4033840200bc05186a901de00ec59a8033160500ee017803b006b080435480ef006900ee01d8737006e080401782cb0b5204a40d78817242620543f88e0b0086080409486a901de085c0f287af1b2e0774652827f03da414201dc737006e080401782cb0b5204a40d788150fe200ec50e8e0b008500de100802f02521aa407782b52076071c35b9034805f085c05181e50ada007401b82bb15922934151832700922a5401f8a810ca600840ec802f03fe0024539403f806e007419382a300922a5410b80a3149a07942b1857b0bde064c3e0867f159a0c2c017803d064900de051801d006e349c00d8b3507ae1ebc6ca8d970092330401f87c11b0e195c60b403f803a00dc69387af1b2e006c6ca804919820f5c0518b3518be02b401f80418ad2305a01fcc5f1a4e1ebc00d867701ee35aa01bc0a3003a16a406c84df007e2c8401b8c4d015a0ed43f640378146007401f8b210ac600dc68d82d30cde19cc2bd8d44806f00fc06c8217003a07942d48a1d01a235140238037112206ac14083d1027a0dac19f8040806f085c0518b210b220ee40f2856d102a205c3f888e32426084441b8117006e0a1413f86d31d4d011e01f801d143a3514068821701462c840f285a90ae2011c1e18cdd028a0f743248117058a01060048bfa807f036400e857107ae38043d787b5102a204c3f88871007e01041d682d500862874026804719fa04b40f0404d8f6a010416a8043143a1ebc270870103c1010e6bf80e900921f042d08cbc8083028c0118041030900fe1eb80a3003a380440988710abe1ed43d781db029200fc01180418092003c3808af4807f38044098871102a1fc41eb87c518ea012461b8349063e30ec2d28c668077028c5908d270576158c50e857b01e2346a00ec01d0f46)) (q (ReplayFast.packedGroup 5 0xf5c034400381461e8c00380490002000c13282410cde0eac0328b3b009613f404681bf15cd000e05187a3000e01240008003075606fc0048b3b15ce012c27e808c801301dc329805b16cd000e003803b01460044130867f079604dc3d18005001e00a427a8003037e00f4101800900e6014c0558ae6801319bc00781bf000a00a427a80a7001a038415b8651000e1b9c00480490eea00042978017013e4ccc00c801f0c82059c00e82910532004a00bc66f001e06fc00280a7001a001c3ba8051001e06fc002802909ea194400386e7001201243ba80e1000214bc2bc85090226018405d80370c820fcc1488299014e004e0fa815500b61acc05682ce80230014007802909ea001c09b86510dce002400180010a5e004428481bf007202ec016808480230014041800f000e0f2c01d86e7001201243ba809100a209bc999801325a900260038775001e00a400280010a5e1d5c065850900760bf404d808300a1001e00280e100b2001c00880a3004601b4403881301020022008c0e10022028c0114011800a0164070800700220ee43398064802303840028059000e351403c8008801f001400180e10002070c0e2856b0b02068c02c8023004e060402a84fd000e16cc236800f002203b400b87730162219c98588ef111e19dc03580af004a312c34c837b0e2d00960e1806700b1005e6a280170ee24c2a008c5b309fa201c408866d04b21dcc6a2400f838603840028059000607140118007013a016c004c1bf02a1001e047807a800b000429780470061000600080a300be001c0238011000a03840f2810900921dd40e180088003017c003804701c20794000801102fa056c7fd8047002214ec3b6400985ce05a404b80c50aea02241218045006a09447fd8092800f017c0028049001201fc05180070f4635ac59a8c5f198213a460b4007801201fc051805f000a06fc0708049001e032c3d181db000e05dc07082b91f9a0fdc1aa806902f1001e02480e100c60ae40168025000e3f4c16f82d71fae1d8c7e6406381c20ae47d2400f801e1e8c61b86531979002602f8005001213d407081e500fa06fc02f80e100c631046878005009232b40518b1509d20572031c0e100c601fc05180f480ff017c07081e5000a002427a807d886604da031c05f000a002427a80e103ca00ac03c8433026e06fc5ae86530441001603f81bb0052133c0708047037e054400287a30f5e0f5c6cb80ab00fa0782002c07f037600a426780e103ca011c04c81bf02a2021c02d808b102e484c00286990591001602f80e103ca06fc0a8807f008e0264043808b102a238c3f880110002028c0118d450772) (q (ReplayFast.packedGroup 3 0x2c8401d83b10cde0192000c1bf0012000c0038049000a0384015800100f22dc2000c773000200242d98003000e001407080a3005601e456e80a10ca600cc0178b5c8013000c0038049000a03840008d0f1a4e32b40df8b8501462c5402a858f00e2201c409872f052e04f466a803f1882057433b82f0800706fc00480030f46002c62f867700ae001c0248cc102760102005c0030f46001c0248cc1000a003c01484f5000206fc5d28021007a33aa004c003000a1e8c6b54003837e001400187a301462cbc0708b9d09ba0204005881518b61fc40214003800e01243d180a300060b843e0866f0756025403281bf15ce) (ReplayFast.packedGroup 2 0x1bf000603840af80010f6a00040018005009a0384003805b0b761e6c004802b01a22874626805d0166013c03786af0fa90026003800500aa0294357807506ee01a2003c0e100021ed43cd80a31641001600080e10035000e39b800181c200540518003000a03840008d1b000e012465b800901ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31973 : (runProg 6 (evenMask 217) (s31973,get4 s31973 0) p31973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h99 h103 h108 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,Z7055,(R u1 Z3 1)⟩,⟨Z936,(R Z4559 u103 103),Z936,Z936⟩,⟨Z1643,(R Z5377 u84 84),Z1643,Z1643⟩,⟨(R u49 Z2526 49),Z6078,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3639,Z7221,(R Z163 u12 12)⟩,⟨Z1165,(R (R Z4812 u72 72) u127 127),Z1165,Z1165⟩,⟨Z1934,(R Z5541 u127 127),Z1934,Z1934⟩,⟨Z2770,Z6410,Z2770,Z2770⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z3987 u72 72) u84 84),(R Z7507 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,Z5110,Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R Z5709 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2993,Z6684,Z2993,Z2993⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4310 u84 84) u127 127),(R Z7649 u24 24),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5258,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z5816 u127 127),Z2329,Z2329⟩,⟨Z3201,Z6844,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7096,(R u65 Z29 65)⟩,⟨Z997,Z4662,Z997,Z997⟩,⟨Z1750,(R Z5409 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6150,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7266,(R u65 Z239 65)⟩,⟨Z1193,(R (R Z4851 u72 72) u103 103),Z1193,Z1193⟩,⟨Z1961,Z5584,Z1961,Z1961⟩,⟨Z2813,(R Z6456 u24 24),Z2813,Z2813⟩⟩,⟨⟨(R Z481 u12 12),(R Z4043 u72 72),Z7540,(R Z481 u12 12)⟩,⟨Z1383,(R Z5147 u127 127),Z1383,Z1383⟩,⟨Z2180,(R Z5727 u103 103),Z2180,Z2180⟩,⟨Z3028,(R Z6752 u24 24),Z3028,Z3028⟩⟩,⟨⟨Z722,Z4370,Z7694,Z722⟩,⟨(R u93 Z1497 93),(R Z5289 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),(R Z5851 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6895,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3534,Z7118,(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R Z4731 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z5456 u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6216,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z292,Z3823,Z7326,Z292⟩,⟨(R u93 Z1281 93),(R (R Z4875 u72 72) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1986,(R (R Z5631 u103 103) u127 127),Z1986,Z1986⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6514,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z525,Z4162,(R Z7576 u24 24),Z525⟩,⟨Z1410,(R Z5182 u127 127),Z1410,Z1410⟩,⟨(R u44 Z2244 44),Z5750,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6796,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4438 u103 103),Z7810,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1530 93),(R Z5317 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),Z5976,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3320,Z6957,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3586,Z7177,(R u65 Z115 65)⟩,⟨Z1134,(R (R Z4786 u72 72) u84 84),Z1134,Z1134⟩,⟨(R u99 Z1854 99),Z5488,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2681,(R Z6353 u24 24),Z2681,Z2681⟩⟩,⟨⟨Z322,Z3873,Z7357,Z322⟩,⟨Z1328,Z5067,Z1328,Z1328⟩,⟨(R u56 Z2042 56),Z5669,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2969,Z6624,Z2969,Z2969⟩⟩,⟨⟨Z554,Z4242,Z7609,Z554⟩,⟨Z1440,Z5216,Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z5786,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3087,(R Z6821 u24 24),Z3087,Z3087⟩⟩,⟨⟨Z895,Z4506,Z895,Z895⟩,⟨(R u29 Z1567 29),(R Z5354 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6014,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,Z6987,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7060,(R u1 Z9 1)⟩,⟨Z960,Z4594,Z960,Z960⟩,⟨(R Z1654 u128 128),(R (R Z5382 u84 84) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2530 49),Z6090,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3675,(R Z7228 u24 24),(R Z167 u12 12)⟩,⟨(R Z1171 u24 24),(R Z4823 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,(R Z5561 u103 103),Z1940,Z1940⟩,⟨Z2780,Z6426,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z415 1),(R Z4002 u72 72),Z7512,(R u1 Z415 1)⟩,⟨Z1357,Z5121,Z1357,Z1357⟩,⟨(R Z2133 u97 97),Z5714,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2997,Z6715,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R Z7663 u24 24),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5262,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z5825 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3207 u128 128),Z6858,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7102,(R u1 Z36 1)⟩,⟨Z1004,(R Z4671 u127 127),Z1004,Z1004⟩,⟨(R Z1759 u97 97),(R (R Z5416 u84 84) u127 127),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2577 49),Z6178,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z255,Z3741,Z7280,Z255⟩,⟨Z1198,(R Z4856 u72 72),Z1198,Z1198⟩,⟨Z1965,Z5598,Z1965,Z1965⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6472 u24 24),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4123,Z7544,(R u76 Z489 76)⟩,⟨Z1393,Z5158,Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z5732,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3035,Z6765,Z3035,Z3035⟩⟩,⟨⟨(R Z745 u16 16),Z4394,Z7719,(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5293,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z5861 u127 127),Z2382,Z2382⟩,⟨(R u64 Z3276 64),Z6912,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z7125,(R u65 Z68 65)⟩,⟨Z1101,(R Z4758 u72 72),Z1101,Z1101⟩,⟨Z1831,Z5461,Z1831,Z1831⟩,⟨(R u56 Z2635 56),Z6242,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3843,(R Z7332 u24 24),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R (R (R Z4882 u72 72) u103 103) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2000 u35 35),Z5644,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4186 u127 127),Z7583,(R Z536 u12 12)⟩,⟨Z1414,Z5190,Z1414,Z1414⟩,⟨(R u44 Z2254 44),Z5758,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3062 44),Z6802,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4458,Z7844,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1534 93),(R Z5324 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5982 u24 24),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3325,Z6963,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z7183,(R u65 Z126 65)⟩,⟨Z1138,(R (R Z4790 u72 72) u84 84),Z1138,Z1138⟩,⟨Z1863,Z5496,Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z6358,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3879,Z7390,(R Z347 u72 72)⟩,⟨Z1335,(R Z5076 u84 84),Z1335,Z1335⟩,⟨(R u56 Z2047 56),(R Z5682 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2975,Z6660,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4251 u127 127),Z7625,(R u80 (R u76 Z592 76) 80)⟩,⟨Z1446,Z5230,Z1446,Z1446⟩,⟨(R u109 Z2316 109),(R Z5793 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6826 u24 24),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z905,(R Z4522 u103 103),Z905,Z905⟩,⟨(R u93 Z1581 93),(R Z5360 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6022,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,Z7014,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7066,(R u65 Z19 65)⟩,⟨Z982,(R Z4618 u127 127),Z982,Z982⟩,⟨Z1712,(R Z5388 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6120,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3684,Z7240,Z194⟩,⟨Z1179,(R Z4831 u72 72),Z1179,Z1179⟩,⟨Z1946,Z5567,Z1946,Z1946⟩,⟨(R Z2784 u120 120),Z6434,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4015 u72 72),Z7518,(R u65 Z447 65)⟩,⟨Z1362,Z5138,Z1362,Z1362⟩,⟨(R u44 Z2150 44),Z5718,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3009,Z6725,Z3009,Z3009⟩⟩,⟨⟨(R Z692 u16 16),Z4342,(R Z7674 u24 24),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5267 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),(R (R Z5831 u103 103) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z6870,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z7107 u24 24),(R u1 Z40 1)⟩,⟨Z1042,(R Z4691 u127 127),Z1042,Z1042⟩,⟨(R Z1763 u97 97),Z5434,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2590 49),(R Z6187 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3767,(R Z7308 u24 24),Z263⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4863 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨(R u56 Z2843 56),(R Z6480 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u76 Z499 76),Z4138,Z7564,(R u76 Z499 76)⟩,⟨Z1400,(R Z5166 u103 103),Z1400,Z1400⟩,⟨(R u44 Z2199 44),(R Z5737 u127 127),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3047 u127 127),Z6769,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4410,Z7743,(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),(R Z5302 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R Z5868 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3280 64),Z6924,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z87,Z3568,Z7148,Z87⟩,⟨(R Z1118 u24 24),(R Z4773 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1835 44),Z5468,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,Z6254,Z2662,Z2662⟩⟩,⟨⟨Z300,Z3852,(R Z7338 u24 24),Z300⟩,⟨Z1310,(R (R Z4893 u72 72) u127 127),Z1310,Z1310⟩,⟨Z2032,(R Z5652 u127 127),Z2032,Z2032⟩,⟨Z2942,Z6554,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z542 76),Z4202,Z7589,(R u76 Z542 76)⟩,⟨Z1420,(R Z5196 u84 84),Z1420,Z1420⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5766 u103 103),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3067,Z6807,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4470,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R Z5335 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z5990,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,(R Z6974 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3614,Z7205,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1143,(R (R Z4796 u72 72) u84 84),Z1143,Z1143⟩,⟨(R u45 Z1880 45),(R Z5502 u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2742,Z6372,Z2742,Z2742⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3883,Z7493,(R (R Z351 u72 72) u103 103)⟩,⟨Z1343,(R Z5083 u84 84),Z1343,Z1343⟩,⟨(R (R Z2077 u103 103) u120 120),Z5695,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2983,Z6668,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4270 u84 84),(R Z7638 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1455 76),Z5236,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2320 109),(R Z5801 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6833,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,Z4533,Z926,Z926⟩,⟨(R u93 Z1593 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6046,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3397,Z7029,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7085,(R u65 Z24 65)⟩,⟨Z988,(R (R Z4646 u103 103) u127 127),Z988,Z988⟩,⟨Z1735,(R Z5400 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6130,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3726,Z7246,(R u65 Z226 65)⟩,⟨Z1183,(R Z4844 u72 72),Z1183,Z1183⟩,⟨Z1954,(R Z5576 u127 127),Z1954,Z1954⟩,⟨(R u56 Z2795 56),(R Z6449 u24 24),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z465,(R Z4030 u72 72),Z7525,Z465⟩,⟨Z1374,Z5142,Z1374,Z1374⟩,⟨Z2161,Z5723,Z2161,Z2161⟩,⟨Z3020,(R Z6736 u24 24),Z3020,Z3020⟩⟩,⟨⟨Z696,Z4362,Z7689,Z696⟩,⟨(R u93 Z1493 93),Z5279,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z5844,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3268 64),Z6876,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R Z7113 u24 24),(R u1 Z44 1)⟩,⟨Z1065,Z4722,Z1065,Z1065⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5449,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u113 Z2605 113),Z6204,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z3799,(R Z7320 u24 24),Z270⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4868 u72 72) u103 103),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1973,(R Z5616 u127 127),Z1973,Z1973⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6494,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z504,Z4154,(R Z7572 u24 24),Z504⟩,⟨Z1406,Z5175,Z1406,Z1406⟩,⟨(R u99 Z2233 99),(R Z5742 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3054,Z6775,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4419 u127 127),Z7760,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1510 29),Z5310,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2396 45),Z5958,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6949,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7163,(R u1 Z91 1)⟩,⟨Z1124,(R Z4782 u72 72),Z1124,Z1124⟩,⟨(R u99 Z1847 99),Z5476,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6276,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z309,Z3857,Z7343,Z309⟩,⟨Z1322,(R (R Z4902 u72 72) u127 127),Z1322,Z1322⟩,⟨Z2037,Z5658,Z2037,Z2037⟩,⟨Z2962,Z6610,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z546 76),Z4218,Z7594,(R u76 Z546 76)⟩,⟨Z1431,(R Z5205 u84 84),Z1431,Z1431⟩,⟨(R u45 Z2299 45),Z5772,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6815,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4490,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5349 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),Z6006,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R Z6980 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z153,Z3632,(R Z7215 u24 24),Z153⟩,⟨Z1147,(R Z4804 u72 72),Z1147,Z1147⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5520 u127 127),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2754,(R Z6402 u24 24),Z2754,Z2754⟩⟩,⟨⟨Z360,(R Z3978 u72 72),(R Z7501 u24 24),Z360⟩,⟨Z1348,Z5092,Z1348,Z1348⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5701 u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2987,Z6680,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z605 76),(R Z4286 u84 84),(R Z7644 u24 24),(R u76 Z605 76)⟩,⟨(R u29 Z1470 29),(R Z5250 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z5808,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6837,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),Z4546,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5371 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2522,Z6062,Z2522,Z2522⟩,⟨Z3417,Z7042,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R Z7056 u24 24),(R u1 Z5 1)⟩,⟨Z941,(R Z4589 u103 103),Z941,Z941⟩,⟨(R u80 Z1644 80),(R Z5379 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2527 49),Z6080,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z164,Z3641,Z7222,Z164⟩,⟨Z1167,(R Z4817 u72 72),Z1167,Z1167⟩,⟨Z1936,Z5546,Z1936,Z1936⟩,⟨Z2777,Z6412,Z2777,Z2777⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3990 u72 72),(R Z7508 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,(R Z5114 u127 127),Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z5710,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2994,Z6690,Z2994,Z2994⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4314,(R Z7650 u24 24),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1481 29),Z5259,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2330 45),(R Z5818 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,Z6845,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7097,(R u65 Z31 65)⟩,⟨Z998,Z4666,Z998,Z998⟩,⟨Z1751,(R Z5410 u84 84),Z1751,Z1751⟩,⟨Z2574,Z6152,Z2574,Z2574⟩⟩,⟨⟨Z244,Z3735,Z7267,Z244⟩,⟨Z1195,(R Z4852 u72 72),Z1195,Z1195⟩,⟨Z1962,(R Z5585 u127 127),Z1962,Z1962⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6462 u24 24),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4046 u72 72) u127 127),Z7541,(R Z483 u12 12)⟩,⟨Z1388,Z5148,Z1388,Z1388⟩,⟨Z2182,(R Z5729 u103 103),Z2182,Z2182⟩,⟨Z3029,Z6753,Z3029,Z3029⟩⟩,⟨⟨Z724,Z4374,Z7695,Z724⟩,⟨(R u93 Z1498 93),(R Z5290 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R Z5852 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6903,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z7120,(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R Z4751 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6218,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3827,Z7327,Z293⟩,⟨(R u93 Z1286 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z5633,Z1987,Z1987⟩,⟨Z2893,Z6516,Z2893,Z2893⟩⟩,⟨⟨Z529,Z4165,Z7578,Z529⟩,⟨Z1411,Z5184,Z1411,Z1411⟩,⟨(R u44 Z2247 44),(R Z5751 u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u64 Z3059 64),Z6798,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4442,Z7833,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5318 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z5978,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3322,(R Z6959 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7178,(R u65 Z117 65)⟩,⟨Z1135,(R (R Z4787 u72 72) u84 84),Z1135,Z1135⟩,⟨Z1856,Z5489,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z6354 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z323,Z3874,Z7358,Z323⟩,⟨Z1329,Z5068,Z1329,Z1329⟩,⟨(R u56 Z2044 56),(R Z5671 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2970,Z6654,Z2970,Z2970⟩⟩,⟨⟨Z556,Z4246,Z7610,Z556⟩,⟨(R u76 Z1442 76),Z5217,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2313 109),(R Z5787 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3093,(R Z6823 u24 24),Z3093,Z3093⟩⟩,⟨⟨Z900,(R Z4510 u127 127),Z900,Z900⟩,⟨(R u29 Z1568 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6015,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,Z6989,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3454,Z7062,(R u1 Z10 1)⟩,⟨Z962,Z4602,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6094,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3679,(R Z7230 u24 24),(R u76 Z176 76)⟩,⟨(R Z1172 u24 24),(R Z4824 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1941,(R Z5563 u103 103),Z1941,Z1941⟩,⟨(R Z2781 u120 120),Z6428,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4006 u72 72),Z7514,(R u65 Z434 65)⟩,⟨Z1358,Z5122,Z1358,Z1358⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨Z2998,(R Z6719 u24 24),Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R Z7664 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5263,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R (R Z5827 u103 103) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3208 u128 128),Z6859,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7103,(R u1 Z37 1)⟩,⟨Z1005,Z4682,Z1005,Z1005⟩,⟨(R Z1760 u97 97),(R (R Z5417 u84 84) u127 127),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z257,Z3756,Z7284,Z257⟩,⟨Z1199,(R Z4857 u72 72),Z1199,Z1199⟩,⟨Z1966,Z5599,Z1966,Z1966⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6474 u24 24),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z491,(R Z4126 u84 84),Z7552,Z491⟩,⟨Z1394,Z5159,Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z5733,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3041,Z6766,Z3041,Z3041⟩⟩,⟨⟨(R Z746 u16 16),Z4401,Z7721,(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5297 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z5862 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3277 64),(R Z6920 u24 24),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7131,(R u65 Z69 65)⟩,⟨Z1114,(R Z4763 u72 72),Z1114,Z1114⟩,⟨(R u44 Z1832 44),Z5462,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2641 56),Z6244,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R Z297 u72 72),Z3847,(R Z7333 u24 24),(R Z297 u72 72)⟩,⟨Z1304,(R Z4884 u72 72),Z1304,Z1304⟩,⟨Z2001,Z5645,Z2001,Z2001⟩,⟨(R u113 Z2928 113),Z6548,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4190 u84 84),Z7584,(R Z537 u12 12)⟩,⟨Z1415,(R Z5191 u127 127),Z1415,Z1415⟩,⟨(R u44 Z2256 44),Z5759,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6803,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z830,Z4462,Z7846,Z830⟩,⟨(R u93 Z1535 93),(R Z5325 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2470 80),(R Z5983 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3326,Z6968,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3595,Z7202,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1140,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1140,Z1140⟩,⟨(R Z1870 u108 108),(R Z5498 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2726 113),Z6360,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3880,(R Z7489 u24 24),(R (R Z348 u72 72) u103 103)⟩,⟨Z1337,(R Z5077 u84 84),Z1337,Z1337⟩,⟨(R u56 Z2049 56),(R (R Z5686 u103 103) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2976,Z6662,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z593 76),(R Z4254 u84 84),(R Z7633 u24 24),(R u76 Z593 76)⟩,⟨(R u76 Z1449 76),Z5232,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2317 109),(R (R Z5795 u103 103) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3102 u108 108),(R Z6827 u24 24),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z906,(R Z4523 u103 103),Z906,Z906⟩,⟨(R u93 Z1582 93),(R (R Z5362 u84 84) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6030,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,Z7022,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7082,(R u65 Z20 65)⟩,⟨(R Z984 u84 84),(R Z4619 u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1723,(R (R Z5389 u84 84) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z6122 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,Z7242,(R u1 Z195 1)⟩,⟨Z1180,(R Z4833 u72 72),Z1180,Z1180⟩,⟨Z1948,Z5570,Z1948,Z1948⟩,⟨Z2785,Z6436,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4018 u72 72) u103 103),Z7519,(R u65 Z452 65)⟩,⟨Z1368,Z5139,Z1368,Z1368⟩,⟨(R u44 Z2151 44),Z5719,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3012,Z6727,Z3012,Z3012⟩⟩,⟨⟨(R Z693 u16 16),Z4345,(R Z7676 u24 24),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),Z5275,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z5835 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3265 64),Z6872,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R Z7108 u24 24),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4698,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1799 99),Z5437,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2602 113),(R Z6188 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3773,Z7310,Z267⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4865 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1970,Z5603,Z1970,Z1970⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6482 u24 24),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4142,(R Z7567 u24 24),(R u76 Z500 76)⟩,⟨Z1401,(R Z5167 u103 103),Z1401,Z1401⟩,⟨(R u99 Z2229 99),Z5738,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3049,Z6771,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z758 80),Z4414,Z7745,(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),Z5304,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),(R Z5872 u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6946,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z7150,Z88⟩,⟨(R Z1119 u24 24),(R Z4775 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1836 44),(R Z5472 u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z6270,Z2668,Z2668⟩⟩,⟨⟨Z302,Z3854,(R Z7339 u24 24),Z302⟩,⟨Z1315,(R Z4895 u72 72),Z1315,Z1315⟩,⟨(R u56 Z2033 56),Z5653,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2946,Z6558,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z543 76),Z4206,Z7591,(R u76 Z543 76)⟩,⟨Z1422,(R Z5197 u84 84),Z1422,Z1422⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5767 u103 103) u127 127),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3068 44),Z6810,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4478,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5341 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z5992,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3337,(R Z6976 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7207,Z141⟩,⟨Z1144,(R (R (R Z4798 u72 72) u84 84) u127 127),Z1144,Z1144⟩,⟨(R u109 Z1905 109),(R Z5507 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),Z6378,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3884,Z7495,(R Z352 u103 103)⟩,⟨Z1344,(R Z5085 u84 84),Z1344,Z1344⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5697 u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2984,Z6674,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z599 76),(R Z4274 u84 84),(R Z7639 u24 24),(R u76 Z599 76)⟩,⟨(R u76 Z1458 76),Z5242,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2321 109),Z5802,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6834,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z927,Z4534,Z927,Z927⟩,⟨(R Z1604 u127 127),(R Z5366 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2517 113),(R Z6054 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,Z7037,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7087,(R u65 Z25 65)⟩,⟨Z991,(R (R Z4647 u103 103) u127 127),Z991,Z991⟩,⟨Z1736,(R (R Z5402 u84 84) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6138,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,Z7249,(R u65 Z227 65)⟩,⟨Z1184,(R (R Z4848 u72 72) u127 127),Z1184,Z1184⟩,⟨Z1956,Z5578,Z1956,Z1956⟩,⟨(R u56 Z2796 56),(R Z6450 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z466,(R Z4031 u72 72),Z7526,Z466⟩,⟨Z1375,Z5143,Z1375,Z1375⟩,⟨Z2170,(R Z5724 u127 127),Z2170,Z2170⟩,⟨Z3022,Z6740,Z3022,Z3022⟩⟩,⟨⟨(R u80 Z708 80),Z4363,Z7691,(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),Z5280,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z5845,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6878,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R Z7114 u24 24),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R Z4726 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z5453 u127 127),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u113 Z2612 113),Z6210,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z272,Z3800,Z7321,Z272⟩,⟨Z1254,(R Z4869 u72 72),Z1254,Z1254⟩,⟨Z1974,Z5620,Z1974,Z1974⟩,⟨(R u56 Z2852 56),Z6504,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z510,Z4155,(R Z7573 u24 24),Z510⟩,⟨Z1407,(R Z5177 u127 127),Z1407,Z1407⟩,⟨(R u99 Z2235 99),Z5744,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u44 Z3055 44),Z6793,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z807 80),Z4422,Z7761,(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),(R Z5311 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2397 45),Z5962,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3317,Z6951,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3581,Z7165,(R u1 Z99 1)⟩,⟨Z1125,(R (R Z4783 u72 72) u127 127),Z1125,Z1125⟩,⟨(R u99 Z1848 99),(R Z5480 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2678 u84 84),Z6282,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z310,Z3861,Z7347,Z310⟩,⟨Z1323,(R (R Z4903 u72 72) u127 127),Z1323,Z1323⟩,⟨(R u56 Z2038 56),Z5661,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2965,Z6612,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z547 76),Z4226,Z7606,(R u76 Z547 76)⟩,⟨(R Z1437 u12 12),(R (R Z5207 u84 84) u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2300 45),Z5780,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3072 44),Z6816,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5351 u84 84) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6008,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3355,Z6982,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z157,Z3633,Z7216,Z157⟩,⟨Z1148,(R Z4808 u72 72),Z1148,Z1148⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨Z2759,(R Z6404 u24 24),Z2759,Z2759⟩⟩,⟨⟨Z366,(R Z3979 u72 72),(R Z7502 u24 24),Z366⟩,⟨Z1349,Z5096,Z1349,Z1349⟩,⟨Z2083,(R Z5706 u127 127),Z2083,Z2083⟩,⟨Z2988,Z6681,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4294 u84 84),(R Z7646 u24 24),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z5810 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,Z6840,Z3158,Z3158⟩⟩,⟨⟨(R Z932 u84 84),Z4547,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1637,(R (R Z5372 u84 84) u127 127),Z1637,Z1637⟩,⟨(R u49 Z2523 49),Z6070,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,Z7045,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3430,Z7057,(R u1 Z7 1)⟩,⟨Z957,(R Z4590 u103 103),Z957,Z957⟩,⟨(R u80 Z1646 80),(R Z5380 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2528 49),Z6082,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3671,Z7223,(R Z165 u12 12)⟩,⟨(R Z1169 u24 24),(R (R Z4818 u72 72) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,(R Z5550 u127 127),Z1937,Z1937⟩,⟨Z2778,Z6418,Z2778,Z2778⟩⟩,⟨⟨Z406,(R Z3994 u72 72),(R Z7509 u24 24),Z406⟩,⟨Z1355,Z5116,Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z5711,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2995,Z6694,Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4318,(R Z7661 u24 24),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5260 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R Z5820 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3205 u128 128),Z6846,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3496,Z7099,(R (R u65 Z34 65) u97 97)⟩,⟨Z999,Z4667,Z999,Z999⟩,⟨Z1753,(R (R Z5411 u84 84) u127 127),Z1753,Z1753⟩,⟨Z2575,Z6158,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3738,Z7269,Z247⟩,⟨Z1196,(R Z4853 u72 72),Z1196,Z1196⟩,⟨Z1963,(R Z5586 u127 127),Z1963,Z1963⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6464 u24 24),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4047 u72 72) u127 127),Z7542,(R Z485 u12 12)⟩,⟨Z1390,Z5152,Z1390,Z1390⟩,⟨(R Z2183 u108 108),(R Z5730 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3033,Z6759,Z3033,Z3033⟩⟩,⟨⟨Z741,Z4378,Z7706,Z741⟩,⟨(R u93 Z1499 93),(R (R Z5291 u103 103) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z5855,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3274 64),(R Z6905 u24 24),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,Z7122,(R u65 Z66 65)⟩,⟨Z1091,(R (R Z4752 u72 72) u84 84),Z1091,Z1091⟩,⟨(R u44 Z1829 44),Z5458,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6222,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3829,Z7328,(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z4880 u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1998 u35 35),Z5636,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u49 Z2895 49),Z6518,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4170,Z7580,Z531⟩,⟨Z1412,Z5185,Z1412,Z1412⟩,⟨(R u44 Z2250 44),(R Z5752 u127 127),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3060 44),Z6800,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z819 80),Z4446,Z7834,(R u80 Z819 80)⟩,⟨(R u93 Z1532 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z5980,Z2435,Z2435⟩,⟨Z3323,Z6960,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3591,Z7180,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1136,(R (R Z4788 u72 72) u84 84),Z1136,Z1136⟩,⟨Z1857,Z5491,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R Z6355 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z3875,Z7360,Z340⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨Z2045,Z5675,Z2045,Z2045⟩,⟨Z2972,Z6656,Z2972,Z2972⟩⟩,⟨⟨Z557,Z4247,Z7618,Z557⟩,⟨Z1443,Z5220,Z1443,Z1443⟩,⟨(R u109 Z2314 109),(R Z5788 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6824 u24 24),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z901,Z4513,Z901,Z901⟩,⟨(R u29 Z1569 29),(R Z5356 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z6016,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z6990,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3455,Z7064,(R u1 Z11 1)⟩,⟨Z979,Z4614,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6102,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3680,(R Z7232 u24 24),(R u76 Z182 76)⟩,⟨(R Z1173 u24 24),(R (R Z4825 u72 72) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,(R Z5564 u103 103),Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6430,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4007 u72 72),Z7516,(R u65 Z440 65)⟩,⟨Z1359,(R Z5126 u127 127),Z1359,Z1359⟩,⟨(R u44 Z2138 44),(R Z5716 u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2999,Z6720,Z2999,Z2999⟩⟩,⟨⟨Z671,(R Z4338 u103 103),(R Z7665 u24 24),Z671⟩,⟨(R u93 Z1487 93),Z5265,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z5829 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z6861,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7104,(R u1 Z38 1)⟩,⟨Z1009,Z4686,Z1009,Z1009⟩,⟨(R Z1761 u97 97),Z5426,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2586 49),Z6184,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z261,Z3763,Z7285,Z261⟩,⟨Z1200,(R (R Z4858 u72 72) u127 127),Z1200,Z1200⟩,⟨Z1967,(R Z5600 u103 103),Z1967,Z1967⟩,⟨(R u56 Z2841 56),(R Z6476 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z497 76),Z4130,Z7555,(R u76 Z497 76)⟩,⟨Z1395,Z5160,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z5735,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3045,(R Z6767 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R Z747 u16 16),Z4402,Z7725,(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5298,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),Z5866,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6921,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7133,(R u65 Z70 65)⟩,⟨(R Z1116 u24 24),(R (R Z4767 u72 72) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1833 44),(R Z5463 u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2646 56),(R Z6246 u24 24),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z298,Z3848,(R Z7335 u24 24),Z298⟩,⟨Z1307,(R (R Z4888 u72 72) u127 127),Z1307,Z1307⟩,⟨(R Z2002 u35 35),(R Z5646 u127 127),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2933 113),Z6550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4194,Z7585,(R u76 Z539 76)⟩,⟨Z1417,(R Z5192 u127 127),Z1417,Z1417⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5760 u127 127),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u64 Z3065 64),Z6804,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4466 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5326 u84 84) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2476 80),(R Z5984 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3327,(R Z6971 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R Z7203 u24 24),(R u65 Z128 65)⟩,⟨Z1141,(R (R Z4792 u72 72) u84 84),Z1141,Z1141⟩,⟨(R u45 Z1873 45),Z5500,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6362,Z2731,Z2731⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3881,Z7490,(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,(R (R Z5080 u84 84) u103 103),Z1341,Z1341⟩,⟨(R u56 Z2050 56),Z5688,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z594 76),(R Z4258 u84 84),(R Z7635 u24 24),(R u76 Z594 76)⟩,⟨(R u76 Z1451 76),Z5233,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2318 109),Z5797,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6829,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z907,Z4526,Z907,Z907⟩,⟨(R u93 Z1590 93),(R Z5363 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6034,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3393,Z7023,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7083 u24 24),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),(R Z4622 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1733,(R (R Z5392 u84 84) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6126,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,Z7243,(R u1 Z206 1)⟩,⟨Z1181,(R (R Z4837 u72 72) u127 127),Z1181,Z1181⟩,⟨Z1951,(R Z5571 u127 127),Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z6438,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4019 u72 72) u103 103),Z7520,Z455⟩,⟨Z1369,(R Z5140 u103 103),Z1369,Z1369⟩,⟨(R u44 Z2152 44),Z5720,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3017,Z6734,Z3017,Z3017⟩⟩,⟨⟨(R Z694 u16 16),Z4350,(R Z7678 u24 24),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5276 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R (R Z5836 u103 103) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6874,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R Z7110 u24 24),(R u1 Z42 1)⟩,⟨(R u29 Z1050 29),Z4702,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u99 Z1800 99),Z5438,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2603 113),Z6190,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z268,Z3793,Z7312,Z268⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4866 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1971,Z5606,Z1971,Z1971⟩,⟨(R u56 Z2846 56),(R Z6486 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z501 76),Z4146,(R Z7568 u24 24),(R u76 Z501 76)⟩,⟨Z1403,(R (R Z5171 u103 103) u127 127),Z1403,Z1403⟩,⟨(R u99 Z2230 99),Z5740,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3051 u127 127),Z6773,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 Z759 80),Z4415,Z7754,(R u80 Z759 80)⟩,⟨(R u29 Z1508 29),Z5305,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z5935,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z6947 u24 24),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7158,(R u1 Z89 1)⟩,⟨(R Z1121 u24 24),(R Z4779 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1838 44),Z5474,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2675 u120 120),Z6272,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z305,Z3855,(R Z7340 u24 24),Z305⟩,⟨Z1316,(R Z4896 u72 72),Z1316,Z1316⟩,⟨Z2034,(R Z5655 u103 103),Z2034,Z2034⟩,⟨Z2958,Z6562,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z544 76),Z4210,Z7592,(R u76 Z544 76)⟩,⟨Z1424,(R (R Z5200 u84 84) u103 103),Z1424,Z1424⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5769,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6812,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4482 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5345 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z5998,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3339,(R Z6977 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z147,Z3617,Z7209,Z147⟩,⟨Z1145,(R Z4802 u72 72),Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R Z5508 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),Z6382,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z354,Z3885,Z7496,Z354⟩,⟨Z1346,(R (R Z5087 u84 84) u127 127),Z1346,Z1346⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5699,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2985,Z6676,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4278 u84 84),(R Z7640 u24 24),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1461 u84 84),(R Z5246 u127 127),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2322 109),Z5804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z928,Z4535,Z928,Z928⟩,⟨Z1606,(R Z5368 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z6055 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3412,Z7040,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7089,(R u65 Z26 65)⟩,⟨Z992,Z4649,Z992,Z992⟩,⟨Z1737,(R Z5405 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6146,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3730,Z7251,(R u65 Z232 65)⟩,⟨Z1186,(R Z4849 u72 72),Z1186,Z1186⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨(R u56 Z2797 56),(R Z6452 u24 24),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z478,(R Z4038 u72 72),Z7527,Z478⟩,⟨Z1380,Z5145,Z1380,Z1380⟩,⟨Z2171,(R Z5725 u103 103),Z2171,Z2171⟩,⟨Z3023,Z6742,Z3023,Z3023⟩⟩,⟨⟨Z714,(R Z4366 u127 127),Z7692,Z714⟩,⟨(R u93 Z1495 93),(R Z5284 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z5846 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3270 64),(R Z6889 u24 24),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R Z7115 u24 24),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R Z4727 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5454,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6212,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z283,Z3811,Z7322,Z283⟩,⟨(R u29 Z1255 29),(R Z4871 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,(R Z5624 u127 127),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6510,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z512,(R Z4158 u103 103),(R Z7574 u24 24),Z512⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨(R Z2238 u108 108),Z5745,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3056,(R Z6794 u24 24),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4426,Z7763,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5312 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z5966,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,Z6954,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,Z7175,(R u1 Z100 1)⟩,⟨Z1132,(R (R Z4784 u72 72) u84 84),Z1132,Z1132⟩,⟨(R u99 Z1850 99),(R Z5483 u103 103),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6286,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z320,Z3866,Z7354,Z320⟩,⟨Z1324,Z5062,Z1324,Z1324⟩,⟨Z2039,(R Z5662 u127 127),Z2039,Z2039⟩,⟨Z2967,Z6616,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z548 76),Z4229,Z7607,(R u76 Z548 76)⟩,⟨(R Z1438 u12 12),Z5211,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2303 45),Z5781,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,(R Z6818 u24 24),Z3080,Z3080⟩⟩,⟨⟨Z883,Z4502,Z883,Z883⟩,⟨(R u29 Z1565 29),(R Z5352 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6010,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3357,Z6984,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z160,Z3635,Z7217,Z160⟩,⟨Z1160,(R Z4810 u72 72),Z1160,Z1160⟩,⟨Z1928,Z5537,Z1928,Z1928⟩,⟨Z2768,Z6406,Z2768,Z2768⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3982 u72 72),(R Z7504 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1351,Z5097,Z1351,Z1351⟩,⟨(R u45 Z2084 45),(R Z5707 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,Z6682,Z2990,Z2990⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4302 u84 84),(R Z7647 u24 24),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1474 29),Z5255,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z5814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3169 64),Z6842,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4550 u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5373 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2524 49),Z6071,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3422,Z7048,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z7058,(R u1 Z8 1)⟩,⟨Z959,(R Z4591 u103 103),Z959,Z959⟩,⟨(R u80 Z1649 80),(R (R Z5381 u84 84) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2529 49),Z6084,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3672,(R Z7227 u24 24),(R Z166 u12 12)⟩,⟨(R Z1170 u24 24),(R Z4821 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1939,Z5554,Z1939,Z1939⟩,⟨Z2779,Z6420,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),(R Z3998 u72 72),(R Z7510 u24 24),(R u1 Z408 1)⟩,⟨Z1356,Z5120,Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5712,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2996,Z6696,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,(R Z7662 u24 24),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R (R Z5822 u103 103) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3206 u128 128),Z6857,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7101,Z35⟩,⟨Z1003,(R Z4670 u127 127),Z1003,Z1003⟩,⟨Z1755,(R Z5415 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6170,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z249,Z3739,Z7278,Z249⟩,⟨Z1197,(R Z4854 u72 72),Z1197,Z1197⟩,⟨Z1964,Z5593,Z1964,Z1964⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6470 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4122,Z7543,(R u76 Z488 76)⟩,⟨Z1391,(R Z5156 u127 127),Z1391,Z1391⟩,⟨(R Z2184 u108 108),(R (R Z5731 u103 103) u127 127),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3034,Z6760,Z3034,Z3034⟩⟩,⟨⟨Z742,Z4386,Z7718,Z742⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨Z2381,(R Z5856 u127 127),Z2381,Z2381⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6906,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z7124,(R u65 Z67 65)⟩,⟨Z1095,(R Z4757 u72 72),Z1095,Z1095⟩,⟨Z1830,Z5459,Z1830,Z1830⟩,⟨Z2628,Z6226,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u72 72),Z3830,Z7329,(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1999 u35 35),(R Z5637 u127 127),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u113 Z2921 113),Z6540,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4183,Z7582,(R Z534 u12 12)⟩,⟨Z1413,(R Z5186 u127 127),Z1413,Z1413⟩,⟨(R u44 Z2253 44),Z5754,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3061,Z6801,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4450,Z7835,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5322 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R Z5981 u24 24),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3324,Z6961,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,Z7182,(R u65 Z125 65)⟩,⟨Z1137,(R (R Z4789 u72 72) u84 84),Z1137,Z1137⟩,⟨Z1860,(R Z5493 u127 127),Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z6356 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,Z3877,Z7383,Z343⟩,⟨Z1332,(R Z5072 u127 127),Z1332,Z1332⟩,⟨(R u56 Z2046 56),(R Z5681 u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2973,Z6658,Z2973,Z2973⟩⟩,⟨⟨Z564,(R Z4250 u127 127),Z7621,Z564⟩,⟨(R u76 Z1445 76),(R Z5221 u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2315 109),(R Z5791 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3100 u128 128),(R Z6825 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z904,Z4518,Z904,Z904⟩,⟨(R u93 Z1580 93),(R Z5358 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6018,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,Z7010,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7065,(R u1 Z18 1)⟩,⟨Z980,Z4615,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5387 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6118,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3682,Z7238,(R (R Z190 u72 72) u84 84)⟩,⟨Z1175,(R Z4827 u72 72),Z1175,Z1175⟩,⟨Z1945,(R (R Z5565 u103 103) u127 127),Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z6432,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4014 u72 72),Z7517,(R u65 Z441 65)⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨(R u44 Z2140 44),(R Z5717 u103 103),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3006,Z6723,Z3006,Z3006⟩⟩,⟨⟨Z688,(R Z4339 u103 103),(R Z7673 u24 24),Z688⟩,⟨(R u93 Z1488 93),Z5266,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),(R Z5830 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3216 64),Z6869,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7105,(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),(R Z4689 u127 127),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1762 u97 97),(R Z5430 u127 127),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2588 49),(R Z6186 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z3765,Z7307,Z262⟩,⟨Z1229,(R Z4859 u72 72),Z1229,Z1229⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6478 u24 24),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u76 Z498 76),Z4134,Z7559,(R u76 Z498 76)⟩,⟨Z1396,(R Z5164 u127 127),Z1396,Z1396⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R Z3046 u127 127),Z6768,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4403,Z7742,(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5300,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z5867 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6922,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7146,(R u65 Z71 65)⟩,⟨(R Z1117 u24 24),(R (R Z4768 u72 72) u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z5464,Z1834,Z1834⟩,⟨Z2652,Z6250,Z2652,Z2652⟩⟩,⟨⟨(R Z299 u72 72),Z3850,(R Z7337 u24 24),(R Z299 u72 72)⟩,⟨Z1309,(R Z4889 u72 72),Z1309,Z1309⟩,⟨Z2030,(R Z5651 u127 127),Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z6552,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4198,Z7586,(R u76 Z541 76)⟩,⟨Z1418,(R Z5194 u84 84),Z1418,Z1418⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5765 u103 103),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3066 44),(R Z6806 u24 24),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4467 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,(R (R Z5332 u84 84) u103 103),Z1552,Z1552⟩,⟨(R (R Z2482 u108 108) u128 128),Z5986,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3328,(R Z6972 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3613,Z7204,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1142,(R (R Z4794 u72 72) u84 84),Z1142,Z1142⟩,⟨(R u45 Z1879 45),Z5501,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,Z6370,Z2734,Z2734⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3882,Z7491,(R (R Z350 u72 72) u103 103)⟩,⟨Z1342,(R Z5081 u84 84),Z1342,Z1342⟩,⟨Z2067,Z5690,Z2067,Z2067⟩,⟨Z2979,Z6666,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4266 u84 84),(R Z7637 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1452,(R Z5234 u127 127),Z1452,Z1452⟩,⟨(R u109 Z2319 109),Z5800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6831,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z908,Z4527,Z908,Z908⟩,⟨(R u93 Z1591 93),(R Z5364 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z6035,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,Z7027,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,Z7084,(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R Z4643 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1734,(R (R (R Z5396 u84 84) u103 103) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z6127,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3725,Z7244,(R u65 Z221 65)⟩,⟨Z1182,(R Z4838 u72 72),Z1182,Z1182⟩,⟨Z1953,Z5572,Z1953,Z1953⟩,⟨Z2787,Z6444,Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4022 u72 72),Z7523,Z459⟩,⟨Z1370,Z5141,Z1370,Z1370⟩,⟨Z2156,Z5722,Z2156,Z2156⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R Z695 u16 16),Z4358,(R Z7680 u24 24),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5277 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R (R Z5837 u103 103) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3267 64),Z6875,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R Z7112 u24 24),(R u1 Z43 1)⟩,⟨(R u29 Z1051 29),(R Z4706 u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u99 Z1811 99),(R Z5442 u127 127),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6194,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z269,Z3794,Z7314,Z269⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4867 u72 72) u127 127),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1972,(R Z5607 u127 127),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6488 u24 24),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z502,Z4147,(R Z7570 u24 24),Z502⟩,⟨Z1404,Z5173,Z1404,Z1404⟩,⟨(R u99 Z2232 99),Z5741,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3052,Z6774,Z3052,Z3052⟩⟩,⟨⟨Z776,(R Z4418 u127 127),Z7756,Z776⟩,⟨(R u29 Z1509 29),(R Z5306 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z5954,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3283 64),Z6948,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,Z7159,(R u1 Z90 1)⟩,⟨Z1122,(R Z4781 u72 72),Z1122,Z1122⟩,⟨(R u99 Z1845 99),Z5475,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6274,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z308,Z3856,(R Z7341 u24 24),Z308⟩,⟨Z1321,(R (R Z4897 u72 72) u127 127),Z1321,Z1321⟩,⟨(R u56 Z2036 56),Z5656,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2959,Z6608,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z545 76),Z4211,Z7593,(R u76 Z545 76)⟩,⟨Z1428,(R Z5203 u84 84),Z1428,Z1428⟩,⟨(R u45 Z2297 45),Z5771,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3070 64),Z6813,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4486,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5347 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z6000,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,(R Z6979 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z148,Z3620,Z7210,Z148⟩,⟨Z1146,(R Z4803 u72 72),Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5516,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),Z6386,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z357,(R Z3911 u84 84),Z7497,Z357⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5700,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2986,Z6678,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4282 u84 84) u103 103),(R Z7641 u24 24),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1468 29),Z5247,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R Z5806 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6836,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),Z4542,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u64 Z1613 64),(R Z5370 u84 84),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6058,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3413,(R Z7041 u24 24),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7095 u24 24),(R u65 Z28 65)⟩,⟨Z993,Z4654,Z993,Z993⟩,⟨Z1749,(R (R Z5407 u84 84) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6148,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3732,Z7252,(R u65 Z233 65)⟩,⟨Z1191,(R Z4850 u72 72),Z1191,Z1191⟩,⟨Z1960,(R Z5580 u127 127),Z1960,Z1960⟩,⟨Z2807,(R Z6454 u24 24),Z2807,Z2807⟩⟩,⟨⟨Z479,(R Z4042 u72 72),Z7528,Z479⟩,⟨Z1382,Z5146,Z1382,Z1382⟩,⟨Z2179,(R Z5726 u103 103),Z2179,Z2179⟩,⟨Z3024,Z6744,Z3024,Z3024⟩⟩,⟨⟨Z715,(R Z4367 u127 127),Z7693,Z715⟩,⟨(R u93 Z1496 93),(R Z5287 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z5850,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3271 64),Z6890,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,(R Z7116 u24 24),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R Z4730 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5455,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2614 113),Z6214,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z3822,Z7324,Z291⟩,⟨(R u29 Z1260 29),(R Z4874 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1976,(R Z5627 u103 103),Z1976,Z1976⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6512,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z524,(R Z4159 u103 103),(R Z7575 u24 24),Z524⟩,⟨Z1409,Z5180,Z1409,Z1409⟩,⟨(R u44 Z2243 44),(R Z5746 u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u64 Z3057 64),Z6795,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4434,Z7803,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1529 93),(R Z5316 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z5974,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,(R Z7176 u24 24),(R u1 Z102 1)⟩,⟨Z1133,(R (R Z4785 u72 72) u84 84),Z1133,Z1133⟩,⟨(R u99 Z1851 99),(R (R Z5487 u103 103) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6350,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z321,Z3868,Z7356,Z321⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨(R u56 Z2040 56),Z5667,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2968,Z6620,Z2968,Z2968⟩⟩,⟨⟨Z551,Z4234,Z7608,Z551⟩,⟨(R Z1439 u12 12),Z5213,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2304 45),(R Z5782 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3082,(R Z6819 u24 24),Z3082,Z3082⟩⟩,⟨⟨Z894,Z4503,Z894,Z894⟩,⟨(R u29 Z1566 29),(R Z5353 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),Z6012,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3637,Z7219,(R Z162 u12 12)⟩,⟨Z1164,(R Z4811 u72 72),Z1164,Z1164⟩,⟨Z1931,Z5540,Z1931,Z1931⟩,⟨Z2769,Z6408,Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z3986 u72 72) u84 84),(R Z7506 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,(R Z5101 u127 127),Z1352,Z1352⟩,⟨(R u109 Z2110 109),Z5708,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,Z6683,Z2991,Z2991⟩⟩,⟨⟨Z618,(R Z4306 u84 84),(R Z7648 u24 24),Z618⟩,⟨(R u29 Z1476 29),(R Z5257 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R Z5815 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z6843,Z3183,Z3183⟩⟩,⟨⟨Z934,(R Z4551 u127 127),Z934,Z934⟩,⟨(R u80 Z1640 80),(R (R Z5374 u84 84) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2525 49),Z6072,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3424,Z7054,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31973 ok31973)
