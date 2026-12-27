import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28656 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107213926793244) (lf 90117) (lf 90117)) (node (lf 11142112669538808283150) (lf 8264952087519248678956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473473078771788) (lf 1130512367651176462) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16443662515) (lf 6789140486433576091660) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 14228414548) (lf 11476770955) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 9298023803242437673012) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 137999715860516) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 936826793724870670) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 116560313360530) (lf 112155421147152) (lf 116560313360530) (lf 116560313360530)) (node (lf 2056371) (lf 136352327729216) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 127553751547992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 936831191771381782) (lf 3440913) (lf 3440913))) (node (node (lf 1368227) (lf 639004) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 136355548954736) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930637) (lf 6125057697579801018376) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 8560226090190170095654) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335443) (lf 819744752982736926) (lf 1335443) (lf 1335443)) (node (lf 16174669997) (lf 11543363628) (lf 16174669997) (lf 16174669997)) (node (lf 8929188018558074372242) (lf 747682760227078164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 9002839847275296391180) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112161729912970) (lf 98959536390160) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968320663) (lf 9150666023434607001652) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1062940781927301158) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 7305649324896429572116) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 118209782145159) (lf 1080987063388209168) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 9150593979034708475980) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 1099008061853302892) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 8560036937906308562980) (lf 3473695) (lf 3473695))) (node (node (lf 3691372583) (lf 1135043453861691420) (lf 3691372583) (lf 3691372583)) (node (lf 127557309087880) (lf 1130504670667014152) (lf 127557309087880) (lf 127557309087880)) (node (lf 139104396091597) (lf 7674674271766769500168) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408225) (lf 8781587028970692018232) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 918841538447507508) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 136350985551916) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1130534358286712852) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618382004) (lf 1107962482066653196) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 86871016292486) (lf 810742494416699408) (lf 86871016292486) (lf 86871016292486)) (node (lf 66524816023605) (lf 8855401025763917086774) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338127) (lf 1130533261190987832) (lf 6510338127) (lf 6510338127)) (node (lf 1139548160517701820) (lf 7674728321559367811092) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1261038683465875464) (lf 918828887084204060) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12819292335) (lf 1117024657037197390) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 7674476113383164837896) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 8560172045895129923620) (lf 3359023) (lf 3359023))) (node (node (lf 7046897701) (lf 7527091324072197799966) (lf 7046897701) (lf 7046897701)) (node (lf 112713566560397) (lf 1130537656016338952) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 9076861008551869251592) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3178869) (lf 1044949469739286608) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10134560903) (lf 112161125417036) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 8265105211006091182126) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 1130534358420930582) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 7231862345302922264590) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10134659219) (lf 954862082686615568) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 12885540928) (lf 1007677) (lf 1007677)) (node (lf 942181) (lf 108862053744710) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 8707601875600417259542) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 918834384642424860) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953940565911115702338) (lf 136353669906516) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803301) (lf 6124985639985762959368) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 1062939679261392932) (lf 3195205) (lf 3195205))) (node (node (lf 11068532865973856059404) (lf 10603839518) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806735) (lf 76971719745548) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194665) (lf 7674512144379207122956) (lf 7584194665) (lf 7584194665)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 105564055535644) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 100067101294636) (lf 11745452175) (lf 11745452175)) (node (lf 12396716473473078755344) (lf 1130531059349127182) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9224480056519836713138) (lf 738667310608580620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 14362632278) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 963869282075787316) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019)) (node (lf 8121131065) (lf 1071934784022446094) (lf 8121131065) (lf 8121131065))) (node (node (lf 2080563219) (lf 1117004865827602448) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150015983770) (lf 1117004865827618892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 130852286480472) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 1044917583902081046) (lf 3408153) (lf 3408153))) (node (node (lf 3557138469) (lf 1117009263874179100) (lf 3557138469) (lf 3557138469)) (node (lf 13356277897) (lf 1130480481410842632) (lf 13356277897) (lf 13356277897)) (node (lf 110016824881924623630630988) (lf 738665111585325064) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293521) (lf 8781695105466144456742) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630585349) (lf 878300894926897196) (lf 4630585349) (lf 4630585349)) (node (lf 16107552940) (lf 116559775957036) (lf 16107552940) (lf 16107552940)) (node (lf 64327403610133) (lf 1130504671472320532) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 7674737324360576057356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25839664226315) (lf 123151744991248) (lf 25839664226315) (lf 25839664226315)) (node (lf 9076626847213796245654) (lf 136351522422836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1130537658029604902) (lf 6241820701) (lf 6241820701)) (node (lf 136905574121656) (lf 8707601874500905631764) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 963870385950048390) (lf 16107044880) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 131955086458956) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1099009161364930670) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 9076545771971115532324) (lf 3227943) (lf 3227943))) (node (node (lf 819750800901554310) (lf 774706002561171486) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980235) (lf 1130512367248523272) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 8781478916191355863048) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539297) (lf 1107986671322464312) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 8264961095818015064110) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 828747553654112278) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 6051198666989325418510) (lf 2023543) (lf 2023543))) (node (node (lf 783713206178758790) (lf 1080958476085461008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532537) (lf 123157516910646) (lf 532537) (lf 532537)) (node (lf 6375989279) (lf 1130538758749208632) (lf 6375989279) (lf 6375989279)) (node (lf 8389599297) (lf 8707800032884510294036) (lf 8389599297) (lf 8389599297))) (node (node (lf 1261056277933621256) (lf 1116987273641295900) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1441187619047702584) (lf 16643981390) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 9076428662987640897544) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 891802892078989348) (lf 3506485) (lf 3506485))) (node (node (lf 1333122668064718856) (lf 8855301933377975222302) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306960629957) (lf 1130481581190922252) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 6124958620587021942796) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3162487) (lf 9076861048134287851600) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11208351879) (lf 1080976073842098252) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 123156980039726) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 747687700647411739) (lf 6510288981) (lf 6510288981)) (node (lf 9150697582724241866934) (lf 8560027918612425900046) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 12080021520) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 116561118134336) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 8560036930209727168534) (lf 3449251) (lf 3449251))) (node (node (lf 10671546511) (lf 1080969471201902620) (lf 10671546511) (lf 10671546511)) (node (lf 14295867589) (lf 9150666042126304673878) (lf 14295867589) (lf 14295867589)) (node (lf 1117024664621465828) (lf 8707529810309797806088) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162439) (lf 8781695104366632828964) (lf 3162439) (lf 3162439))) (node (node (lf 15906218155) (lf 117658348077086) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929465358) (lf 1044920335097200652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 9076464693983683182604) (lf 132507192107241) (lf 132507192107241)) (lf 107213926793232)))) (node (node (node (node (lf 1597573) (lf 131954482479132) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 918828887218683948) (lf 16040452263) (lf 16040452263)) (node (lf 16175079633) (lf 1130534357884059662) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867061) (lf 9002749775282748817420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217805837) (lf 1117024657037197347) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 8265096207105371308084) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 828753601303609382) (lf 2056403) (lf 2056403)) (node (lf 8121032761) (lf 6051207677487115059220) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838921751) (lf 131948912164880) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 9150539935839179931724) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 138005219033176) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 9076843001849941131286) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565637) (lf 14362001436) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077637) (lf 1130484879457419272) (lf 15638077637) (lf 15638077637)) (node (lf 132507057873101) (lf 7231871349203642138632) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359063) (lf 7674737348549831868472) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 954870334929666092) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319253) (lf 85222083985428) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 8560226075896518934540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 43433863667727) (lf 229392) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953558581) (lf 7896125297933001785398) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 1130512370469748792) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 6789149498030877360148) (lf 2056427) (lf 2056427))) (node (node (lf 5972877333) (lf 774706000279355420) (lf 5972877333) (lf 5972877333)) (node (lf 4362592303) (lf 14227767374) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 1130538762775740532) (lf 7047274567) (lf 7047274567)) (node (lf 3408169) (lf 828752497295687716) (lf 3408169) (lf 3408169))) (node (node (lf 8486322024707295297670) (lf 94568603549726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 137997836812296) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 891787498916200456) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178857) (lf 891820484265033796) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 1130517865746268182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113038991888536552793096246) (lf 6051207674188580175886) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 44531361882121) (lf 810743593928343568) (lf 44531361882121) (lf 44531361882121)) (node (lf 136901614297269) (lf 9298276005921082507318) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297)) (node (lf 8121098337) (lf 9076861015148939018260) (lf 8121098337) (lf 8121098337))) (node (node (lf 1269907) (lf 1135002771930857500) (lf 1269907) (lf 1269907)) (node (lf 1581241) (lf 8855446078252865290324) (lf 1581241) (lf 1581241)) (node (lf 15503777959) (lf 6124958618387998687240) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 9076689887159191650340) (lf 3359035) (lf 3359035))) (node (node (lf 11611234443) (lf 8855355976573503766558) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 1130493675819008012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 8559928838321111941132) (lf 131407344877742) (lf 131407344877742)) (node (lf 3309943) (lf 1108015258624950360) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13356032135) (lf 117653516173347) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 9298276001523035996206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 1130504672546062372) (lf 778333) (lf 778333)) (node (lf 8121147509) (lf 6789149494732342476814) (lf 8121147509) (lf 8121147509))) (node (node (lf 3557007381) (lf 1008906378532012048) (lf 3557007381) (lf 3557007381)) (node (lf 1548443) (lf 8855446067257749012544) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 1130538759688732742) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 8560117995003019984918) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140077751713934) (lf 963882476215304220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 138552827412566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726091) (lf 6124994647185017716744) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 7305739406784581795878) (lf 3293511) (lf 3293511))) (node (node (lf 12684992653) (lf 131951999451166) (lf 12684992653) (lf 12684992653)) (node (lf 44535523155985) (lf 1071941932861472780) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194321) (lf 7231799293808627335180) (lf 16175194321) (lf 16175194321)) (lf 13086867472)))) (node (node (node (node (lf 1597575) (lf 1335324) (lf 1597575) (lf 1597575)) (node (lf 131404458746023) (lf 9150503889449974857772) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 698140415546802196) (lf 14430150867) (lf 14430150867)) (node (lf 112434676557187077582389300) (lf 828739303156154380) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112711552835717) (lf 16644595832) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418983) (lf 8855446060660679245876) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 1130517866820010022) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554745) (lf 8707538824106122330132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118209782145171) (lf 1135023662652096528) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 8855401037858544992332) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 7231871364596804927524) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 15033171996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557309087940) (lf 747672307484549128) (lf 127557309087940) (lf 127557309087940)) (node (lf 130307900154029) (lf 8707610875103090622472) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359067) (lf 9076689898154307928120) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 9150666019036560490540) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 1130531059751780372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461493) (lf 9076734909961325903884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81605370723245044590043142) (lf 819741997224149008) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 466999) (lf 963870381587415094) (lf 466999) (lf 466999)) (node (lf 16980353237) (lf 138001058037816) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 8560117993903508357140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3825377289) (lf 963857187447488540) (lf 3825377289) (lf 3825377289)) (node (lf 4228243487) (lf 1080987063388209230) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 6051162634893771505672) (lf 7986798663) (lf 7986798663)) (node (lf 3440941) (lf 9076626836764408348708) (lf 3440941) (lf 3440941))) (node (node (lf 3825524745) (lf 95668115193886) (lf 3825524745) (lf 3825524745)) (node (lf 59928551661581) (lf 1130533257969762312) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9076734907762302648328) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 1062957271447437380) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2617434119) (lf 1135012670153392192) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573461) (lf 1135002771931119662) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 1130531059885998102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775440087) (lf 8781325797102559870990) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1225023080250851336) (lf 1135002771930857488) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 136352328261814) (lf 9150503900445091135552) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305041) (lf 1130534361507938372) (lf 15101305041) (lf 15101305041)) (node (lf 1729450434685173824) (lf 7305649325995941199894) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 10478164998020038606868) (lf 963869282075574300) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 9150666041026793046100) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 8781289765007005958152) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440961) (lf 8781587017975575740452) (lf 3440961) (lf 3440961))) (node (node (lf 8633859947400709554314) (lf 963857187447881758) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806795) (lf 1130511268005314572) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856946257) (lf 6124985642184786214924) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391869) (lf 9076870070726705397868) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9195012228) (lf 1597518) (lf 9195012228) (lf 9195012228)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 1130512369127571492) (lf 680011) (lf 680011)) (node (lf 8121147497) (lf 828740402667782158) (lf 8121147497) (lf 8121147497))) (node (node (lf 117110136283283) (lf 954868679756480528) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 9150666030031676768320) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 1130533262801600592) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 882787996242837526) (lf 3211535) (lf 3211535))) (node (node (lf 1835200) (lf 1135019264605519900) (lf 1835200) (lf 1835200)) (node (lf 12027736546106338197510) (lf 9298276029010826690656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 675614716802023432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 8707691956389057855526) (lf 3457357) (lf 3457357))) (node (node (lf 8707709974640019669132) (lf 8264925065921484406828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1130493675953225742) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 8707538819708075819020) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 138551552344080))))) (node (node (node (node (node (lf 155653) (lf 98966985670684) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 98967589650476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396644407632502292496) (lf 936833944174329870) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577880275) (lf 7231862344203410636812) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 14228676692) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1044925283906158628) (lf 2056413) (lf 2056413)) (node (lf 66528440164409) (lf 8781587005880947834894) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 954862087049461892) (lf 954875276826345488) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 138551351017536) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 138004279394392) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 8560226081394077073430) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 963886874261880860) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 138554572243056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 6789140484234552836104) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178833) (lf 8707800042780114944038) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 918823944785068062) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817455) (lf 8265096202707324796972) (lf 16174817455) (lf 16174817455)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 9076626823570268815372) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 918828891447050372) (lf 100059182235664) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 9298239976024551850036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 1130533259983028262) (lf 6510321693) (lf 6510321693)) (node (lf 136905708437688) (lf 7674584206371291693076) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 819742003734659206) (lf 15033171984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 9298167931624653324364) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 16643981340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557309071496) (lf 882790748243132424) (lf 127557309071496) (lf 127557309071496)) (node (lf 139104396091565) (lf 828737104132898824) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440993) (lf 9076734934150581715000) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 98966985883700) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 1130537656821645332) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150688575524852891828) (lf 8781713105571002810380) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 95667109314694) (lf 918828887084204048) (lf 95667109314694) (lf 95667109314694)) (node (lf 466997) (lf 117659958689846) (lf 466997) (lf 466997)) (node (lf 6510338079) (lf 1071957876786708536) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 8560172037099036901396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1261056275651919880) (lf 963864884028997660) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292319) (lf 1135039055815114830) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 630578720528236552) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 8707745998485074772004) (lf 3408175) (lf 3408175))) (node (node (lf 7046733833) (lf 819741998834958366) (lf 7046733833) (lf 7046733833)) (node (lf 130305886871693) (lf 1107970729612066824) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 5460875833932270125068) (lf 132507192090799) (lf 132507192090799)) (node (lf 3195253) (lf 1062963868517204048) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208302727) (lf 112163272900684) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 1130537656955863062) (lf 6510288983) (lf 6510288983)) (node (lf 1117028513516142806) (lf 7305649321597894688782) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 12013707411) (lf 1008905279020367888) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 8855392024062220468288) (lf 516147) (lf 516147)) (node (lf 942183) (lf 138001997561926) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 8781388851895389683734) (lf 3219847) (lf 3219847))) (node (node (lf 10551960965571011592206) (lf 12214255644) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953868503918561476612) (lf 138552693194836) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145189) (lf 6789068426640514777096) (lf 16175145189) (lf 16175145189)) (node (lf 3227973) (lf 1071946878650351652) (lf 3227973) (lf 3227973))) (node (node (lf 11068532865973856010252) (lf 116558836432926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 43435743043599) (lf 85221547114508) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695761) (lf 666609716570521612) (lf 62129722695761) (lf 62129722695761)) (lf 3211649)))) (node (node (node (node (lf 1138821) (lf 112161125400604) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 8855301941074556616748) (lf 16040452267) (lf 16040452267)) (node (lf 15101206733) (lf 1062934733740933134) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 8560027917512914272268) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015777091751) (lf 1008905279020580916) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1130534359360454692) (lf 2056415) (lf 2056415)) (node (lf 66528306077785) (lf 1098956382189322254) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838659603) (lf 1135019264605519888) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 1135019264605536332) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 138004682096728) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1062931982679998486) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414894044026257412) (lf 14227767324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638077639) (lf 698136016694919176) (lf 15638077639) (lf 15638077639)) (node (lf 110016824881924623630630956) (lf 8560027915313891016712) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391829) (lf 9076861025044543668262) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 918828892922937388) (lf 1409392645) (lf 1409392645)) (node (lf 16107700398) (lf 8265105209906579554348) (lf 16107700398) (lf 16107700398)) (node (lf 64327135043605) (lf 1130511268542185492) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 8560181039900245147660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 25840603766799) (lf 131948911755280) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651826838) (lf 138550545711156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 1130538757541249062) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 8781388850795878055956) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851398) (lf 1135043453861691408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091053) (lf 136353133035596) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1130537662861443182) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7231952429390097743908) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981531652258) (lf 8264916051025648255006) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053954476615417994) (lf 936833943771676680) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 9076626821371245559816) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162467) (lf 8707908139066776682552) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 9150449847353957941294) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 1130504671606538262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440148023) (lf 6789068429939049660430) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 1116987273641295888) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120705081) (lf 9150666024534118629430) (lf 8120705081) (lf 8120705081)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431)) (node (lf 8389533793) (lf 1071938082557329428) (lf 8389533793) (lf 8389533793))) (node (node (lf 237595) (lf 11543085084) (lf 237595) (lf 237595)) (node (lf 1581247) (lf 16912449614) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 5460875831733246869512) (lf 16040911015) (lf 16040911015)) (node (lf 3522869) (lf 8560181053094384680996) (lf 3522869) (lf 3522869))) (node (node (lf 1333122668064702472) (lf 105563719991326) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 130305886822541) (lf 698139315498287116) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 6789041407241773760524) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3211639) (lf 1062977062656868440) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13355835527) (lf 1117004870861127756) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 9150666020136072118318) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 747687708499165220) (lf 8120901717) (lf 8120901717)) (node (lf 1117028512710705334) (lf 8781388847497343172622) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 864791188308672528) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 9150548936441364922432) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 7305739397988488773654) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 1116998268757737500) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 131955757547606) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 8781316786604770230280) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 9003074047650059616292) (lf 3211591) (lf 3211591))) (node (node (lf 12684992677) (lf 123155906297886) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 1130531059214909452) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 6051207673089068548108) (lf 132507192107217) (lf 132507192107217)) (lf 98966985670672)))) (node (node (node (node (lf 1138823) (lf 136352529055772) (lf 1138823) (lf 1138823)) (node (lf 16040583343) (lf 7822338316140471222316) (lf 16040583343) (lf 16040583343)) (node (lf 131956429430988) (lf 1098963530759962638) (lf 131956429430988) (lf 131956429430988)) (node (lf 66528305913909) (lf 747674509863337996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000833945388945089052676) (lf 16107462768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 8855392017465150701620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1130504672680280102) (lf 1728667) (lf 1728667)) (node (lf 8120901689) (lf 6789077440436839301140) (lf 8120901689) (lf 8120901689))) (node (node (lf 47832447049751) (lf 136347495546896) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 9298113888429124780108) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1062977065811017832) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9076861016248450646038) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436549) (lf 1080987063388209180) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027366537) (lf 698140414741495816) (lf 14027366537) (lf 14027366537)) (node (lf 132507057873069) (lf 7674593206973476683784) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424599) (lf 891813887195267128) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 1116999921515298860) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 9150593961442522431532) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 81372115566612) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 8707800028486463782924) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 81604190059559036492267526) (lf 774706000279355408) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3825655861) (lf 8265060179407863906358) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 936849887965347896) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 9076545763175022510100) (lf 2072701) (lf 2072701))) (node (node (lf 3825393673) (lf 810734797835190300) (lf 3825393673) (lf 3825393673)) (node (lf 4362592287) (lf 1080981565829988430) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 5239505895649074839560) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 8560118002699601379364) (lf 3424553) (lf 3424553))) (node (node (lf 3825524773) (lf 7895990176750040891422) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162629) (lf 1044920334828765192) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 936823495189987336) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211625) (lf 9076689904751377694788) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1543626759) (lf 918839888039215168) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025331) (lf 963865983540903982) (lf 134702591025331) (lf 134702591025331)) (node (lf 999917328870719638) (lf 85222218203158) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798700558169410289718) (lf 6789077437138304417806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1224988445433233416) (lf 1008901980485435408) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 136351656640566) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288977) (lf 1062957274601717828) (lf 6510288977) (lf 6510288977)) (node (lf 8121098305) (lf 6125057705276382412822) (lf 8121098305) (lf 8121098305))) (node (node (lf 1269899) (lf 11677319196) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 9150593983432754987092) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 6789041405042750504968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 936838888352776228) (lf 3391803) (lf 3391803))) (node (node (lf 15772000427) (lf 9150503881753393463326) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 1130494775330652172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 8781289767206029213708) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 1108019656671527000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 131954482479182) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002839869819446395028) (lf 136351119769646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 882795697320525860) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 8560036925811680657422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5704491029) (lf 1080963973643681808) (lf 5704491029) (lf 5704491029)) (node (lf 2056381) (lf 9150593972437638709312) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 138002668650576) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 8707691947592964833302) (lf 3195149) (lf 3195149))) (node (node (lf 15101075615) (lf 1008918473160097820) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 6789077433839769534472) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 7674674288259443916838) (lf 3342663) (lf 3342663))) (node (node (lf 15906349229) (lf 9298275992726942973982) (lf 15906349229) (lf 15906349229)) (node (lf 62128917192783) (lf 1130534357749841932) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177961) (lf 7674521151578461880332) (lf 16175177961) (lf 16175177961)) (lf 123156241842192)))) (node (node (node (node (lf 1204363) (lf 1597468) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 112161729380396) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130485979774369812) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582258228) (lf 8560117989505461846028) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 94567463469188) (lf 16912769148) (lf 94567463469188) (lf 94567463469188)) (node (lf 135801968418967) (lf 9150593965840568942644) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 137999850078246) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 6125057704176870785044) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100615985488007) (lf 14227767312) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 9150548943038434689100) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 7305658340891777351716) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 1117024657037197340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114362498449544) (lf 747682759421771784) (lf 114362498449544) (lf 114362498449544)) (node (lf 139104396091621) (lf 8781397851398063046664) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440987) (lf 936849883469054008) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 9298239971626505338924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 1062934734143586324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664330421) (lf 1044912086343942156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 81605370723245044522893318) (lf 918821190502694928) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8120639543) (lf 1008906378532208694) (lf 8120639543) (lf 8120639543)) (node (lf 16980353229) (lf 1044936279022436408) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 8707691946493453205524) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5972860937) (lf 1080950779503951900) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 1117015860944044110) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 6124949611188743929864) (lf 7986798631) (lf 7986798631)) (node (lf 3457325) (lf 7305793448880598712356) (lf 3457325) (lf 3457325))) (node (node (lf 7046897703) (lf 7896017198347805163550) (lf 7046897703) (lf 7046897703)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856929871) (lf 1044909887320686600) (lf 62129856929871) (lf 62129856929871)) (node (lf 3285391) (lf 1107993268392230980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 12886237248) (lf 4764917767) (lf 4764917767)) (node (lf 103916265447589) (lf 11677581358) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1062934734277804054) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440055) (lf 9076473702282449567758) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1225023080250834952) (lf 11677319184) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 136352328261812) (lf 112163071557696) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709958095056) (lf 1130537660042870852) (lf 123709958095056) (lf 123709958095056)) (node (lf 1729450434685042752) (lf 7674584207470803320854) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 10478164998020038606860) (lf 1008905279020367900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 9076437670186895654920) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 9002947946860493013028) (lf 3522881) (lf 3522881))) (node (node (lf 1417261) (lf 1008893184392675358) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 1130512367516958732) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211049) (lf 6789068428839538032652) (lf 7584211049) (lf 7584211049)) (lf 3416479))) (node (node (node (lf 1138699) (lf 1117009268907638868) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 864790089736650804) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 936838892849070116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147481) (lf 8560117990604973473806) (lf 8121147481) (lf 8121147481))) (node (node (lf 117110136283269) (lf 1116998268757737488) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 9298239982621621616704) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 1130534362313244752) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 8560172038198548529174) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 13690830876) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 136354475212896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 8707538817509052563464) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 8781478932684030279718) (lf 3490125) (lf 3490125))) (node (node (lf 1433647) (lf 9297942734051098345516) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 1130494775464869902) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 8781325796003048243212) (lf 7986913395) (lf 7986913395)) (lf 1335312))))) (node (node (node (node (node (lf 155659) (lf 107214463729692) (lf 155659) (lf 155659)) (node (lf 11142328850567594852366) (lf 7527091331768779194412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226540220432) (lf 1130517865209397262) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577880243) (lf 7305649320498383061004) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 1117010363385823267) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 8265060178308352278580) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 1130531060825522212) (lf 1810587) (lf 1810587)) (node (lf 8121131113) (lf 9076734911060837531662) (lf 8121131113) (lf 8121131113))) (node (node (lf 116560313360516) (lf 1008918473160097808) (lf 116560313360516) (lf 116560313360516)) (node (lf 2056363) (lf 1008918473160114252) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 129752774836312) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 8707800033984021921814) (lf 3490065) (lf 3490065))) (node (node (lf 1466531) (lf 1008922871206674460) (lf 1466531) (lf 1466531)) (node (lf 14027382981) (lf 138555109113976) (lf 14027382981) (lf 14027382981)) (node (lf 62129722466349) (lf 7231862342004387381256) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211601) (lf 1044926379995103270) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 1080971123556745246) (lf 1089541) (lf 1089541)) (node (lf 16174817453) (lf 8855392013067104190508) (lf 16174817453) (lf 16174817453)) (node (lf 64327403610181) (lf 828747553519894548) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 7674728317161321299980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112161729912964) (lf 105557411463184) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925158) (lf 131953475846196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 1071947981182058534) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933496) (lf 738671708655091732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 963857191810515078) (lf 1117024657037197328) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 123158993305676) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 1108015261108060268) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 8781397866791225835556) (lf 3309861) (lf 3309861))) (node (node (lf 100617059360903) (lf 16912449564) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 1130511267736879112) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 8560117987306438590472) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473761) (lf 1044936275599753272) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 963869287243235380) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 738675561106538518) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298262528114529304756) (lf 9076861010750892507148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95668115988618) (lf 954857684640038928) (lf 95668115988618) (lf 95668115988618)) (node (lf 8120639541) (lf 8855446061760190873654) (lf 8120639541) (lf 8120639541)) (node (lf 6376054863) (lf 1130534360702631992) (lf 6376054863) (lf 6376054863)) (node (lf 8389599345) (lf 936830092259754004) (lf 8389599345) (lf 8389599345))) (node (node (lf 1261056277933637652) (lf 1008900880973791260) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819226783) (lf 16107044942) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 8559919828922833928200) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 8781532974780047196196) (lf 3391797) (lf 3391797))) (node (node (lf 7046897673) (lf 8855256897381701435422) (lf 7046897673) (lf 7046897673)) (node (lf 130306155323589) (lf 1130538755527983112) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192058031) (lf 5534662810227242549260) (lf 132507192058031) (lf 132507192058031)) (node (lf 3277173) (lf 1107999865461997648) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355786375) (lf 954875276826345507) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 9150593962542034059310) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901719) (lf 1107970730551590934) (lf 8120901719) (lf 8120901719)) (node (lf 1117028513516142774) (lf 7674584203072756809742) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 14161191059) (lf 1116991671687872528) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 9150539929242110165056) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 1130531063107223622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 9076536757075279380502) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613777399830) (lf 105558351282204) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940561512599404548) (lf 8855446079352376918102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016101) (lf 7674512142180183867400) (lf 16712016101) (lf 16712016101)) (node (lf 3260741) (lf 1098968476817227812) (lf 3260741) (lf 3260741))) (node (node (lf 11611234469) (lf 8855401012569777553438) (lf 11611234469) (lf 11611234469)) (node (lf 61028197523471) (lf 76974069055500) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194641) (lf 8559955859918876213260) (lf 7584194641) (lf 7584194641)) (lf 3244417)))) (node (node (node (node (lf 1204357) (lf 112163272884252) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 16174948557) (lf 1130533258372415502) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867123) (lf 8707601870102859120652) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42333143965709) (lf 15033720928) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015777091735) (lf 12080234548) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 1130537657895387172) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 8781695092272004923406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691241495) (lf 13690830864) (lf 3691241495) (lf 3691241495)) (node (lf 4362575925) (lf 13690847308) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 138005084799064) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 1071939182068957206) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499013) (lf 1080981565829988380) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382921) (lf 1130481580922486792) (lf 14027382921) (lf 14027382921)) (node (lf 110016382146554406048989228) (lf 8781388844198808289288) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424597) (lf 7674728341350577111096) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 918841537910636588) (lf 2483134469) (lf 2483134469)) (node (lf 16107700396) (lf 8855401020266358947884) (lf 16107700396) (lf 16107700396)) (node (lf 102762089264516544363790356) (lf 1130512368053829652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028053) (lf 8781541968785162420236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43432789811215) (lf 136347495137296) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 1130511270958104632) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 9002749779680795328532) (lf 2072827) (lf 2072827))) (node (node (lf 1543675913) (lf 16643981328) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 138552156323916) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 1108016360619688046) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 7305739405685070168100) (lf 3326247) (lf 3326247))) (node (node (lf 1035923583015338118) (lf 8855211861385427648542) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 7674728314962298044424) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195235) (lf 8781695115361749106744) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543577607) (lf 864791194952532022) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 1130511268676403222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798705064518622167126) (lf 666610816082149390) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 44531361898509) (lf 1135001672419213328) (lf 44531361898509) (lf 44531361898509)) (node (lf 991289) (lf 9298239977124063477814) (lf 991289) (lf 991289)) (node (lf 15101321375) (lf 1130517868833275972) (lf 15101321375) (lf 15101321375)) (node (lf 8389533761) (lf 8707908119275567382548) (lf 8389533761) (lf 8389533761))) (node (node (lf 253979) (lf 864786790262095900) (lf 253979) (lf 253979)) (node (lf 12953559225) (lf 9150548947436481200212) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 5534662808028219293704) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 8707755005684329529380) (lf 3359031) (lf 3359031))) (node (node (lf 3154485291) (lf 918821190637289502) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1130484879725854732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436268718) (lf 7674485122781442850828) (lf 131957436268718) (lf 131957436268718)) (node (lf 3252619) (lf 1099005860212703320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 13691543628) (lf 11208417415) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 9298239972726016966702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967257) (lf 1130494776941264932) (lf 8120967257) (lf 8120967257)) (node (lf 1112522164304265398) (lf 9002749776382260445198) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1946329107) (lf 918834384642424848) (lf 1946329107) (lf 1946329107)) (node (lf 1548467) (lf 9298122889031309770816) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1098987171132375110) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 7674674279463350894614) (lf 3514795) (lf 3514795))) (node (node (lf 12819095695) (lf 12885426204) (lf 12819095695) (lf 12819095695)) (node (lf 13758931077) (lf 9298276023513268551766) (lf 13758931077) (lf 13758931077)) (node (lf 7449976939) (lf 9002677715489687502856) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 9076861023945032040484) (lf 3227975) (lf 3227975))) (node (node (lf 11611185293) (lf 9150666011339979096094) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412365) (lf 1062934733606715404) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194349) (lf 6124994649384040972300) (lf 16175194349) (lf 16175194349)) (lf 112161125400592)))) (node (node (node (node (lf 1204359) (lf 138549404860444) (lf 1204359) (lf 1204359)) (node (lf 16040452239) (lf 7896125292435443646508) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 1130537656418992142) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7231952416195958210572) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017446539126980612) (lf 16107724912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669463) (lf 116560312827956) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1130511269750145062) (lf 2056395) (lf 2056395)) (node (lf 66527500640313) (lf 7674521155976508391444) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 100615985488019) (lf 638992) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 116561923440716) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 9076870023447705403414) (lf 3473693) (lf 3473693))) (node (node (lf 810742502000967812) (lf 1117015860944044060) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15637979273) (lf 738675560167014408) (lf 15637979273) (lf 15637979273)) (node (lf 139104127639757) (lf 747672310840082440) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227993) (lf 8560181064089500958776) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9463472261) (lf 1135014320024813612) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 137998642118676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641074869) (lf 8781587004781436207116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 81605370651179753903570950) (lf 783713199668314128) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 66524279136309) (lf 112162400469046) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 1130517868027969592) (lf 16980386013) (lf 16980386013)) (node (lf 8389566573) (lf 7674674278363839266836) (lf 8389566573) (lf 8389566573))) (node (node (lf 5972877321) (lf 918821190502694940) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 1117010363385823310) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 5460866824533992112136) (lf 7986864231) (lf 7986864231)) (node (lf 3457321) (lf 8707691955289546227748) (lf 3457321) (lf 3457321))) (node (node (lf 2617548809) (lf 8264925058224903012382) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 1130531058946473992) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 8560226073697495678984) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309929) (lf 936856480538820676) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617368583) (lf 954868685058244672) (lf 2617368583) (lf 2617368583)) (node (lf 99517816152213) (lf 1008901980485697582) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 137998776336406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538391) (lf 7674521152677973508110) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10035389073414974177288) (lf 1080959575597105168) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136902151184565) (lf 138550679928886) (lf 136902151184565) (lf 136902151184565)) (node (lf 12986944728738600517712) (lf 1130533261996294212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8120967233) (lf 6789140491931134230550) (lf 8120967233) (lf 8120967233))) (node (node (lf 10478020865789331144716) (lf 864790088797028380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 9298167936022699835476) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 639585919782993928) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 9298077834343338311710) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 828747552983023628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 5534689831825006821388) (lf 62129856946281) (lf 62129856946281)) (node (lf 3187075) (lf 9076861061328427384936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 136352529055822) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 138550143057966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 1130511269615927332) (lf 778323) (lf 778323)) (node (lf 66528440393817) (lf 7305739393590442262542) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5704687637) (lf 12214255632) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 9298167925027583557696) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1130531063778312272) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 9076626829067826954262) (lf 3244301) (lf 3244301))) (node (node (lf 1573022) (lf 1080976068271767580) (lf 1573022) (lf 1573022)) (node (lf 12027736550504854511682) (lf 9298240000213807661152) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 7305586267904576503816) (lf 16040943819) (lf 16040943819)) (node (lf 3375437) (lf 828753596807315494) (lf 3375437) (lf 3375437))) (node (node (lf 15906218125) (lf 136350046027806) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412305) (lf 698140415144149006) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177937) (lf 675616915825278988) (lf 16175177937) (lf 16175177937)) (lf 131954482479120)))) (node (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 963864884029276204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 738675560972320788) (lf 16309215443) (lf 16309215443)) (node (lf 112434528969722038816768052) (lf 8707691942095406694412) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112159649513604) (lf 16913031292) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015642742935) (lf 9298167918430513791028) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 1044926383417786406) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 6789140490831622602772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118208171532423) (lf 1080981565829988368) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 117661435084876) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 1071986464089030764) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 7674593222366639472676) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 1135039055815114780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476048404616) (lf 1130494775062216712) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949)) (node (lf 3318163) (lf 8560226100085774745656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 819754099167117364) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 131952938975276) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1130533258775068692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 1062926485121859596) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96217938911371) (lf 1116979577059786768) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543157) (lf 12214452278) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 1130531062167699512) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 8781478922788425629716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5973155861) (lf 10603446300) (lf 5973155861) (lf 5973155861)) (node (lf 12953575599) (lf 1135030259721961550) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663)) (node (lf 3506477) (lf 7674728330355460833316) (lf 3506477) (lf 3506477))) (node (node (lf 7046750217) (lf 8264952079822667284510) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856700463) (lf 1071931485487562760) (lf 62129856700463) (lf 62129856700463)) (node (lf 3309935) (lf 9076861041537218084932) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447573) (lf 8265096203806836424750) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 1130533258909286422) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775308983) (lf 6125057700878335901710) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1204243) (lf 918833285130780688) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 1080969471202017344) (lf 516157) (lf 516157)) (node (lf 843877) (lf 1130538759554515012) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 738672808166719510) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 1080962874132037660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 131955623329876) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 5534689829625983565832) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 9076734923155465437220) (lf 3547567) (lf 3547567))) (node (node (lf 11068316684945203691532) (lf 1116979577060179998) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806791) (lf 936833944040112140) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913489) (lf 7231790286609372577804) (lf 62129856913489) (lf 62129856913489)) (lf 3506557))) (node (node (node (lf 1006739467) (lf 1135023665269669972) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508503) (lf 7822284277342989189172) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1130517866685792292) (lf 1827037) (lf 1827037)) (node (lf 8121147449) (lf 8781478919489890746382) (lf 8121147449) (lf 8121147449))) (node (node (lf 98966046916740) (lf 1135012667535654928) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466539) (lf 131954281152576) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1130537660848177232) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 9076680872263355498518) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 116553870327836) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 138553498501216) (lf 15503909063) (lf 15503909063)) (node (lf 68726792478797) (lf 8781325793804024987656) (lf 68726792478797) (lf 68726792478797)) (node (lf 3539277) (lf 8560181054193896308774) (lf 3539277) (lf 3539277))) (node (node (lf 25841409253391) (lf 95669054717996) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418129) (lf 828747553117241358) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 9076473701182937939980) (lf 16577896691) (lf 16577896691)) (lf 1597456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 137998239465486) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 7674584201973245181964) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 1135024764781297750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 112162266251316) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027)) (node (lf 8121131097) (lf 1044913185855569934) (lf 8121131097) (lf 8121131097))) (node (node (lf 1237015) (lf 1080976068271767568) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 1080976068271784012) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 138004547862616) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 9076734915458884042774) (lf 3522833) (lf 3522833))) (node (node (lf 1351717) (lf 1080980466318344220) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 698134917183275016) (lf 15637995717) (lf 15637995717)) (node (lf 68726792233005) (lf 7674584199774221926408) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244369) (lf 8707908129171172032550) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 10940039198) (lf 872488965) (lf 872488965)) (node (lf 12886327468) (lf 9150539918246993887276) (lf 12886327468) (lf 12886327468)) (node (lf 48933972254741) (lf 828743703551475732) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 882782498684698636) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 116553869918224) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9298276004821570879540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1130534359494672422) (lf 8389369941) (lf 8389369941)) (node (lf 136905708339384) (lf 8560027921910960783380) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 963870386419851410) (lf 1135039055815114768) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 9150666036628746534988) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1130538762238869612) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 9002758795676143108132) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 7527046288075924013086) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 891797947497889800) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 8707691939896383438856) (lf 139104127590573) (lf 139104127590573)) (node (lf 3514795) (lf 1071957873766629432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 1135006073083625524) (lf 13221798021) (lf 13221798021)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 1130494776001740822) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040562678857908) (lf 5534689832924518449166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 95668115988614) (lf 1008900880973791248) (lf 95668115988614) (lf 95668115988614)) (node (lf 8120639541) (lf 9150593966940080570422) (lf 8120639541) (lf 8120639541)) (node (lf 6376054815) (lf 1130537659237564472) (lf 6376054815) (lf 6376054815)) (node (lf 8389599329) (lf 8560226080294565445652) (lf 8389599329) (lf 8389599329))) (node (node (lf 1261056277933637640) (lf 1080958476085461020) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1581121) (lf 1135043453861691470) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 8707493781512778776584) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 7674737337554715590692) (lf 3424565) (lf 3424565))) (node (node (lf 1333096278577676296) (lf 100066161770526) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 130306155323533) (lf 698136016963354636) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436268774) (lf 6051171644292049518604) (lf 131957436268774) (lf 131957436268774)) (node (lf 3309941) (lf 9076843033735778336848) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10134610055) (lf 954875282128011340) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 9298167915131978907694) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769429) (lf 1130538756467507222) (lf 66526963769429) (lf 66526963769429)) (node (lf 1117028513516011702) (lf 738668410120208398) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12013723795) (lf 1135006070465789968) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 9298113881832055013440) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 1062958374113345606) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 6789149499130388987926) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399822) (lf 954868679756480540) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940565910645915652) (lf 123159664394326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081641) (lf 666607517547266056) (lf 16712081641) (lf 16712081641)) (node (lf 3293509) (lf 1107975676206186532) (lf 3293509) (lf 3293509))) (node (node (lf 11611234445) (lf 9150548917749667250206) (lf 11611234445) (lf 11611234445)) (node (lf 100948774286038799349235726) (lf 137998105247756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584161873) (lf 8707529812508821061644) (lf 7584161873) (lf 7584161873)) (lf 10938974224)))) (node (node (node (node (lf 1335429) (lf 10939383836) (lf 1335429) (lf 1335429)) (node (lf 11745419407) (lf 105564659515436) (lf 11745419407) (lf 11745419407)) (node (lf 132506252353741) (lf 1071941932995690510) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727597867093) (lf 8781388846397831544844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217707533) (lf 15033983072) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505339063) (lf 7896161325630509187124) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 1107975678689460260) (lf 1728715) (lf 1728715)) (node (lf 8121032793) (lf 9076861011850404134926) (lf 8121032793) (lf 8121032793))) (node (node (lf 5838725143) (lf 117653516173328) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 8265096220299510841420) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 135250333057112) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 8707908120375079010326) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 1117010363385823260) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995657) (lf 698139315229851656) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091627) (lf 6789149491433807593480) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539285) (lf 8707746009480191049784) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 94568939372588) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1130517865612050452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 936825694213242892) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43433863553039) (lf 138546786828304) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 105565330604086) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 891813891691561016) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 9076536755975767752724) (lf 2056435) (lf 2056435))) (node (node (lf 3825393685) (lf 16912449552) (lf 3825393685) (lf 3825393685)) (node (lf 4362592311) (lf 1117009263874179150) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 1130538762373087342) (lf 7986815079) (lf 7986815079)) (node (lf 3375401) (lf 7674674287159932289060) (lf 3375401) (lf 3375401))) (node (node (lf 1035927981061849222) (lf 9297933719155262193694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 85221278679048) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309923) (lf 9076861034940148318264) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 1135007172595253302) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740197) (lf 8265060175009817395246) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 891797948437413910) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798705064518622167094) (lf 8781316789903305113614) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 44531361898505) (lf 11543085072) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288719541) (lf 131953610063926) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 138001863344196) (lf 14967038111) (lf 14967038111)) (node (lf 8389402689) (lf 9076843000750429503508) (lf 8389402689) (lf 8389402689))) (node (node (lf 1302683) (lf 1008901980485435420) (lf 1302683) (lf 1302683)) (node (lf 1581245) (lf 117661971955796) (lf 1581245) (lf 1581245)) (node (lf 16577781927) (lf 6051171642093026263048) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 8781541981979301953572) (lf 3424567) (lf 3424567))) (node (node (lf 11745468587) (lf 7896125284738862252062) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 738675560435449868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436235950) (lf 639588118806249484) (lf 131957436235950) (lf 131957436235950)) (node (lf 3277175) (lf 1108013059601662040) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13355901063) (lf 13691805772) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 131953073193006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987498068) (lf 828752501791981604) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2039929) (lf 9076536752677232869390) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509587) (lf 100060793061392) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548459) (lf 117660629778496) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 1130537660177088582) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 828744800714293270) (lf 3547567) (lf 3547567))) (node (node (lf 14966579343) (lf 112155421147164) (lf 14966579343) (lf 14966579343)) (node (lf 14295801989) (lf 136353804124246) (lf 14295801989) (lf 14295801989)) (node (lf 16040960235) (lf 6051207670890045292552) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 7231952430489609371686) (lf 3260743) (lf 3260743))) (node (node (lf 15906218149) (lf 9298239963929923944478) (lf 15906218149) (lf 15906218149)) (node (lf 62127843434573) (lf 1130533258238197772) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194345) (lf 6789077436038792790028) (lf 16175194345) (lf 16175194345)) (lf 112163272884240)))) (node (node (node (node (lf 1335431) (lf 138551552344092) (lf 1335431) (lf 1335431)) (node (lf 131403384971431) (lf 8265060173910305767468) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 1107970730014720014) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582389332) (lf 7674674273965792755724) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 112711552835723) (lf 16644333688) (lf 112711552835723) (lf 112711552835723)) (node (lf 100617327796375) (lf 117659824472116) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 1130512369261789222) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 675621313871790100) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118208171532435) (lf 1117009263874179088) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 8265105227498765598796) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 6789149506826970382372) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682631049378) (lf 1135030259721961500) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638077577) (lf 1130493675550572552) (lf 15638077577) (lf 15638077577)) (node (lf 139104127639725) (lf 8560036922513145774088) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277145) (lf 8781541992974418231352) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 123156845821996) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 1044920335634071572) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 9002947933666353479692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81605370723237347941498886) (lf 810734797835190288) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362543159) (lf 954863182198456374) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 101165472350264) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 828743701202665492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155863) (lf 86866653331484) (lf 5973155863) (lf 5973155863)) (node (lf 4228309023) (lf 14362001486) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 5534653800828964536328) (lf 7449927751) (lf 7449927751)) (node (lf 3391789) (lf 8781478931584518651940) (lf 3391789) (lf 3391789))) (node (node (lf 7046750245) (lf 9150368773764572102686) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162573) (lf 1062934733338279944) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 8707800026287440527368) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3244397) (lf 1044942872669519940) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764852231) (lf 963875884313002048) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573477) (lf 1116988373153202222) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 1044920335768289302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775538359) (lf 675618015336906766) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1225023080250851340) (lf 1116988373152940048) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105565532897460) (lf 918839882334961728) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321425) (lf 1071964473856475204) (lf 15101321425) (lf 15101321425)) (node (lf 7584096321) (lf 7231862349700968775702) (lf 7584096321) (lf 7584096321))) (node (node (lf 10478164980977407000588) (lf 918833285130780700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 8559928836122088685576) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 8707800041680603316260) (lf 3408193) (lf 3408193))) (node (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 1130504670935449612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211053) (lf 6051198665889813790732) (lf 7584211053) (lf 7584211053)) (node (lf 3219847) (lf 9076897090125446414440) (lf 3219847) (lf 3219847)))) (node (node (node (lf 139273) (lf 1335374) (lf 139273) (lf 139273)) (node (lf 9002857885867424645268) (lf 8264961099116549947444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 891802896575283236) (lf 778315) (lf 778315)) (node (lf 66528440393785) (lf 7674674275065304383502) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801187861) (lf 105558351282192) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 123158187999296) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 1062963871671484496) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 7305793441184017317910) (lf 3162383) (lf 3162383))) (node (node (lf 1835166) (lf 1117004865827602460) (lf 1835166) (lf 1835166)) (node (lf 12027664488512300269574) (lf 131956428636256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 7674521149379438624776) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 8560118003799113007142) (lf 3391821) (lf 3391821))) (node (node (lf 130303739076749) (lf 138549069316126) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434513) (lf 738675560569667598) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175145169) (lf 8559964867118130970636) (lf 16175145169) (lf 16175145169)) (lf 138549404860432)))) (node (node (node (node (lf 1597579) (lf 810737553727979550) (lf 1597579) (lf 1597579)) (node (lf 12953444525) (lf 1008900880974069804) (lf 12953444525) (lf 12953444525)) (node (lf 14430134419) (lf 1130493676355878932) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187076642734132) (lf 8781478918390379118604) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 918828891447050372) (lf 86863432089616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322647) (lf 123157382692916) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321741) (lf 1130531060959739942) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 7231862348601457147924) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118209782210711) (lf 14362001424) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 8855446073854818779212) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 747687704002871332) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 16107044892) (lf 1368103) (lf 1368103)) (node (lf 127556637982856) (lf 828747552714588168) (lf 127556637982856) (lf 127556637982856)) (node (lf 132507057823917) (lf 7305739390291907379208) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375457) (lf 8707800052675719594040) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 864790095440904244) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 9298276000423524368428) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 1071941933398343700) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513076) (lf 1071933684510818316) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 783713206178758790) (lf 10603446288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 116560447045686) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 1062950677531951160) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 9002839851673342902292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5973155849) (lf 819749693805658140) (lf 5973155849) (lf 5973155849)) (node (lf 12953575583) (lf 15033172046) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463)) (node (lf 3522861) (lf 882795692824231972) (lf 3522861) (lf 3522861))) (node (node (lf 3825508361) (lf 98966650126366) (lf 3825508361) (lf 3825508361)) (node (lf 130305886871749) (lf 1098963530357309448) (lf 130305886871749) (lf 130305886871749)) (node (lf 110620845065368920025317422) (lf 8707908112678497615880) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3482023) (lf 9076861042636729712710) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 112155421147171) (lf 9597689991) (lf 9597689991)) (node (lf 134702859493557) (lf 116559910174766) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426882133) (lf 1071941933532561430) (lf 66526426882133) (lf 66526426882133)) (node (lf 135805995245751) (lf 6789140487533087719438) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675923) (lf 98961281417232) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1116998268757852224) (lf 499755) (lf 499755)) (node (lf 876645) (lf 1130517868967493702) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 8560027923010472411158) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 12080021532) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9298276022413756923988) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 6051198663690790535176) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 1044925280483475492) (lf 3178821) (lf 3178821))) (node (node (lf 11068532857727317475340) (lf 1134993975838097438) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 1130517865075179532) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211025) (lf 7305577262904345001996) (lf 7584211025) (lf 7584211025)) (lf 3539325))) (node (node (node (lf 9597722763) (lf 1135023667417153620) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 9150449850652492824628) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 90170356072484) (lf 1810643) (lf 1810643)) (node (lf 66528440295513) (lf 9002839848374808018958) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 116558232961156) (lf 12885426192) (lf 116558232961156) (lf 116558232961156)) (node (lf 1466523) (lf 9298276011418640646208) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 1130538760359821392) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 891795195497594902) (lf 3408145) (lf 3408145))) (node (node (lf 1351843) (lf 136347495546908) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 9298276037806919712880) (lf 14430036103) (lf 14430036103)) (node (lf 68726792478765) (lf 9076473698983914684424) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359055) (lf 936839987864404006) (lf 3359055) (lf 3359055))) (node (node (lf 61026049777679) (lf 7527082324569524437036) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 1130511268139532302) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547)) (lf 94568939094044))))))
set_option maxRecDepth 524288 in
private def p28656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x434a1c1c54306b21a6c79781b91e3a06040d7865d07051f0e30c87c31eba3d4c33d892c8f873d4c3e18f1d03723cbc09a8edb052a430a3e1c54303021f0c0d7508b9eba1a0c49647c38526434230ccf571e8e43ec33780511ea604fc797869b0d3a43d47ae8f5b1e3a14e486784430bf61ad43b587710fae1e743e187d10c2e18643288423084a10a411e827f1e7a3a8c76d8045211543ee7a38f5706f243ec79750fd8866099432150fba1ea3c7429e8f53218643e60288279026a04ec76d8ea3052a0d447ae82db219e110c13287711eb61e7433a85fb0fa2194287bc03d0102079c04d50f58a8a437e82287bd9db604d47a943799e8e01441aa81b91e3a06042a281ad219a437c0fd8f590ada14dc1bc87710f3a1ef42eb85bea1e7145c2b450f18ade16c2877c293035d43b62fe8664a1d742c42d650d3a1a63cba874c7050e39439e0eb8308a1cb0e1c79e50e3827e3d4a870c02908b1437e866820f1eb20f9473250dd8a8a411286bd0d71e39436e3ed90d98f42135286bc54521ab06040d750d3a08a04d476d50d19ea604fc79750cf86aa14e4221837aa19b084482150cb8bf61942864c1f103ce0c22863c1331db543161328102a1870d4416c50b58ee242d42ac50c189120f3285fc79d0e561ed40d190bd8ab242ee0fd85d3045542e627c85c8a16f07d41e5809ea16b1e743da50b3852a3d72858c4f90c7911661a98511084a0d9a22bc457090e1162857c41908a942b62fe85250a0142ae2138366a1530d440ba42ab8a7211241bd42a985520bd415550a78c7a08dc2db50a58f9a1bea851c00d0012048a334c009024909de2fe86990cd109ce13b82ed04e51f8e03887e28f97139432687ad0fae1f2a095c03500f2004c04f41278256005409342bd857a191a327c52f0a0e17ec2ac87b10faa1f2432750a182fe00fc0ca4647859a0b2453f464181c203f22dbc64709d619022d9c5b709d216ca573c40b09660f5a39dc7bf0e751846308861315cd1cfe3ae873ea13f14a40ce509d8ade172203fc07f0135426e1448308a1330d04151509781c2049284ac4e90b91424e1fb90929d0f1a447435093815e16f4741509187ee0ffc1fe8b04a11f023c4b9508d84b203f2845c0e10205422603f80be8cd701fc04f46678cce13cc3355087830206c62a781b0a10b030c0e8807f03f1420e1ab84b109660dc23a7c7d30e9d420633286630542114a83fc29508a541f60a9809ca0f7106c30450798ed641de3eb87c2a0eb01fc0605073830607440115071977e19d45d7506f802e1402836c53d20d70d541bc506986aa01741bd47c58f761f12833c2330611419602280fea0c706042a58500a0c3152c03181ac91cf4184473860f11c14186308861312311e263ce8788a0bf1da43c1503f802a40fa82eccc7047e310a3c6c7d30f19180e28086af0c061262016c17b005a142c0c5505b8a7e15a21b2c35306c90dd61aa83748ed31f543b45059890a125c1e750558d5e415282bc3530a120d9282ac5ff0931414e31d86be814b038407f40a18142002c0525051896e0da41e7504f829a0cdc0868164a09b053419c80b102cd1ba631b86270a01113622686e90e3d412e5bb86c516f51b0657b8b770d9a2df2082c4bb0d81040635686bf0d8217f428f8500800b040400681048007001400183b501251b8e0bf80390a4e098c0cd46e1800e1b8c370504780de411a824c7a30e171f4c385504786b2113c2a68382a08b060414881aea08706042a281aca08314642b4503f8036030281ec23906113f1e31a86a49f8b08cc152497782d225dc05f4fa39f8a3e6c7ce867f1f453f167e28fc10d063f1a7e2c6950d023f124bbc01b024925264658977011e252281dc0e1025140e61ab817f008e008a372c6e50f8d40de6088c0f09311c8e39187b2a06b1e743b347238fae1c8a819c169018940c60718308a04b05a4812408782a6021a817c20d040e0c22816c08d011e251a3cbc7bb0f2d40ae25784a3146940a652086c71485409e3758720a04b030400d8122a04715bc2e350218a9e06ba80fc0e7024540760708122a03712dc21b50198a9a405e1ac8382a02b0d642a88382a02706042a881b0a02312cc20583ce8deb1f3437a477f8fc21dfa3dbc7cd0f6d403e2fe863c8e9712cc1e746ef8dde1d2a3f2c7cd0fc9403625a832920171ab436050098fae1d823f1c551035d1e4e3db87cd0ec51e463f087908f031c143d046eb8dd61e0239bc7db0e6d1b663b086e30fc61b62374c6e90f251c963b3879d0e49401e3a387d30e253f8e2728fe30ebd40163b087d70f65400e0a78153018140062a385c69fff139c3324ffd89e613e42e34ffb89ce13a42e34ff98e2e1f727fbc5470cc93fd617e821c9fe7060c0c283089fe3002c0604fef8dd61c0c06b47118eae1c163ed87108ddb1bb438247458fb61d127f6c35b06ba12627f5c31d095e3f827f4c41708991eae1198727839e0c9c18445cf829612bc0ac45cd8faa1c9a063c5cd09e2173a062c0c50026031a3adc6ef0eb51b7e36f87ab09c91d063f087409fcf106421c47d98fb61f627f2c05f01811c6e3f0871a9fc71f543d547178dda1c5a7f0c14b0116056c7efc0d714331c443ed86fe91973f7c50c808d11953f7e045809112113f761d383cc964f3f7459383ed16813f761f983f916113f6e2bc83030931) (q (ReplayFast.packedGroup 6 0x3fc616d872784561c9c11647ab80c201e221fc22b045a08661a087aa842f3c7421f8ff0835f018c0c090610a96085c10c81ae9fe3013475187d1806e19360318078887f013478e8063030201247a38531226244b47ae8ff10ee21e743da87d11ea6110c21f864c9fe301348968f5d00c601247a3853106aa0dec15584411db60a447f851319e5e04f47a9512f8d1e3d4a896c06321dd1cb63aa872ca24b0ea41e941af835e0a14184511d807601e288bc05f204301e400580c29b0f01846c3443f852210fa326c1af0a963d642ed855909c219327f8c04d1b0f04a400680788f7b17f4336420d83020a84810407b9fe201e2026c0491b0e0714797807b00a201347a3407b8092361c0de8f1d038a3cbc03d87e30f7901ee0248d87037a3c740c081c51e5e3d1c1aa8531222e11041bd876d0f9a1bec03d8ea31ea604d476d829100da411480e81a90a96057c0fd820f1eb239941f28077017101ee6c380491e8e14c41aa911708820dec3b687cd0df606f478e8181038a3cbc63e8c7b224a3b6c148806d208a06a42a581fb041a083c7ac8e6507ca01dc05c80b702be01ec03e90a3203e44b288bc0491b0e3d1c0de8f1d030207147979117052201b40d781a90a96083c88e8f591cca1db41f287cd0df601246c381bd1e3a01b40c081c51e5e0a440d4820f1cca08340fd8c7d18f6049c094815f0036003407380b9019644b670390c9013544ae0c082930a9e06aa894c1090169449e0c081af035a0a148175125825a361a877c18121dd1e2e3ed878aa1fb1a6487e50ab86a6142485551238e220d22027c355009d415682a849901d21082890c1f5045942e685c866286cf0d4c1b340838ae6020a88fc329061106c60368181054206c288ec20f0422399486b8f588fc706043f1511b8962136a027c44506f50136027804d03023c72026c04f009a3c7476d87e385221f8a889c06b202d436e86d878aa1fb17f429290fca1df153c877510180e2405287dc4cf08b5437e1a38174a18f1444215861ca117057c09246f78faa1bda3dcc7cd0f713d560b481248ea3002c84542878fc21d441744049850e01240328d8700de1ef21bcc3510459012614380491eaa3d1c1aa8379218e0184031805f1db63c74732853d21f63d4c222837b0ee21e74395817d06a20b6413c81a303f607fc86f822aa1f714f4337869b0d3a3d4c7ae8f5b088a433c2fd827f21f5431e7aa828706f23d1c6c391131e3a14f4863866f0d361a747a98f5d1eb60e0c22185fb2201431e7aa82871e8e444c78e853d1b0e0de4024911700ce39947a990c702761dc4751879d06a21f4416d82d921f2099413c8f5d1eb6110c2fd86750ca144661938274a18f3d4c7a390cf21ae3d747ac85410bde431a88bc7bd1b0d43460be827921a20b3c0d181fb044d44562fe8662a227361c03687bca1670f9488590d686f30de4797806121663b6a1bcc3791b0d444607f836901390de6797837900da06e478e50d78a6e0f94835443f82623b6a143c2871b0e3d541c7843ea18706043f147618cba0aa221fc2871b0e3d547a387610cde443434d869d1ea63d747ad8539088617ec21f8edb21ba3c7402e9101219d10fe29c835500b60aac3b8879d0fa2194413c827f21ad10ee21d847f087d42ce09b8f528f87197422b47619e8e0d541438d871eaa44348888edb21ba3c7402e853d072a3d4c79e8079001a009401b90b31d460dec213876b0ee21f5c3ce87610fa20d9c27090c304f20a543e18f5ca2233d4c887c131220942ce2208443216604a2886cf2f1ea604f4882510b816e4426852876ca20f15042b451059d46440e01b8078a1ff00d403c428780ee0a1a87dc77121fe194287cc29505b143d61a890f702ea0b6c16c834321cb09741288308a1c715b42c64fe38ada3f8a86fc5ef1eb14346144828f2191431e2b4851b0735422e0b480c08c33083c8214379a18e3cba143cf55050e137427083790cde18647ae90e31e5e1a7487a8f531eb63c742888f3d009e0e1c8818f468c3343441bcc50306f2150c1c385691e7a17cc2878f5686f318641bc8f1d03723cbc8458f46810708240f4808303b1422e7ae804f09c213747a990cf08861dc43ce87d1211609e4861508b9ea61f0e33d86508c330de478e81b91e5e13742a087c31eae14342878f5b1e7a17f41c38f531e8e43e433243798a8a0de430c90df1e5d18668458f5286f315140c081af0f860a4c7ab8f2f0a1e43941bc438380a2433a146c60106110a1e7aa83830a2e186433790d11eba438c797869d1ea63d6c2fd90f51e3a05f429d85f3050e3cf488283871e8d0a1e63e8c7b06a600a422c842521f604d43b386b31db61e743d787c709ca18742b5823d0b5e07cc0f4835105ae0a1c1468308a20b186486890e31e5e43d478e8f5d0a76013c34e8f5b0bf63d4c3379103a19e110c880c7710f3a1f4432650d18d36434230cc3830a2e44042a18618a2030e0c3e18f5d1e8e014429c90d30a8a3c740dc8f2f0be63d4c86787710f3a1cac861817d04f2068c0fd835104551eb63eb87ad09c9194e29c8355055611243b8865321ff1e743e850d38a2e18623e1c5170a8218662f9856887073d5c30c87c30cde0e0c7ae90d31e3a06e4797869d1ea63d6c2fd86b521ca43ee014842508b2185c372c6e50ecd1f263ea87c8a1a718642a18f53027e) (ReplayFast.packedGroup 6 0x3d0e1f090170a923d8a001c06500923d0c001910300ca43fc02a817d1e8a450476f8ea722b2382a8a0c0550a6645040668deb229704c46eb5141a29614241a89140a29741848a651418ebe402437b87b30ab2174c11581fb017242f60af81748007019488180029d57099421a400380ca43fc1a9805502fa42f41f080ed202e15247558e0f00624184066807d000542f687f805502fa422c29985092282033403c8dd706a2003483081290ebe402413c85cd0f6642f40d151418a1243fc06e835100f2375c0069061024a1d7c804815f0dee1ecc85e80b8a117456c70540dd86a601f47ed802f01ba1d7a7a2c3e1202e152475581311dc53d0e1c4806500923d0484580652282019487f8e03019a019487f8e0300fa14cc02a8079001a0494094815f04f202d437b90a50f621ca40d181fb03fe3d141a8822b0ba617b42ac85051e8544d602a817d07120194024914b20aa455c89a90ff1c16456c8aa8edea2b700bc8a88423084e3a9c01b80a4a2a30d4c066807d076a03748a8513580f200dc284853303763a7483090090f6644d28acc03100fa0ed48a951579e8206ec795515580fa00bc1da915322063a9a8a9c35301be109c00391518ebe0d8a845d103227a3b5a06ec6f7000e02d406e908aa29f04dc76f514d9fb6375a8a5c3e101da405c2a481bb1e6d45262588436a28f12c424c514589660f32792c3e1202e1524792409f875a0ecc04f914383ea3d827b4c15f016903b61f090170a923da2001c75f0ec6001c37a80ed000545061f090170a923d12812c07d005e40923b3c0b70ece0d8a887d10f1d3a04c4798513f9db23b5c6f583df00ae01f41da9045a08a02da89ece9f02623cfa7edc02f1fb5432e337869b1cde09fc865513b8a220d9a89cc109016544de2698402a26b179c2ac510f825e04dc752510d85d60ab2882c50d0d6a187a86ec5330a7a3d2a86bc1371e9142fe2248f669dcb3b742218ee4a173121c26d50ad8a821a5c88a5025a04a3f6a84fc48f079d423603187da9ea311142238f50a10300bc7ed840320f71d4c3b1506d9bd6111470450559e623d7c0dd8f1e9e9f0f841ef8f4ea0a731dc63c8498a09b015c1ef8dff1e32404c03e80b5208b1be485290090eda13761b284dd20d54096003875ea0471d9c05a50139bfe0ed478c4ffd9e560ed47004fe18a6241aa3c4c7890f693f6e1da90569ebb1aa42fe86a69eb73d2409e8ea09eb300ac21383b506c53d4e1068e6e9e8f3ff433149778a7e408a3f0c3df07ba39aa3edc2110faf152c0d647d59fda41523e9c54f21011f3e2a387bc8f9b0c6c7f047bf807a3d623ddc5472171194e02d86528c9f19cc32747af80ce25da3d3c06720491e763588fda8f37017c03c479986ae42b2155c35505550af61a382bc8ef7038c846475d8d5a414a0acc14b02b1059e0a681668d6f1aac35b418b82f6062a0adc14b02b505760a5815c82ab052c0aa41578296055a1b0c35306c10d8e1a9836282cb05340b24163829a058a0d1c17d03450dee1aa837a86ef0d541bb47198eba1c62383c75d0e0d1d563d3877a8e1b1e9c38646e78eaa1b9a3b8c79d0ee11de63df87788e6b1efc39a47038f7e1c0a3a3c7d30e8d1cce3e9873285d31f6c17447778fb61dda36ec7e10db91d363f0874c8f0f1eec3e747538f9a1e1a379c7d70de5001e3ea800689cb1ebc272447b8f3611ea36ec79908f50ba63a982e8800f1b7400346e78dce001a79ec53d00ba0f7c8354f2f80ae435a78ec06121fd39960bf909e98fb1abc83d4c7b80ba41b2082c6ad02091f1e264904c8e4f01b482246098d5e18220ecc18303b106b60c081ac835706040d543ab86b60eaa0cec17f0339066e0bf819a832f05fc0cb419982fe06620d4c18103510dc61ab83708af31ac42bc46bf8d5a1afa35ec6ad0d791aee35686ba8477061411d442186ba10820cac17f032905c60a781708d871ab4361420d80da083230cc06d21b9020e0c18082817701a430c405980e2404a026c05700ba3972024c0491e8e02ec026805900c2015c39345bf88321142024c5bf009a016403080490fc644323a8c5d30b8d0126026805900c20124393ce650ea201e2024c059208e3d7478e804903763cbc02683891e7a3d4c03080550e4e44123b3c6f70ebd1c9e02485090a66013402c806118f631f48308427217e1d9c13c807906a21e7485182d70f6a1f1c0b5823d0ab2174c39382531eb617ec30e50bf80921424299817d20c21d9c1a890be8b7f443c7a944df89be16fa887c05900921a5433f868b1e5e3d747ad844f0a9a0a5413b50c58846431276dc25906113a8e0318181041e06b202ccf53009a0164031910f1db5016676d8f1d1ea604c475180590176013401b913380ca01e2898c5d50ab144be03e80b6a0c300c48554f5981fa3d5e00d809a817702ec89780489c0f15bc2d640bb809a01242aa80bb1db61cae03086fb80f20a7e01d839884a30a7c0b58122842f00dc3d540bb80923d1c7a9853106aa01342aa8445026204dc1bd8ea31e5e1dc401b879d00f21ed41cc8015017615642838f5b0866431205dc04d1ea604c4751803700f2017c73280491e8e14c41aa844506f61db43e686fb0ee21e7439581371e5e0d4410b817d18fa31ec2e985e1045608b47ab81fb03ea068c7038279021a01f416b80bb04a21c9c1f282131eb1))) (q (q (ReplayFast.packedGroup 6 0x1a2c00383991e523c9c1a890fd21f23a6c0988ed281db03b47af80491e7a1dcc396853d00ae0dcc337891d06a20b6416d8279034607ec0ff822b044e0e641938357007601e463f8c811ec6005c2f686850cf23d947b385fd0a4a43442a381f90aee140248ec1bb1e6103b602483df06e619bc1cc803b0f561a3c6428c831dbe111409b8f33121e03340988e0b21ea3a9a06ec04901ba3c8478d8f1f00ca0e24792901281bb012400180ed01ba3d7c48e8f4900ca3d0a48ece6d1dba3d2403290ff1c12033448e40dd9e3a03740668e0881db01540be80490d1e3d2c032838901da43fc03c8f411c16422c012803700fa0ed476f91531d4d001e79080071e3d3d6683d840481bb3c7c736806100aa05f47af8e091e923d0c06e4e6d9e920e2479f40078d2a3c5a001c04900060e3c1ca800717ee2fe472e8e671cc63984026853d08063944222837b0ed61dbc80487870262392401b8079002a04dc72f85cb1b8e43d4865869d1cd9172e01783b508b20d8c8628e6c880714f40308f1d0f56371c0068025006e0ed40948e4904f2109c1b1875f0b9a1da40d18c7b03f61f8429f85ef0b96427411582290aee0d3c0fc40b398f6417c201400780060e541c78049000e3c6c78f8f1907be015c2048ed3088a0ddc3b690a50ea63ab46ff803521fe004c09b8f1706a205e40ba80b301391bde2138e9a8813018478e87ab1bfe003401280cd024a057c82640078006012402a800707be3cf43b5876d201242943a984090dee3ab4704803521fe3c7400980151dba027c7ac8f6b81fe026c21181f51ed60d827accea51eb200c42f983651ed7143c7b04f599d4a443c018835106ca08b428791429d5b033481246f78092102479e876f0f2e1db43a990a50ed6402429e83df00aa0e5437b8f59019a3ab401b80790026005483580fd01fe027404d8423075a07d41b0850f0a223b847b584450c6a2cd2835cdeb20da04dc70084d308de108c212810304ca3842756c04900aa3cf43b590090eda42943a9876f0f2e10241ca83df0a7a1bdc7ac80cd0de23a442228131221e134c23784251d5a1a7459a50558bde416a7acc04907be40947ac803700f2004c7fe809d075a44da7fed06d121d3da61a88e009eb3012437890811d233a44018842706c60eb41d9812b03ea3b82378d14b0de11bde3b9872d0eda1d4c852876b201201540308f1d0f56003401280370252116413c81a303fe3d3406686f69e9b116481286f79bae384470784270a3217bc82d83630d3a04f47fe46f19bd63d64748440980923cf43b787970eda429402a83951e7e07cc0668e03006a43fc78e80151dae1114378846f081244f2378c4d31e7d07ce1ca8f3f00920f7c0f990811dad07ce0308f1d0f56380c006807d1ed20492085c5190a821a5c2b4400780060e3c7a48007006a3c7476c90ff0026005486b8f2d06a204c475080ff013a05e40ba84b7099a136a059c4cd0966136a003c003071e0e5479d83531e9201540be80491c0a033403e802f076a02cc76c81f306a2042c7a785ef045a08ac0ed81fb012a1bc437b9139000d042e76c8049121e134c201878502161b820f9ced9026e3cb2059c3b5005e01f4066805502fa01843d5800d006e0494750815f084e0d8c8a8875f0ec63d3c37b86f50bde02cc04a81fb03b608a2001c1f31cce07cc00180491e9a0e62812c07d076a02d4201902382be3d462688176957314242ac491d80aa24740848ab89e9b00ec78f8f5f1e92437402a83df1e7a41543b6876906a201e485287b1002644d47b090b71c12033403e80b703f607fc11585ed1ec52ae61a9805502fa409248ec07d20463f6a0f9c003073200ec0f98e5d1cc6437402687ab1ca201e400a8e63088a0dec3b78797009204c472484d30f1311bc204c42301fd101e4ec810d157107ce0018399007601240f98f211e360f7c02b853120d61da43d891351e461eac7698407019a37fc0fa83cb0255101e8408f1a83e7000c1cc803b009243748a081f31e960f7c03c8013002a018476f8445121e0334705813122223a9a0f9c03b009201e4009801500c2101c1ef8f4f1db207cc0668131216907ce63c8c7706a204c485a84d30bce07cc7a69135076e10220f9c5ed123a08ac11681111ea2073c10981f3213623ca394c4b50d75101e0248407019a42ec3c48131216a3cf4222876f0ed21e5c3d8846f084644d407f8728a16b38148888ea08f133b643c48f3d0a0a178c85a50bb89a60122394cea9216e375a203c35100aa01243948f3d0eda1dcc85287530e5a134c20385d30bc608ac0fd80b70172068c03e810d0f1337ac85b8ee08e530d440248ed909a604c4750872922223812394c04900fa243c02a8111021e02d437b90a50f061ca420390bb034510263c48408a283000c1cc803b22823ccc03c8061229d4506001804922820f7c0dd8f2ca283000c1cc803b00f2018400990dd009206ec7968ed51e7a11143b487b1121e033470090b71e6a44d628285e30ab144a60309096a10311144874003809201941c480031cba3c847928f1f202743fc6ff80cd09a63c646ff90132101000e1c480650092000c7348e610a66142487f8dc71fb640243d985590bba39ac7a2c549202d000e0be838900ca012402a913500063d7c79f83531e8643fc70480cd00fa3f6c01780dd0ebe3b7437b9129000d) (ReplayFast.packedGroup 6 0x6523f0c55103591f5e0f283088fa304d47e8479789a205e23c4c039033111ee3c6847a8f07149c0cd476780c60d32396c47d08a9140e28e819887a3109c1b3437780721eaa10cc5450a3a43540d6819b043206621bac529033500ae2818f8b211a3f6403183d11d1e0ddc7df80571e5e0f943b5876d201242943968e4500fa00ac7e480cd016e07ec8218fd51fb631d47de402b9fa2140c7c583931f7a0dd4768872d1c8a00ac1e88e8f211a3f641bb8fbf1e5e1dac80490ab072e3f52396c5031f16018c87f45378a5206621bbc5031f16018c1bb838d0a063e2c8468fd906ea3b441e88e8f1f920f840668389071e3ef47e88fd520c20ed42ee8f588a073f441ba8ed107a23a3c29b8fd5072a3ef40188427072e0e3c7e48fbf1e7a1dac804836706c6140c28a83b51eda391401c85cb83da066229bcfd106ea3b440db8f6d00721eac0988f12880300e40ca43759fa200dc1ba87ab1e250dd601b864d1f1610047df8065071e0dd47ea4401806e19347c5853d0802013c3b9872d0ede1e5c03c801506a2041c1b98457088a0f4474780530a6e172c0d181fb03fe08ac7ec84110bde3f247ea83df036e1a3c59a8f6d0dc61a7a2e5c4d1006e09e416c866f0f1114de20084df86a205e2200c1371f5d0f4602f83d100be01e42008f8b00be002c0128039006e3db47688515036e3f541c783971fa23efc7e4842706ce1d7c3b48c7b07ba030c10a8fd88803017c107902087af017c1a643d1a23a3ef21bbd0ff1c890dd60db8f6d069b00e403c421b87a212041eb41af84361f5a06fcee5088a42fa001c343054d000600180630002037c80a8e6281bf00040018063009201e4012803b006a00dc7308dc71c920ed43ed8e6b0fc214dc733842706c61d7c3b48375009e110c7a98e50809f016c02740dd8c42140205cc5fb08b219443c387648003000c031804901ba0e3c2a28395035a07ec87f8001019a440c03c8e051c06382406f8dd7004a0f7c29b8f2f084e1dac3b690090f720d8c1b383fd09bd000600180dd00c643fc2a281ad03f60e541c7804901720f7c02b87670802172c0008e0900fa0ed401790448003018c2a281ad03f643fc1ef85cb00ae1e0c8368deb179e2f441bb876b0eda402485280b7026200046eb84591c2204dc700869d04ca06bc1a682da8f07015c1ef807d005e02dc89f90a5088a1db41bb45cb80ae1e0c5fc910906ed10063b380b900ae01241ef800301ba018c87f8545035a07ec2e583df00ae10043b690a5016e01f47fe47678006037403190cd000603740318545041a186405c805700920f7c87f81ad03f61f443b385cb9ec6172c70448f7827a375a3b3c3df121e110c47b8f388b973cbc03e910a8173000c06e8063009202e486685ca81730e541c78f3b0aaa02e403190ff1c0a00bc0248545035a07ec6408ed900a61d9c21387d11d41320603186191e5a440c7ad4785888a3b523c1cf3f088a3b5a3b3c07d076a1d9a26ec02f076a10143c2878320121da426e48f785720b2416188ef11ee237c1a78c79846609b263ac03b0c9931ce2a781ac97f33b5c7018053225d24760eb85008de3147c35445cba02a3d3a204c7b30ab10376001806301ba1bea201c6350c660dc2200c0571e5e0ddc2228ee286f710cc1b841f389e216b206fc0630fb643fc70740dd8006018c80a40b99e920e3c7af40b3a00a1562054c5471e8d015631a8434809b3fec82d40078a7e145c2f485688007000c0038e5d00aa398c0268e6700aa398c29e8bf917ee19bc02486931cbe02a41ca8e6108063944222837b0ed640240988e49006e43d403c8dc7002a172a054c68f1cd101561c780651cce39a433f90191cdd001e0248007071e0e5402a8f1b1e3e3c641ef805708123b4c22283770ed61db480490a50ea63ab46ff803521fe004c00a81311d36027407f809b075a108c0fa83610a1e3c8a04fc4451da501560038395071e000c024805501723d2479f835507be14f479e876b0eda1dcc80490a50ea61cb47568e09006a43fc78e8013002a3b7404f80b301523dac75240a9a01201540be80df00621b841b280a90a1e068c7b0827b0be607d41bc8f3081673cf43b683df0ea602cc368840481730e54337804901ba0f7c29e8f3d0ed61db43b990090ea61cb405c80cd03e62474378803700f2004c00a8c730ba617cc2368401075a0ecc04e8e0c98e7012479e876b201219bc639809d013603fc1d681f5084612dc1b083cd0a1e125c24a8ee121ea04dc79a4c7397a22f3c6f5813718e63802378c66f0a7a3cf43b590090ee61cb4066891d0eda1d4c1ef86f10ba617cc269840107663aa40988ee08de314f479e876b20121dcc39680cd123a1bc4748813702623a7460f8c1d18e70d4421fc2d9087e0b6a378c0cd1e7a1dac80486f0923b01540308f1d0f560034012812908b209e470881a30a3207fc82a8e0e83e731d46398e031e3a3b5c09b8f2b21ea04c474f40b980aa037402483df1e7a1dac804876d0ea642941ca81f3204a02e423680b3075a3ff4076c03521fe004c04e40b980aa018478e87ab001a009401b812502be02e40ff8f4c81bb0e3c337804918ee31e43498f2d06a20b6416d823301da03747a785ef0456084c7f840ed98f231dc0668e051e3a43d476c81311d410376232890e800f000c06e80ed1e3e3c841b9866f0cfe)) (q (ReplayFast.packedGroup 6 0x121404483d30126334c1da890081270224181815105e2054c87e9039101e21840fc8091105d012e0138bb7019a0fac24b848501120f4c0c0806321fa334c84683b51a3a0f844804027a04a009c02580cd00fa0fac24b848501120f4c05a8cbf04b634741f080b720121bcc37086f919a60d4c1da885f06ca024c04a851101de076c690819d18751be60a88153207201b468286e7826a316a370c1bf190d096e05a8cbf204a1f6c036813318b502d68128027019a01f437c825b190e02d410886e70fc20d5467340b5a04a009c066807d1a3a070c689829119ce0d5405a42918c321514246849300e243ba12dc08900fa033481286f9004e0fac24b848507a6123424991390dce347405a81098fc601c42a890ee816b0f840258ce721663cbc0fd876d2256429412d80b50212316c0368291035104262468493020e1124084845b10e21b82373c04b091a124c0a7854b04221c9c3f0912b18b6116c673825b07be0aac224877313b221c408486e68df3012c3b580b71a3a152c10887270fc244ac62d8ce70556096a05bc76b0df2012c1f080b703f61f847978ce6a2730d4c66984850926011c2948285226f38140cd82610871409665081b9224e06d465f8c870aee409461d512f836e321a893cca1037a344a064c153029e01a4064511f8ab240147ed511d80be400a888c92311fe1b544964c5f98be04d468447e180e21f82601c7570691232e46588ac97bb300c5ee80cb019a2eaa5eecb87019e2f72601cb8b178e0344601510f829e05d2885c14f02ed431600b80190a7e4312884c131171d0ec61d886dca1a315bc2a582f905fe145c868800720c6195c15349b3936602bc4ec50efa1de115480b50fd82a2054c1ab803b004543e626d8176a1eb15bc29f85e90b8d43c666b8c3f198608648098d28987f32246618577187d437630c8c5e81df402437080ef06c5435e3108608a1a3060486250cb98de04fc63f50c58a2e0bfc249856f000e140434e869b0c1142fe31086bea1771a742b4480185e20bfc7248801008609c285bc2f105fe15142b48e4910024354317804305a209c20cec043033942d60088500a15714fc2e3509d88a20494153509b8a92171a84cc4f90b69422e0228640a0f7054402180fea0db0d5c1ac839e9d570544242849301fe3aac07e506b8c5a1afa82fc2d302e941562a1839aa09b13c42da5045a006302a812c13b1a0940861dc8364a0330a44851482d82a6053c064480182a2054c0cc817f09da008a3f4c82d100202343f45015821e058a3aec4b906521d72809c263032d1676048815a8b2316442ce85009ffb0fb424f809102b639ac7e44ff1899e197408f84549fb3128c74d4fd581f618d421d4fd1822e0474011419d84d606727e4c49f1e493efe2cd858f0a013ef631486390a013ebe03b80da9f1712fc5774f6d89e6139c32147a987460e6c2a190168e0f128c7b5448f8e0e1ea216fc55d06fa0e620f1c48f091211520efc1e305be077a7b5c31b0116056a2f5c5eb21e13d9e2b883aa9ecb105c230842e9ec7429c1364f618a3e16bc23cc4f90c890676293819c875f11e41d7842c9eb7182c2174f598af6402a7a9c4170db93d3e25a900a9e9b153c0d54f498c2a092a7a3c32520153d0e23f84549e8301a40d44f3f8a460662692c6bf2016147c69285b09e7701b40d44f398a46065a0aec73d0e2e057279ac1970a4e148c361446788ce10ba794c1cd03c13c9e171824a9e4b0e941de4f238c5e1afa789c475085d3b960d290988b27167c2c985009da30cac7684ee3846609c2770c48907a53b661958ed7896a1afa769c74f0e3d3b4625a8ea49d5b1c643c74ea98832114a753c3a507d13a962d1900a9d43151c3314e9f8af60ef274dc0f102b13a4623b83bc9d1f161c4ce4e6f8a8a06aa736ce61028139ae3bc87149ccf149c0cb4e6387561262730c7050e11394602181949c1b351c70681bf1c39392628e81969c8b065c0ca84e7001206b26ffc7030e41370628e87889a4f039401147d18c8618f4119911e843310ac89d41af80d206ba015c02b1b82096c7c587d1036a08640218f6c9a4b13e43214bcf807e06623e8cbcf1da115de0218dfe8517180411d42858a52011c1b8425b8fa2152c0158dc11a4e349410881ad0356004c0048e450bde3f540e281c31f5e3db4145828504b60c240f2857703b139163e88211018e1f42708c4f909d2190a707c0e104c2040a705c04304d61e0a702c2630335380e80283649bff1474640c261033531d628a836497f30e9c2bc490f84660a9a3e8cfd90432243c7ea802b1b821f447c581b51eda010c63a4bcf80562fe46e047d1805637043e8802b1b8218647d7813f1fa1243e004802b1b8206f40e281c31f163ebc7b68043007e3b44722890f1f7e01445e78f13052206a40fd820f1d1e01f406590b2979f00ac0968dc0921f00ac6e081c51f5e06f47c587e3025a3c4a10cc02b1b82243c7ea82191eda06d40df8f8b1f5e18643e8c7d11e2508660158dc11a4e349428e819b179e3c4c10c8f8b037232047d7421980da0862640c02b1b82098463aced117f304ec7e84bcf80563704099812d1f5e0984768490f805637046938d25037a07140e18f8b1f5e3db4487801500da3c4c0968ed104c203f2487c25b224e139c0cd8199049e07948178309051606a212dc1eb04b6) (ReplayFast.packedGroup 6 0x417c477417b8a8a014c13c90d500da05ec13e8d0f026a319213ec5170be6014c2a2827921aa01b434d82b903f7312409a8cb682f702d413c85450356084486a8009012601b402985f30a2e317c2a2827921aa01b48618569091a124c229866f0a6a09f42a281fb19c232bc22390bb16d62cdc2dd817a8a6b1234249845318a62fd462785138886217a0bdc53503f633846768c77088e17ec0bd851311161f2a0fdc14f089204344f440538be6145c37382ff092614ec0c080b50a8a2e2c3e4869b0c3242ec5e18b930c12014c5c78279218643540d58ba7003243140fd8539055614045dd876d0ad60f943dc85c0971f1b9c2f985170f921a6c5e1853b0a8a42ec5df85fb091a18645c9849308aa02d45d78b9500e2194c5d347c98a761b9c05a8b8b175e125c246848509262e7c3e48b9300da08348668bc317762e542288359070e0e2c0778ba3175604f41f08b8f007a2e1c1e783b516192e565c58545202e2e9c22190cd17762e9c42fc3e5166d1f263738b9f026e2eba29dc6e7175e14ec5c991090dce14ec5c98b9b175e17cc28b848d05f20bfc24987c911ba1a6c22a82ad178609fc2238ac28a771b9c5cd885f0a7623743e4c043012514ee3738baf0be6145c0a8848d0926053c34d857717862e5429d8c1d04f21f245d18eab00660024092844108a2150c2b4866f0d3a02e45df47c984f21b9c28b869b178614ec2bb8b95175e05440228c0b01fe03f45df9071084608f428985fb0c3a1f043e48651070e110c5d34c1d891a124c0a7901d024e01bc228485f8dce2ebc2f982f1090a0bfc2498b8f10be2ecc46e8b95181609d45df84390852091454a4c0b8dce145c34d8bc3175e1234249869d070e001c5d3845107222eec2218bab07ba2cda5d9c0470125217e3738b8f175e17cc2428493086e2e8c213885f176604f45cf4bb38dce2ebc28b848d09261a6c34e8bc30ad2150c5d3845108862d3a42fc6e7175e2e3c213803106a62e6c0be85f30a2e2efc28884590ebe1d943e288710d362f0c29d90710bf6431c30b86df048a1acc2b5885f172921c637382f105fe237413887e383de39223b9c027033a1dca1e3c1f5078e02823b9c6e718161f8c3b988708fc72e7c3f18bb298171b9c049804318162e7c5c7813d175d302e6058d01027e32ea605c1c5184a04ec65b47ed8fda2ecc5cd81bb173d2fb60f785230be642dc2d94bb78bbe2d1246ec8dd172a2e6c0d98b9e90c332940da8c88905f21844178bb28dcb1b94863485f83de16ba3f6c7ed10bd237646e81bf037231aa46ecc91036a31ba438ccbb038631ba3b9c1c50ee521864308c9d036a320a430c1bd038631aa42fccbb037a3242417cb9b036e2e523f6c1c5037232723f1c1c1038a2e523b9cbb3037e320a37cc52303ee0662373c7e30df201840ce8151091a12140a78125033e05dc26d86e7041a1fb237cc19d0ee600dc3f186f88ee71dcc3f1c48d090a053c1cb90f88ee706743f187728fdb1fb465d8c83036632723f6c7ed038206ec63547ed98de06dc64847e38fc61fb4407cc49184a04c465b47ed80720704622812f18391f8e62b8c37025e32ea3b9c19d0df31be465d819f190606cc3268c9c8df306740cf86f9038206dc3268c908df331bc0dd864d18d51b9e2468493071a114234dc69b220d067e01c8092816f17cc28b85b0812707bc79f4027829e009c67b80b719a6067c64380330a2a024c5db8397071a34146898ce70a6206dc0e08ca1197e1b9c62d804f0ed640241e88c3b006e3aaa373d0190f55096e01b80fe812734143738075012602dc12d839e8dc3019c801425b833e321c0da81bf1942186465f40938126067e682819f00722edc021825a833f009c67b86e11a260e5c5db8d050df215dc0cf46f98dc2344c0138cf71a0a0e5c12d8bb68dc302dc24284930df210d483d802719ee1b845db8d050df2348434580b719a610942498485086a0e3467385310a1205fc0a882f105fe054c0a78c3b00620f443af8769009e316c030802309da21ec0cd827105a2048a37cc6e1176e34143718cbf0df204f461d46f982a209ac07e46e182fe05440a986e119ce0d640118d0500de1b9a379c5271c091b8603a8555016e0a461b9839e816f009c67b8393176e341405b825b827630ea05bc0b7190e011c0138cf707262edc6828151027e03f41308cbe816f009c67b8393176e0e4405b419f827e32fa0cec14f21510326460809111b9012e10e8228804f0324013804b190e0e54689819f21fa018c0ce419f8192009c1ca8d130096321c0c0819d836e3282077c15102a606040388022804f0fac2428497079a009c5f68153019200d404e40c9829e2edc06490a9197d032602586e08127321c0da81c3037e32846898291197d012e0138bed07d607b401f8497090a054c05185370799009e0138c0b009602d4650404b80962edc0cf8093004e302c0dc9127197e15dc61d80c900ce04b462d40c9804e4112049c04b176e321c04980b78386344a05ac20f0191024e0138c0b012602ec6504093990e012c0da8bb68097009c88e8c0a804f0fac24b848501120f4c0a88153019a009c5db804b1942024c1ef8ce706b201941c48cd3071e0ed468980b50fda008a05ac039225d024e0138bb7019a1234249809300ca01846738c5b08a642046824093804e2edc06683eb092e)))) (q (q (q (ReplayFast.packedGroup 6 0x18bc32990b303de07d411a827301fe002401b81a9218a431e7fe8ac8a18b2924527894f00ee0ae40468d3c8b93152c2e450bb864e18e42d386bca16f15142b450b3864e18bc32981ef04dd429600981a8a033150480c86648b770ff42dd509d811a055a843c31f0a753e36843871e8b9f0c7c2e742a1854205e2043c0c5010d182620e86550c4a1822150c34b0541113620b844c85430a847c68af68543087c150509b84660a8a6d5cdab1ae609fc6c750878e16051a63ac07718ea4092837c22f05d12b1e1668ac69fdf1c142e042a189be0a82647cd4f1aa607046ab42a182ee41bc7f782a1035b053c1198327054e153c0d68015001201a40b8848b099e0c240f28c8f04da17f407f86350cc50a868378fef02f22df4112811b023e0a84821904b0d42182c31a8b6713322d5c257880101e640e2840c54f00d206b2837cfef1e82315c8379071a02629a2837cac900ee0ae46a94fef9fde05da82cc05f00f2002c05f505382223b9a822d0a30f5540ee2108498a04b170450c80d29fdf05e41128b7d029e3fbc812904aa0733ab47b2502584660a941938cd3031e22344478bb6a03313ac2b44fef9fde29a2736c31f1cda173a7f7cfef1591095612a83089fdf3fbc7fe50158e9a1c3a7fec0771fd93fbe0bc8b7d159206847f78ffd00c21eac881818d007609cc31a82b91d623dbc7ba842716ad3ff60d08ffd202702bc59f4ffd85723b9c738805f22063ac40988f749fdf08948254fed83420ae46c74fe980c2017c0b84fdf80c643527e4c063210d3e361a381789eab11847f44f4f8cba047c1534f4d821a0a0a79fc00903513aae7a68059035201b422b4e058156036261dc0eb1c092de661d8b789d370ca46804b3b815e2cea732c5a30ca5381604481549a5b448c0aa4b558f722d525dfc327177e09b2694c3f71a512ce61f88b38962f0ff458b4d29987e02b46614d21a1d214ea68ecfed0201344e3698b769a1f02347ef4b7996f21b4c5ba4d0987ee035a682c2f703f134062d0810499ef0c4429d4ced866630fa673c37f08ad33861dc8f8c99af11f47704cd38d62074c184418f864e063c319826e97ef2fdc51b4cc39fde1c8265fc6ed0e7932ee4fc8be3129d2bce19c816695e32bc43628af299671cec38a4caf80da06b23c9c7930b19313e25b8c4e994b0da410d4ca184e614dc21d4c378956161c61b4c9d85fa0bbc181891c99230fdc06c4c8f85fa0bbc1374609846e1822372c6e504313226137827100860662643c1d500450ea662d80090076405c1d041d9874e0ea40ec4c8383aa087263fc041074524767f9891d061131de01f850298eb2aec0578a4898df1c0c5d34b0f930a14ec5874c6586123fcc0e9850098bf317c52a80ad1369317e05580af13b51cae39583a08faf1ec43b48f2e849f0c9c12787d698b70e8c1cc8065202d315e03181a8989f0da41e64c3f815a13240b34c3b8d921b345b94c37811e30761f88f24975f161c5d74c1783a62fe2609c0af1515302e1a1830897ef2f8c4cc4bf583a615e25f6c6c916f5172e01f85ca97cf044c263816497c712bc7b54bc38a022edc0d382a4977f0bf40fc4bb78cae196c2804baf811e07823aac7550e79000e119800297570fc42e14ba780ee03622e1c08f1f5d11ce2e185c50a010ebe23983ae97470c6c7fe4467893a119a29ac52d0a692e6e1f68fc8972b131c80a4b93862e3a6a5c7c0671ea90f4601883d097170c6c2ce46538652194a2e0c31f0b8125de0198c7491df149c809421980620862445c51d03350aae2a290d280b7016c155437b8a4a0dea29bc0470a6d21c61928f4e90c3011c732459d895a167242fc4ad22461672400c4a701e60c7c0ac47cb8966103c26d47c9861e0d223dcc4a91ed514ee256853a8ee72f9c5f18498889b11340b246f982ce37fc06c46e7898e043c0b246538c5e1af22e0c4af02b516ee256808d01ae1bf437f871b0eee3a440b3456b8b56041229dc08d02b50f261df83c9093102ce28490e10d1602ca1bdc04506f514d628291308a2700cc28a836684fb018481d420d8ade426a0fdc51f21d5065e035900282f7006483740ef81ea03cc45040b5807e1be2025c02700961dca029c3dd1669012e05a804b0dce067446e404b81de014c2dc80b503de024c00485f306060be4801804a81df02d42f985170dce150434d856911ba1a5c049804310e1014e2f98977016a014c28b8ca510c2342469681b50372024c0f78bb3198630fc012819719ae404c11e8d2921e217ec33a86e4816b02d40bd8d0900a603bc64481bf026a4374661417b8a8a1f6c108801900da43440d540ef8a2e17cc2a28569012607bc0048197219a43541688d09027e330a05ac5170be615142b48151091a0be417f8493029e02d404981ef007e2ecc004819721aa2fb4168905910020e2c34b909c816b145c2f98053016a083434d81fb037e432a05ac0b500a6125c2468485092605ec63f8bf7191e03bc228851320a503be24685450926053c1ac8071202e03bc22a9019219505ee24685f30a8a02d40298493029e06fc0bd835900e20e2c80b80ef08aa40645fe8cb307c22eda0bdc151091a124c0a7845102f601b4092417b80a605ec6708135189d05ee28b85f30a8a15a402980b5037e07ec85d817b0a6a01dc13e4535982e2fd460985fb0ca509f60fd83e5029e) (ReplayFast.packedGroup 6 0x1d1c123494593f2062465d47dda20600dc00a80fc8227044c26382831da605923e4d00704951cbe3ee871717251c46006801500f11ae631885008c3f00fc3c1461b803a003c04e455786ba0d5c21a44e1807e00f4136420d8c3e138430d42059c2e36840658e76800f05e41a88006835b38643478e1a81f3002407f4007800e03e40d68205067a442c19486ad0466439c7f9902f0eba426c1528b51078608342a0854d073e14dc022826c87870294866420d865200447de816f84e2010c13740078f9203e419481ad0eba001c35f86bd097625140508413041a05bc70b420da1222ce458f416f88261c44848820d04e6432c0b7420d833e05be03b8d40800f06b46c787c901f2155c11b862f0c720964397875d035a0f0c05083c7223a0f2c0b78007041a0e721e1cac716ae376a0b7c0f90f92081419e83290aae08dc317863904b21cbc35c8177158e08d417e875d0d5a442c7f981ad01420f1c88e8b3d07960f0c2ca8fbd132608740b78169093210841be839d0a822b2403b8daa9327430c155839c8e5f2b1c07c875d065206b408289930142251482d8ff71bb6386c71186790e5d155e07c8329035a155c14386bc8aaf081419e80f9065218bc88586ad0612082c3ae87c9035a264c2bd8ac51b1e2b1c2ab8ac896a3432c14045579c3e155c2ef85db1c2e386c1cb80771a79264e56380f90eba0ca40d681050142251470f8e1d1592175c2abc99300ee2d440798556967b007c008809a958b2f3c87b804b06111f2611182048e230ae45624281a19a00e413641938e221f2207ccb7d02f205dc1028281035a088c825823306420b3c1118341029e439c5fb913100ee2cf4644826f04e213b40c99103194240bc07c80a5213532865e086b517712fde8978286967b0d04446888f178529261be83a0850305e45be8281040a088c8254281840a088c1a881ad050228d46cb899716ea0c6c59e83f71f5e1bfc3828a4902aa18d40758ca0850301dc1a88177035a0814111833d0502363c5fb8b3f0e2a0fdc518c7031f5d0a060d68a31158a264c140808b020e04448128b652277029c5bd4281835a2b144c982b91cda03ac1408635194144e620c901b86d2406a898c11b1dc944be28f85aea19b09b48668198a0eb017c83a512b8a4616ba5e1c2330c6618945e150e78d62439a893c419211f12dc1b4843496f302b41fb8cc316f1321e28b856909e216ba08ac11b022a008a07cc33d06423fcc138830901f2321a5bcc337187d2bd61948f2295e32de45788af4928b423c4a2808d142d2fb65f68b7ca23b43fc01a8013013508160bc83510409423e045908ea213183436f4b57933203cc5ab4fff8bfa3ffc31e5107883e126287ec71f21e31c2c0a24f4f86863d3a5e7d0cd179e09b2866c26d0a4e09c2605c34305492fb65f68af6961f08cc605444d898e1184226449b8956160435b428784de148c6444205933206b41148287065208143ae86bd1a0215ec24d90cd0636022c0e68b0f149f32cc0f0449b840a0a1c19486bf09361af42bd8d010eba06b44fc8a4f01162c3c38a8779183a2952143c2871331434615b8348850f0a1c0bc508980ce048a143cb7d14d20c84102831f219a022c0e68be30e2a1cec0ee818704de08cc1435071859a01dc0a44c75811607340ee428782961aac18f90cd011607345f1870f0e2a1cec0ee818704de08bc143833518e9404e020807e96f7133c0b84b558ace1aa2532cb7b15ed0816102817894bb4224004807e94932f8c5aa42a1859a372a102c99920e218ec0d68205202628dc868808b21e108168388205067e18ec317860b035a27e45328a5d011612a407987b908d61c5438987030e161e3415084cf149205c405390ee9493041c08f81450576292287cc4b7079943c638a870321df01dc06950eb8e261c2c0a15071933243348388b7d21bb022c03b9024a177133c08f817098bf153433249eb80ee02ac0694205a19a29a431d83212176317c4f589990156073418d808b16ee2d5c25487b90f9a1c3c38a87410e7608142ec81e0a1a31ee45ab4c5f9332340485d81cd0636022c587870f0e2a1d04381873b03ba317c10081b501a52c3e18d87b9161d43360d68a36a18f32cc0ee50c58116409285dc33913d5365e51a808b132d363e4cc808b146d36066c78d810382365a859c491090610da65dca67129e27e465d808b1c071c5439d81de9a270ee47014b7b9a262dea730c47516e71e2c2174b5387e202bc06b41ad835a05e259dca1901b5298673081488e9b12a43a6499589520c443a6c0f302b1155e5b98b5113260aec23584a9029239840ab41ad86a206b2150ca5d129e29840e4c0f31ec906b610f8177067e053c11282a10d5a0c9c3ae856b2176072411990b321920c2486681e5219629a42ab874d035a05a420987bb80ee354c69e80cd1b411d3611982a5213605a408f87bb00ee363c6d481ff1aa5155e119832704de1d340d690b702d2155a3a6c233054a426c0b4811f215a155e03b82cd1676323a0e4c2a10eba053c35690c514d22b1c0e490c71e82404c03b8d5283932b1c62b90cb219a08bc564833503423ac40e48f770502155c397cb5301e62652140c99301e62d420e4c0750aaa07247ba872f02621d3414050cd864e0c240f2826ca197440c01b801501fd2b1e15c8ac6a18b0a84193856b0eba)) (q (ReplayFast.packedGroup 6 0x2e3e81f8b8e979f1ac43578359179d46be01f81ed0cd544ae2fa912aa35b04fc09c8c34a2571ac4356912aa3571ac435685d30baa2ee4895c1ef225546a634886791991469e64c805d19bd4696340867f1971468e35886af02fe0d5c294850086c3143421283b306c146862988533192d467e284850719b5467620582849217242c4938587120d242e2c285831215194622185390ca1427e25b909f0879466e13090a0a33303cc39a874c9e470ca425a8f22a32f043482782b321f9187e131861ea32b0e9c1e951938cba048a834c1ed0a6d31de0f68c768a7b14f4834418b82663c02019c033031546460d98d92a31f0ce405584c30df146362658ea8a31712c485c843481f3005407c518982ae1e0426a50c18966430426d5187864a1af286dc49d097e436c7b2518589623f9a8c1c5cf21d205928c0cb9321d21b9a8bfc5a116e92f9e1928d0082b30c5c0ac4b7797ce2dda84ec4ad21391b0619586c09fb30c5c7ec4d25896a349205cc6750171349e32e84508aaf18d42ab8fd500aa349c21d517d803603fa8bdc31b02b545e62a6866ca2ef14941b8517586661b9a8b9c06d212d2bce0558af2a2e3290c843894aa2df004c004809aa2db1544280516b838606d47c047d78fae14d28b4c0e501fd01fe270807e961f053c587516789461f328b2c5230b69458e2bd804aa163147c85885b4a2c3146428e826ea2bf25b456d808d11fd4576234898aa1373bbc7d4827f1ee9217e18d885e9b5b35046db83b91b59426607f90cca09b13ac84c4931811a24c27bbc4ef09fa16d23c4c5230f113d8e273904c9e671284251849f12f131961938c6499c333847cf4f218e0a2e2a78bc3271ec5369617a82eb04e9362e047808b126936066c58f171b4a06dc0e18d809e2f362c0e281bb1b0136966c181bd1e2d362e6c58da5036606fc6c04da59eee06d46d24d8b9e663c840dc8d8a9b7736ec84d81b70386365284dcd89037a3c7a6ddcf5f1b7606d47c2406980ce01a484d515589e6139c31e50bb9eea3e940db81bd1e6200e46d150b59cf2368c0658e188d73188c35c4b7589722dd2701c0910b0a380c5c5459d812216142ce509586721b9a7c6c3511d39039e0a780e702e13ae60e682029d1714dc79c90a1043531f62428c7d00953a1e25c86e90d7d39fe82d853f212939ee232810f21fa1b9a738c613197511e628f84790b590a6614c902e9cbf043c7c6474f866e1d3a31fc5270c7d1a2672f86890d263a2a72fce790d0e39fa6c7cd8f1cf61a3c73c4d8f8d263a1a05fd0bb017e1402073c3090536039a03dcd411c5e04ec6f0405f80be01ea0cdc7830336148c35e4a9980162a62647c00b001203022ddc339015616ea05fc17b003e02fa5f3cc8f038a2f9a5bbce5f1cf6070c6474b259d623ae40db8e9c95ef39c472f81b71cf51bce379852721691b062d3862b0d79039e07386058c0a08ea089c337022509260038a9f04922bdc1868d8f16ee266459286c08493363c5bb8007153e266418b8249164b15ac8aa8b249b1f001c54f8a3716ee363c0e5c18900ee0b0c0e5515b811a2cec29d501f80da407a8acc1b71b69455e05586f8a2ab02341fe853b146328c438a498581e2261259fce671e721af239cc2c31b051cce32e812483972cfc0ef87390e7a1ccc37681cb0bce3eba59fc5e10bca072c59f8faea2a708c465d5151864a365a8a7c30d0495453608f8760a297195420e8450a287195432c85928c0715343014f4d81ea3d923a7c71f0e9e3d328a0c1cd062a0ba27a6c23105663d3289fc3190d6d1c36386824a997f32fc0f0513d8566092a898c65d0d4534866908c3ea17f0cac85f512f86560c22878c5230b5932ee18b8cbb167142ee00e8017017d424600d801501850a0e1598282a00f401c5c94993862e03c44c98b92a0d700f407e4b3d862e2ce48038b3c8c0f181c20f823a9fef08e415247bd8d4e1ef43544f498036003404e4ed380360272711c2b3048d36ae2bd860b0d6d261607a89848ad70cac2b54d97897241aa1f4c3a507e20fa265dc0f70f9110c62188004994b168435d4c91895a307263ec57b1e8d31d6803815498270c9435f40dd8976041435f85950b4a03725e7c5430a012dd631686ba953300240614945868642ea2cecf29196616723a4c0ad17291cd687887128e1b1c343a44249800e25145e7822304922a744cb8077146a365c5ba8317058603c40c481550e2a1c0c39a873b1f5e072c2f181de849325141118bcf15320b0c4cc8ac50e2a1c4c39d8747146e0c640c4808b04920b9c0ee4bcf843e2512534c52314d12d5e11c862318f92cfe399870094d300e40cd4945928a2df44cc8007153e12bc5c98a6916ee1c543818077167e02bc6484b5181e239b2533c5190ad213cc31f4945800e08944a28a9d14ce265c51a8d97062e1c5e5a8873d0e2e03c40aa4945844a266418f8b57158a1c5439d8bcf058625125fbc40d19492f9e0df8e68979f2d4451b4945958a1c4c3a3831f13f2251407881890d6a09325abc007148a280403b8c1321892d460c48c74967b03dc7a44ac5895e2e4a124c189158a1ad412446318c621aa259cc317095203dc0ac4b1f806e03f2564c33717cd2b1e273863e9533001c4ad8a011532022c5f187150e063ebc1fb8a8a958b022c7018be2928b001c4a28a4486eb011c1ba49938e26) (ReplayFast.packedGroup 6 0x14042e68bd9076e17bc43445cd835e31dc6684459835e334428e804f199a0f3435886af02fe16d41db84588b6b2c1c431850d8aba140222cc5cb17b110a643c8500835f013c66683cd0a6206bc2148bff06ee1db43b887530f6a11ec66a85e3226a19bc3408cdd080a2f642e5852719b61a34656845903462e940de8c94880b0edc066840488f71ac4356852303de16d222cc19f0dc6335466d8685226910a62aa804f06e60f461eb839c835f013c66683dd07be33645ff81af192a06f41eb8ba486ef015c1ef8fe0825707b4095427f805e40820bdc41708f63d9202ec52708b1016e13190b30c89013e0bd8373073e016c0bd8039009e149c70584590dc60664337805d06ee142413f8c290376308c895908d03da30f46208bcd0a6a00bc689437782f6016c01c804f0dc6017465681bb0c9a325213fc17b00b600e4027852708b21b8c02e85310cde142483090090f66156413f85e10a1909fe09e805a80bb32f43d5813718b1013e02d817b0906124421a804f00ba09fc1bb8c5884ff04dc65e405d870630e41bb813118b1013e02d8491090610d401c8531233e017466d827f009e1eac631427f8ed61dc480487b507a2310c1c18cc703761a54654912b211a348c29a8d2a80bb016c345876704fe0174214919f0a62016c02787710f6a15642488483086a44ac1c185e1026230f2214c05b0a62013c3b887b509220dcc245810708a61a2c35782fb06020a8c3368547085206ec66285350a1b44ac6604429826e324a02ec27f0ece016c345919f0922120c21a803900ba1eac62381bb18950176298803900b61ac4214837700ba0e0c60d906120121ecc2ac85350ba6400463044298f56313213fc76700b61244241843504fe14342128429189a30ac8da91c68a1b1d9c13f848b06e6016c24884510d16120c21a803902f61734221850c8b9b1eac633427f89160dcc02d849108a21a2c2988483086a05ec222804f0ede1e1c13f84250a1909fe66e8c950bf609fc328450d8d3e2d3202ed12b18b9016e02d805d0a1a185c65c8d110d1a07140dd8bb11936153c895908d1d46341c68587d7180d14e62f885c88a1b05ec68191090a1a1ecc8048ccf1a1a149c7058c3500620d9424a848b0906124489585388a1b14c402e8cb91a1a149c22c866f0ab2174c2ed91c51a15068e357854f05261992054d19f0a621dc43da877280bb016c0bd83730d5e122c24184911a06333c688853118aa10d468687b10a1a017461a8c8109ce198c83f866480bb0dcc357849109161f4c64d805d043210ac3af85cd0ed231ec29e84410152199c6858279034616f45ae450d98aa34342488483086a333c68185090cde383c61a821920121ecc2864e0f87060e7a62ac6990c7d1ec62e98ccf1a0614242418491073e1b8c21a8d0d070630d410c90090f661dce3428558870700e413087110205016e0bd83730706174c02d8d031c1e0e7a29ccd070b961dca02dc3830ba614e40bd8373199e340c8d285090ab21ec43b4805b18aa0ddc1cf51c7992a06ec65651c58376172464d4e0f8072333c28485390906124437184351a1a19cc2ac87b30f6240243b4821900b630d47078c54870705ec1c18d029123327c0dc8cbc87070e0c4488d0aa3870eb40f680a08b931ac410885c891231ac42e3854b11221ec433c8539221214362ac85e10a1946f68958bb8a213142428291bc91231da402d8c9b037a2ec401c87ab18a90e0e1b9817b0706139c44886169903010c6404cab98de1e92448c6491122176c5c0839f0d3e1b8c35348918cde19cc22c8d0c8f5b33040e28bb88c2f05ec68145578cf219c468c43838a7219240bd83551a06333c28483830a46149c6838d0d0baa15b42fd86730ab21ecc3d887ad0ed205f4448805b19361a943938c5487071ac4357817f0a020e0c286d12b1a0d0e0e2ea889482f7185c28e835509061ab4248912b0bee05ec82d8569216e14ac2a0838308b210d48e2856d0aae14348e18cdd1a623444655842521c205f45ac8b5b22121d7a286c50f0a1a336a8e1c48b06e612442a08451238e470c68651c788862daa8e2c491090610d4245837308a2348c66a8d07238e00aa2abc51d0c2e44ac2fb905b0ad215042eb838288b31abc3568e0b216618f21c1ccd91a16347c69780290a1e0e0c3b5900908b20f446958e0b188105ee8e085f72256185c28e86b10d5e120c0bf855f0a0205ec00f80111116155c8e491c48ff31fe42c087eea3931ab4437889d1106160466a8d07084e109461e8e0b1a45471603b87f48ee70ee43b94617a2560e5c5dc851d06e6122c2418491174a143c2fb91c51782185c2b48541086a2ec42288bc5238f109433a84431699185e5e08ba50a3a1ac435784830d5a12440bf8617178a1504280843517623284212887e8c2f2f045d285fb0c2e2e442bb86490d45185e3378bc1043210ac3b287c51942185a8e2c51d0d5e1ab47058b9121662ec431e869d027a2e828e1c5d70d5a19c435a8b830ab62e128e0c3cd092a120c8958c7707a90f3624a8483079e02d41e651bf892a120c5d9906907a51a0633786810ce632b431f8cda8b1b15b42ea858ca37b44ac66a4bcf82fe14745e751bb8be2171a8b6c6b10d5e0d648b651b98d5e46de2a78662a36b010c70751b38d5e317a31fc6af0d5a18fa8d8ccef0ce633c231fc2630c7d))) (q (q (ReplayFast.packedGroup 6 0x2f0434a842519420832084c261070614b402785d50a0a068c3d9900900b604241eb8ba5178209fc10c8b8907a22e421ebc05b2012013c28281bd192a32a413f821917a6308c1e8c1ed2335016e35786ad0a4e382c02d41a3809e14142ac866f0c7e0f443428bc11a6206f40d18ca887a319bc31f85550aad09861c1852d009e1754282802f19962ea41e8826120121ecc0de8559192e19bc0d1863f2361098613f8bdb03da187c8508cef04c2086461643d1838a32c21c1c04f0a0a00bc1c68ccb19c60e0c65886950a6a1ecc804907704fe41845ed8c2d03da382c8508cef047a10948824383809e00bc371837319de0dde804868b0f6614d2084c48b092204221b9c02f1996120c24886e319de086461684350705013e017804f225633a20c8d0ab19d5013e5e7804f2256345205cc38d1769013e358804f00fb15248dd404fa256335468f852d22560e345dc80290d621abc0bf87ad037a328c2a890c30e4e1bcc13c829318ba348c0158d07088e02e201fc3cd007e11ec67c403f807e33340178cdf179e33d4284807d19fa013c0c88cfb0a6a1ecc804827f07a106460c88cb5005e337c5e7837719e906460178cdf179e33d403e8cfd03223264861807104f20a4c67f83730fb633ea1b9c5d50c9d06460178cdf00fa33f401f8ccd06e606445e78cf5037a44cc5d64373979e33d4299817d0a120d4c1ac86b1092a1abc183848b090605fc3018c810a0233fc61785490bf608647f18cfa80fb00bc66f8bcf19ea1abc356817f0a4e382c8b6805b193206ec65a403f805e337c5e78cf5079a00fc5ef81af19f201f41b98cfc86ef07140dd8bad211a32620d7c6b10d5a459203ecccd07721ad43058ccd09061ab42488cf3086a1094589403f805e337c5e78cf5199a02d401f90a119f2066411e852719fa013c0d78261185e178403e41af805e337c5e78cf5079a1162054c57d0dbd01f628482190dca40242718408809f1a2c679402f809e0f340d7802f00fa33d428480a919fa11ec1bb83d717be00fc850819908b2098461782190ebe40243b487b30a6246bc6028f2f19f63fec2e9877288b332d40e2812b17590f5e02783cd035e00bc03e8cf5015233f423d837719f2142429883550d6209fc80487b307ae39441308cb503761a3464c853508b233ea1ebc50904fe40243d99035077233f424186ad092230bc21e842b14262194589857f09ca160c306855886ef076c0d7804f005e01f467a850919f20ddc67d856d0baa07b45ef83b90f2609fa1e8c1ed17bd0dde017804f00fa33d4358848b05f6116464c81bd03762eb465a803907ae1eac0b890a881531424358852708f6172c67c8bdf077209fc3b187b706e6076c2c68cfb08b232640de81bb01510dce293819911de00e465a81c5175902a65d686e3196901f602783cd08f6147401781af009e0dcc35886af02fe33e403e85010a82151467f91a7015231dc5ef40a98a1e09fc3af8769219e33ca03ec02f009e33e40d7851d079a172c5ef83b910dd015e35a887e805f1ac401780570a7e17bc2e34057805e06bc02b83b3076a01f42e9804f079a11ec68a8bef0b9646bc2938c0d1a4602a41bb407d809e0f342888bef1ff6172a02bc02f035e013c1e6805700fa144468a83d1042a031a1e8c5c9193e143c6048ffb1e7a172c3b58beb201209fa03ec04f06e60e7401c879b009e015c1e685e7005e3fec58385cb07be01f45e44057809e0f3423d8057005e013c1e686b108b20f4426e853d235e2f4c0de83d7171114f65fd8bc9037a04ac5c644dd87be2c321e8c6ad1a2a2fac01f81ed0b9619ac2938c091a320f7c35a8b0a80af174c0d7804f06e6015c03e83d118110d8e33785570cfa18fc65e407d8d6200bc22c81af00ae3f6c1b1875f20121da43d9807c88b308442a585d080fb19bc357807d0a7a110422c8ea12351116603e81bd0cde06bc28485310c7e11641eb8773178111663428c1488530f3423d43638a62142488f407d8cde327c3428691195218fc649405780ae0f7c06684dc805f013c1e68363005e11ec68f402f86c6013c0d783cd005e2ef403e851d0766172c5f9809581a2243203ec373073900be0d783b30a1e00bc1b1804f079a12542458483092201f468b83d7206e0ddc3b5900904fe04ac5f9407d8ba61ac4357817f0a3a16d41ef8428805f0d8c02781af079a116468b851d0a22347c1d9850f0d5a172c5f9802f04fe1d8c37a85cd177a034403e8c110176329c0dc8cc50aee31040968c6102d242a203ec3df00fa2c1c58585830129173628e85cb17e612542458483092237040ed83d7206e033403e809488b306bc1b1804f079a144468f83b306e615542f18b0707be0e74214c3d718210d8e02781af079a0f741b1842908b2144468a85dd160e013c1e681af06e60d8c1ee842908b214441ce83b502562fba288c6b10d5a43c2214c04f079a11ec02783cd035e17e41b1c3dd0d621abc0bf851d085214741ee86b10d5e1ab42a2855d0b5a11646518c7b0ed640242e58bef005e0ed41b183650abe108c288863d1a4511661d985d9160d06be02783cd0d621abc356817f199a06bc668851d08b233542d685e919b20f7443c850c88b306bc668804f199a1ac422c85d30bb242ac66c4459809e33342e68cd907ba11622e6c1af19a214740278ccd079a1ac4357817f0a7e) (ReplayFast.packedGroup 6 0x1a2c02d86a51992114422185e116d1013e01491a306ea08f4211839307220e140278ba1197a32e46638cb10d16141c02880b31992016e2a781bd1925013e01483910726468c02d854f009e07140dd8b9c80b700a41c88393009e00a41ba83911f8e0da41c28393084646a40e2848b0922114401491a30a560dd411e86ad237a2f045e28bb1175214142fd83550886187458d888516da02a43e04053997a013e681813f176900be04a802f0052468c02780530a9e05f2029c12b021200a41ba80950aaa013c7e3805b005e122c248819117660e24674802b1a3e341c228867f00a506460278095005e00a48d1854b02fb2ecc65181bb198104ae0c8817d02550646014802f1766341a0bec05b071200a2095c02f00522ecc6748443005504261f58029017346fc14240b38bf6433c83c861c812b016c0178029072a2ecc68a403f807e00a202dc02f0052468c5d98bb9009e33043d681b91a2a1514651404f80520fac01fd1bf009e0a12017c03f07d600a48d185290d621abc0bf9069237e00bc1ca8bcf0a7e2ea45c48bbd076e17641ee85b4805f0fac245848309b600a41ba83eb237e0a14027802f00af18d4354402f80520fac8df80570bca00ba02bc02900b60fac02383a10c9a0fac014857b2346015c2a385f880bb114c333405780520fac8df8285009e41a41ba848b09063f1c26d809500ba0edc02b4095a3520d8c68d405d964224241fa8b0880b700a41f591bf050a00fc294817f22da0e245ce804f01722ed201fc3eb0052468c294817f00ea00fc83491bf0aba0a141d0804f22da015c1db809480af2fac5e981bb17ad00fe03a83eb0052468c8df8285009e015c2ec805b0742152401f405b8a7e342c09f8cc480af00a41f591bf050a013c02b91a30a52122c241817f00b6157c26d802e80b701d41d0916d1121015e1f5848b0906136c0149069091600a41ab817f0a52120c3588495060e01d41f585550742180c2f1857b06ea0f4c142804f1f8e00ba027c0290a52011c2418491226d00fe2f185d91a2d00be3568b8320961b1c5934029809e01d40148bcf007e0fac1d14029805200fc1f5804f00ea0e72014c04f005e332c014803f07d60f340bf851d00ae33a428783b306ca1d8c3db805d03b602cc02d8cea81671764871405d805e332c01f805719d20ecc02780290a1e0d943af851d06a61ac4357817f1c92140c00885010a8a068c64b8cef0372098c658405b8d621abc29f886f0a01015e0178bcf1996147401f83eb079a1ac4357817f016a14445ed83b510de1432027c04f005e2f3c5d48dc103b6332c28e803f07d60f34358817f08f6172c6748bdb0a1e0ecc13f87630f6e015c2e985d90321015e35886af21c633ac29f85ef10d21402027c02f009e2ea4672803902122f6c03c802f035e33a40318c97234200fc0178ccb1fb640240dd87b3196244d402d868519dd013e01f83eb079a013c02b805d08f62ee202ec065035e01740594109807e0fac1e6812a80bb04240be81af0d62347c2a4805d0a1200fc7ed90090f661d442ac8533211a328a0d7c03f07d610a20bec3590d621abc0bf8cd519b2148c2a48500821300fc1f583cd021211ec66a41098a5a00fc2ee850900ba15643d990091fb601941f583cd08f602ce87f8bee80bb0d6401f83eb079a1abc0bf866f00ba02cc345867f1a4634c428881af0a9a164a059c3590d621254183848b090605fc6838d0d0a4619cc3018d1080af013c01f83eb079a11ec68a404f80fa013c1ac803f0d621abc0bf8bb5177a2e942a485010a4e2f0402b80b3226a1ecc8048361176102e60dd8ba081672ed42998b9d00e21f6a02bc68b1761013e01f856d0bb201f45da8ba50a0a14b41d9804f17123f6c3af876320121edc3a987b30b1244d402b8b8d01662e7410787e081672e941a9817d03761b7c5d0860d00b62f0202bc5d900ad013e01f8ba50b96149c5e0804f176101f601c913280af0f84202404f86ee0d8201fc02f007e02cc02780570172339202bcbcf072e2ea2027c0b3007e013c01786b10d5e120c356849102fe01f46658ce506a6143c28e81090aee016c616843d19de0864215875f0346015c28041a38a5614fc2a0854519d633c464b856d0bf605f436f4109805e32c4084802f1962013c0bf86af0d621474280802f199606e464b91c10176172c6008bdb0772032c3f741098a8a06e464b407d81662f3c03e8d03179e04fc65e407d807e013c5e780b300fa345c2b68cd10a1e016c68c8d0321c210943b187650f6e1f142eb86b50d0e16242c5820d0772076c11e90a117d501f603e803e816700fc01781090166332c03e8cd88167042401f80b3009e17840178261052633ac65881bb034509861308293871a01f45de426180b6013c282802f175233bc1b990090f66338c34585590a5e46848968cf08167042401f802f016633ac0de81a38a72325a059c109007e013c0d1805b00fa34ac2f080b3037a329a059d0c3052634bc29780b31a15068e084803f00fa0714662407d8d6201f2084c03f009e098408485d50a5a0e0c0d183d1201207140278505195a00a413f905723862f5a1e8c52d0baa14140bf87b30ab206f40e28c9322da149c663868b1971068e02785051742068c3d985590d2a2ec20d1cba5009e14142bd900920ee09fc5c481ed0b9642842938bb1047a)) (q (ReplayFast.packedGroup 6 0x8fe0108017029e0be4091880f030205fc2e3823f188a09ec63545c7984209ec60c45af8042005c0a782f90246003c2da80fd100e20f40788c25183204dc61842f985f2053c0c08017004206142d745b5801e00840c2817f04de09b431a80fe8b5f0a8c39982a48b5b211c15f8858850708c4141459d890215e2158c2b122a5164e1f78ea68b23150c889458d811e02344a5458b9216230c4648581119916262c48d771dda04e474a45898b1235940998eb48b1304bc0968da0813b004c004809c87cf08cc77240b9817214ea148c3a507e21c0c3bc86eb01aa0eec1f3807506be0a422bfc48f01b115f6309842e822f107c08b84548aef130c579456d8116293c383454b9eca152c373455788d60b2c8cc45558872422c21a4165a1fa059213ec3290d7d03de25480f704f91136087844c8a971e3438f453f84921fca298c531157114f619590bf0d82402c2cb84dc8a73151c805856f0201056e0698a1902b514d62b3869e8a67132c2df401180223192297c0111d0d14b600886b8822b004408a45298022450a06ec01101b9148e0088bc28a23004448e450f80223272286c0110b2511ce00884728a1300445db450780223f42282c0111f7d1406008859089f700447de44f5802241ca271c0110dd10406008810089bb004428040238022008a23dc5f3224111661688fc4848b31cc15381a8848700a4122824318e1091601481c1037631b202ec48b092246cc02e4243838206dc6494241805209046388c8d0486307a120d05d0482091461443e9805206f40e18c6c87af2cdc53185bd16d50d86273866286bb106421a415781e6055a1a9cc7d0611098e17e82ef04d9077e0c481de80b70034334405395b61b545954027804e014c71783b31c4d014e1db83b91f69009e7e18e3d076a3ee200fc4691451004600f817900a6009c008801f111e016c26e91510ad60f5a029c027003e014c44740518676138a027c2cf1f89009e11280118022206a00ccfaf091e1352008c3e900320044131801f09ea0fa45f3832508b2007c447802707d613d41f48be706a6013c3fe84d50f421c147b587e906ba01441b0875d1061013e027888e88b3223c236846910f611ec25c8f5887d3007c44784dd003e223c40d84f5004e0fac8a883e9110611a4251845887d313d432983e915e913d601383eb003e223c3fe84f5102e20d4276c4a309d913d600f888f0ffa009c1f584a1103620e4276cf6b011628c2272c31b0e99138e167890e89bf159c35344dd91321b4444a44d986a236021d7c41701e60ebc36e447b90d6204c4198ba310e9116643c881b109613041ae43d7910611a41eb443d88d201421ebc35310de1ff443c881b110613041eb426380f2098a1f4c4fb09da0fa42d8442989821352212c0f32139102618d859c82cf330c0b344058b0a2e8a1f4c4bb0b5d0f5e046805087a304e474b43cd89460d72029c05307e60ffc3f843c5846643321c1c74d01e629821bbcf210f410dce195900a86cb0d1c3cb436388d213543c0874c86c321044148b8b10090d7626a87811fb10d6e19c918086b304448cc435785720624118899286ab03c40a243538946127c40643078672455a17dc71b15e50a4e19585a30d7909fe1958ea484fb2ce4756842e84c7159c8364261a2ea043c87e421987de3c920d1c3210345083625d8af4835f12e421b41a384660b3c138419184660b3c0bec33b054502e61f4877f0e1d014e3fa83f510e501460799188803f014400f8027096a014c17891632015014e3568052803f064400f802786b20d5c0be839a803f13ec276801f081616b200fc4fb09ea171c00c8011003e014c0a79003004e102c83e839703461fd443488251022023405c8bc68347004483e801920061fe42eb8bf1181e032c5dd401f881621e427d84f50b8e22541ac8019003e2274437858119d2347c1f286cd181a21740b980c083230d5c1ac839f02fb00640088078825701dc69a41098996114205cc0ad10e502ce2658452815312d404ac4cb09b5016e44a86cb1139014e1ad835d09b2135c24c405186b200640088357082201e41cd404f898221e201ac03518fd00fe27384f10b6100be25a8c12805300a4027802f084602e2017c04f005e00fc65a8cf30052468c24582fb060212440288cf5179e15042a28451054a04dc09e8c51027e30bc13e8bac80a3013c017803f196a33cc0288e0b027a30ba028c04f005e0144679802923460dd411e8cfd0a0e014c67d805b0a6a2ecc67c405b805e013c01491a306ea08f40288cfd0a0e00fc65a87b320ee18742fd8cff0a9e06ec64c403f809e00fa029c5490a96151c66f91a7016633fa028c02f009e33cc01491a306ea014c65a826319fa1a2c33a805080a71a0c34a805199fe150467a404f8152016c0298051009e382c04a405b80a60144014804f1c160e4402d405380a200a41ba804f04c6382c614805301530e4c0144095838a04f45c8405b827a30e2029c13b174101460148375009e098c65c8e0b072646b45d8404f8052013c2948c810906124421c919d09bd013e01483930722014c014804f050a10341c283910726468c29483570d621abc245849100a22f045d08bb117521a340dd8b9d20c6153c5de86a508a22f148d5844316d1014601491a3009e0e441c28285078a10340e2848b092232e46638cb11982) (ReplayFast.packedGroup 6 0x74007822302fa00840bf4017803a003c111885a801f02fc29f817d025613dc277800f002e0d441a780a2803b13dc277800f002e00740c08351069e07fc29f80a380f203042b480a283ff007405fc17d017d0606115801d803a08940be817f0042216a0bfc241111902fe0bf889a803b05f444d801d0ff602fc124817f8d96224a00ec00f044e0d3c1a583510302005c0bf801d1fe601e446e401d844e003c00e809b06960d3c150835110761fec27e84f70302005c24a80c30ba207fc2f985f707a60a8c5e9860303662f5a0ffc2430c3a327c0ff8c088543120c2428ff2817f003c00e809b044e0d441a7883b0ff613f427b84ef09fe05cc05f80c1112e20dc41388190156022c15045b589620cb2060c5b50181187630e8cc50366329a0bec17d0ff50906120885a8ce714dc021843a81bb0c9406e429d853a0a5c184466b8cae08e415346698912121c8288c3b203518c62b286308ccb1f2c328c4cd02e9193e20590f88253003400481288c7f3adc0968da28a470b44291418387ea060a0abc4a902ad02562588094822f133c08b404f8676013a1aec4b106b900ce28a803286a70bdc1a9461f8b32305a30ec0291915186e0148b968c1b00a4642460380522f4212ec25d0009171e3568d1c8b5f0c9469245238682148a287c31d175d093e014824e86a70c1428742bd8d5a44ba095c12b10b505b6046816c830b385c2fb81ac82fb05f40c24183815e459a0bec18302fa05da132c3170a7506160bc818384ca216c3568183030a0c941a58352854718342d742658546180c19482bd0c060ca41328ed1068e171c151817f103220dc424808b03120b6c70046038d5a0d1c1328ed1221e3fcc86f8345044d099615182648bc703c46ed45dd9a1e33da2bbc34105590a8e79180c082fb053c356817c84cb224c369889682db15dc0558cc2814706040bf84d88043180c44d80c1004216d41938837018200842da832702da132c40c800f003a1b3444987cb10da028c7bb858701220b2470e40218c06030416882650c920abc0b688190622178c01088510c6a0cbc89185dc84cb0a8c0b688190c36180c06082d1004218d4132869d030205fc44080f31d9e3acc0db8eae8c370a8c30185e3855e206418880c105a2213c19785e30691185e7a184da8bc703040b684cb10321d5c3ac87050e16186c20c8635230a11540758107028201dc3fb42a382da206430180c105a21a6444d8021855e132c00780210bc621443e5832f0c2e21b407f885f054620da30dc99510f9185e258841101291836045808d10550a8e0c2817f223109ee20b80f6832717442fc416d8592180c060881909ee060400b802109fe06140b686490cda0b442da82eb064e0a8c08381251136222441b827b0326131443b427b81161fea0c9c889099a170438787911eaa09ea0b6c603018205b440c8193064e226c060888910a204443068e6d00ee1fea306c18502fe03ac07982750c6a22020c9c603018205b440c889b10a220dc3fd832f03262f8a0b6c18105a205b4154460391361b2444b45fb836e2e722eec9951101176625d8ca48bab11ac8cc42418d9e226a11fc3f5085105f619f83251fe505b60c08017004206140928c0b025104ae2f1889a820702b468440c1825613bc0078183004213fc0c2810301fa03043228351069e0d2c11f830904822122060c021001e040c07e8173002e175409280c10bb20d441a7817d02da20822ecc1730baa0d440078017004205cc09280790bb205f60c0818502f9176627b818109fe19b4428810d0566426c749813b1ae5030601080170baa0494007801d0fd6207c422810f0182210c0568e571c8e04ec03c8d4c8bab12c426584190baa136c1c284368bab132c00b80211d52464c29945ad8f92173a158c60b0495040e095889b02ea040c42d84cd04f72204258832d0bc5040e09584ef001e008427f84230c8a040c2ea817504f60ac42fd85ad1092003c00b86150bb217743f345ad908e16b440a87f7110e0c5c230807707050ba62308358856304ac2ea817504f60ac4174861510910ba609585d502ea09ec42385ad102a213c18b8995065e448a158c84910a20ac440c427b884620fc404885905d212a430a87130f1a3d9442b85fb109a09ec1188b3c8bf706040c28343023e197415645e38d9a224a2eec07700f235b22eccb390e0a1d5c18b82bf19760b8c1a445d581e603d4401412b8256057c3568175064a05d4854834b047e3fca2e6c34b061104ae09588188b5f1ffc047880a82571fec010800f01fa212416185c7096a04ac0788ddb01160234436856b0b9a2072095c5d5025612d431684390b5e121c196c41109b504ae2ea83170d5a060c0c2812b01160234411882b10ce053c1958b3906121c140b9832d0eae0d24429412b801e005c03c85c701e204aa2eac4b52152173626685c98816136a2e3c00f003a026c2b5861a8b5f13f42778d9716ea0cac2d842f9896a1f2c20785a11dc10ba64048b3910a907f6017817482db16d44248819030608fc0c28021001e16d407e82b901e230a41848317029608c400b85af05f20cb40c08eb1184e0d140b6883b1c9607f41748c028b5f16bc19f885a8b5f005c01082f982463a4c086882684f70acc15b883e847f003c00b8021029e16d407e82f9024616bc11f881f021a312460c813d18a5))))) (q (q (q (ReplayFast.packedGroup 6 0x16762688797044a181c0638413054201dc6d08db3026e0ae42348d7716ba297c352811f21262ada0bec4cf0d4e1aa47ae86590b3a166430f80c102fa149c1cf837f089e42140b8459d899e104c1d183a10a4a0dc42278a9902e1074e36086a71eba196435c879309ee074c2ce40e788323fc4267814f0d4e1aa432c863109c618d435881d31052424407341f389ce07ca248c49309211a960b481768c0b0a2c30286a49073054481848378a0a365241ac6cb16c520ce35c86a68c0f0d443cb44918922181c1844831815a296a415ccd3018120a635c860519a5209e05780ab13b9209611880f122790d8e251836290471b5c494482190421b5436b86cf16fd207e40f86d70d9e2e0a3afc0f508d21d7c26a482190421b443658afe90432be43638afa903f2bf43658b02903b2bf43688b009037106402a481992da2c0c8af85c0902f0e6401d83a0902b428c0524813921a0fb448a48118a9a15041d047f388da2caa34fc0f316290a8e34f82a2883b0cac23f841d0d7e1fcc805480f95b202344b545a991ce16a2406c5a316e9202e1898311134916a62d489169013054488347fd81de229c07888e087e71ff41f983ed120d1ff648883f9120106ae1d0839b0a360dc2039c0730ffa06ac2738370900f38e46dc80cb1d09184610b839a8c1f183c53f8aff0c2a2b92307c6111502183c53e45d185a21742402c4691235200e26089148e5b11fc39645a99256185447242ad84660ab22ccc5a90b3203023ffccd30ff51ff60398e6f07390a861ff83f507f62c1a0fcc2a103f10956014825489eb13d415e47fb8abe159406047f987ea0fec5864455883a11523b0c20f0ec11fde32a87928feb074c0fc441f8036107c73147f38b4e190a3f8c46d08d22d823f7c7ef12561b4449347ef8d961b1c49247eb8fd627cc36889ee8fd71b2c36389ec8fd327c436589f68fcf24b4363892e8faf24bc36589288fa723fc367892e80d701ac01147538ea6089419647c9862e34823a9c7c5065a19948a8891f09a215ac3a989910f922d3c03b8b3b02ad1f264c8808d16391f165b786d116d51d7e82481488ea71d7c3a98b6484b3096432147ad8e261c2c0a4432d82ea05e426687ad0cca12d4196442b9c6e38942158de08aef069c2bb47ad8f5a2daa3e0c2bf01e234b2160c2c10f7239c438282e318051ec60458d288f5b247c33281790f5a2bbc3d88f230ad62644517808b03962a5a3dbc40b06d20e6a3d6cb6b0f5a2bbc3d8c6d316dd1eb65b5866502f22bbc48f8b1d1e461eb43d882e505c6264454b8cf701e20afc38a87130e761d1c3cc914f145e182c76c47b193221ec454b47b58656365a3d9c7030b851ec625686808f5b0c4418689588f33023c2c281e08f27169c2cb80c08f0f2bbc36b8b6a82db0fec0b647518ea228723acc759136507ae0f281eb06111dbe3b7808f011a250a3b7ca15011625c23b4c6cb04911d7e1ff8b168ccb2dc43af83470df21dbc33287688eff1abc81e476f8ebe247c37c876f0d922c7459b899116de12ac67b808d074a0fc438a87030ef20eec1af80db00ea10442b383a28ee7074408a476f8ebe1da63668b6a8e9f02343a7475f95de1d7c11187688edb3d5c09247698df21d7c0b9891f13220c7c257822513d228bc531808b0ed11d7e37c89910ebe247c0b989e916d62cdc05683f7043e12bc3e68a2e8ebf264437c875f123e05cc06280c707ae27a43ac876d05a639f43b7871d0e0a173c3b8c13d1d111dbe53187c7166d1db60938e590ed704345614769815601dc0ad40b9899202b405c476781e203cc547450f839a143a3b2c337021a1d8e07991828ebf2dac3628b6e8eb302ac0568a528eab0e642a68c5a8e9f02ac06b86fd0dfe1c6c3bb8e9115e5148e1b485228df32d9c5b8873316ce2dc437c82230e9e2dc237ac6f516e11d3e3a786f88ea70ffc1fd8b188e9f08943a7475183122a223a7c91f14c626445178183166d1cce3678aee8e4f2dc437cc6cb16d51bd63638b6e8de702ac19c80770df11bbe0289173009d164e26485bd01621f1c81385928dd71d3c82746e9801a1082339cbbf04da16a48534195832a399c33946e78c6a449a277c32509dd1b9631a81a28dbf08e486b46b98cb21954060469f8ae2402a15ac231056a39c234ac4471f650906267824102e11a360e981d11cc51a2e26590ae8d030c4415f9123172519fe25a84da8c3b194426d40f78c2603da301c75b0dde3c9c1a445d184663d3a2e4cead0e99171e8b787a88a7f2f9c0ba453d80ca43fa29cc4b30b91052603b82c3029114be19090668a5b2fb429686cf0daa2e12296cbed16061b1c58042839726405414145298b2a0302291c567081a0e8a286c03d1da603fa284c1cd186e1d542874507888e110c77545058a0a368c0da8f308a0b06cc0dc8d888a033c7c0df8f7489ff010c44542f585ea3fd227eceeb1dea110c77740dd8a3e15c4060400f801e037227dc00f0a7113de007853c89df003c29744e3801e14b208ac00f02291376007852888e7003c29142a3801e171a150c00f0a190a3600784728487003c2844241801e141a0ffc00f0a090606007850082ff003c27d417d801e1e62095c00f09c5040600781008183003c26e4023801e008a05fc28d0d7d028e265901680430ca4321401d9e6e36a40da8f7a802f132c3e5400f802e) (q (ReplayFast.packedGroup 6 0xb4c26f4289893e28848b884c1015e0a223ffc08f12611fc62368a728fd71b1c5a544518b0216144d741b1836211423b4c46916b90d56163835487e70fec1f9475388d22cc2380c58d1162024446746df9162233c204892882fb20a40be4267862e209212ac26704a914be19d852e8c9f0da432746bd90422bc214bc297203d19f62e987688ce700343a946118cae1b7a303c46321b515b618d856c8b7f128c26a43318662236a2cec7f91025153e3678b4a8a0b174455e420384060f8410044c3865205fc35f448f931603d44af432389aa123c0478b52856b03cc53e4241893e1bfc38187770f4a0ef423b84d4835f28f42c08a428337182431980c0801b1e5c10f800c82fb236c45f80b1122900363cb8225001904ae236892c822f3d0412040bb9fd220fa039c8d70162244a006c797064600343f082b50ad601cc20c84b920161afc2cb812b0a9e02ec08b80c5206643ea05dceab001901ce05d82b50ad61344209800d0fc21e5c0be8073022e06bc8199081099e01440cd40738fc23d0462b81a9001201b4039417d81760ad42b5800d0fc21e5c0d7833f048205a43e18f40801b02ec00682a0822f02ec4a281ae81cf00ec1b8400d8f2e02ec19184d106960d4406382b50ad600340d7841307e6086c07381170d2e1842006d10b03de07940be86bd0ca60af4006883102ed00de41b803700f109064a290a50481039e1be855f01cd113e384870b0f161e8c78984d4856b02ec3eb42a192521b4449641af835e236a148c65f1fed06be4948915117e164c48640e78cb2154a05dc797043e02ec2b580e70f2e0894148844f054201d40d7918f0fd506be15080e7017615ac3cb82250646133c19f9117128a05c41a8811d1e3a085c89c82b5035d0a8607380bb0ad61e5c112844f0542130a22dc5bd17010a8607380bb0ad61e5c112844f067e1ffc1508607014e2a6403b80d902d21c04385845b0fc2420422b445b80ee116c07580fd0322212c236907088b744e442484691075113e1fa83ff16861b1c5a042a180ee0cfc2678291128a05c41a8811d0352212c7f686d105410ad61a68673107d0a863638acc840b1b443638b82835f08140d74291909e2132144c2910e29081636881fb8d962e120e9c65f0cc20a220d7c99f17022d7456782b51549018e0319042831b209c52b80ad136d02ee26881770f2e0d2c1a880bb222e089415084d10826039c267894502e2315c0838061042e1eac1a6803b0092074c0fd81af031907ee1c7834d0092315c0768f33040a20fc5df810b0b7e07ea102c8470c92114420c818d8fe2167205dc797044a0a84268841306460d2c1a8910b031a424454c9033040a113c05d8504889f086c3f083a0840b07942c4825501f906362688177089e1e5c1a584d122160d4411282a10826039c19184cf0ffe25140b8811d0352141401481e503da147418482050ad213cc2a0823b100e063433e845a889f1e5c1a584d122160d44112841301ce05dc11282a10646133c4a28171023a06a41d08d81089e0e8c7d1804708b705f4425441d93e21b444fa419b883a116a0bec6ad03de07940cd817d0d791dfe19d877e8987130c3f5484f8d8e1b44536484b90961b2c5688ffd14e1212e5358ffd1595212642486c70da22d6a261c4c310961bcc426ca710d9629aa425c4c30da21b1c3798a6c90932d7c3658b58908f212436886c7133a29b456688471545212642486cb14d62b2c55088471335212653889a115a22a9c423c3350505211609e8d6490572c5454a826513150a26144882a9087130421ec4a3087906be20c81ae90830df42a08456907f440c1a68272907b0e841cd851b20b520ee6d18d67025e35e221bc0851ecd09064a28f3f048100de01d8037086d20de03080651d5106c60d88452906b257c543808d02ae257a37bd0a3013a1bda073c797043e039a418d14d051520a641480ab106120a64f080af13711ffe00d800d212209023fbc6010d511bde76981228d4b0fd432ac3ff1689184635e87f70d4518061cc825707411416282804881cf039c7a845058a0a36840da8f728a0b06fc8c84501906e141428044ff89fe180441b8611036635842138d908c2336142138d5e8c0306fc0dc8f1f0dee3c6227fc4ff0c0214140da8d9d084e358a300cf750c023ac227fc4ff1d3918062138f6e89ff3cc42138f2a84af00ec8bb421b8092074e0e981c103663e020e9cf9d036e3dca0bec2570611039e3cb822506460cfc30380e7018e074c2af81170caa042c3c986bc822f157c27b847f1fe2053c35181170c5e188414587fe81cf181c3cb833f099e053c112832309a2031c0be841901ce3fc42af8eab09fe104c10d9117071e0e540b884510c22042c21d44ffa24e187c271421b89a2104c15080771b42364c6d9813d0366359402484ff03ca09520bec797044a031c303833f099e05f488b8171023a0d3410d9043071e0e5c8a587fb0c3e0a84024829f08d216767cd81b31efd0a7e41a8b5c843705f43cb833f0c0e133c88b81710f5604741a68f1d2196089426886a71eba197432c8fc90436104c2cc8bbf053e11a485d82c3057229e214fca5f152a0b0c57b8b25015e03c44be421b8f56113c14f417d8f2e08940638607067e133c0a7832309a205f42b2859d0c3e1fec35c86af22961a8c1c3838b0c020c2486481e90435) (ReplayFast.packedGroup 6 0x28419f832522a2003448f83fb0ede01dc236862f05aa194c57a847d0bea02ec6a0446d8cde174c0028b3f04c6378469a8dd707260e342b38de31bba377c6f284690a2640142984241801a199425f84630e02088c236884f134a22c44a5858707f60902236c49f0e2a1c1439d87a109aa0fec49788cf11b60c7442a43af865218bc32982d104660a1a13fc00d04aa1bd42368463097e003437a849f0e02028423b875d17ca2f8413f8463097e127c3f7870f0e261c143c687a109aa0fec1d7891a88ef12fc231849f08ee09fe4a5827f116111de23184bf093e1fcc38287a10b3a1352236c49f15de28bc4c88b6f01222e2c236891f0e2a1c141fd83230ef21e845a784d5097211dc74f8f468deb40a437a8463097e127c3f3827f87f61eca12ac27f04aa0a4c3058e650f6a19cc231875287db18547a64255801a08941f684631f1625b440c87d30e0a0fec3d085be80070c9c0a7834305a208cc771816f04de334c0c782550486000a1f6c73315d909fe339886704fe12e4149860b044a25b457480f307da181a3a9c49f0ea60fec474891b04f622c23a9c4bf09aa1e84382877310561d4c41a486789a208942964865859e31e242bc2dd0a7520de4538b8b11891d9e088810f1171098e3b3895901ea260a0f2c1e504c50b860a584170e9a055c07982e088270754412430f861e0c3450141d184660d0c0a782bd03a20c9c66984128ee723a47ec88b080071dcc001424785ce091a3f7cb8b109e055c3ae8a288ed302347d743b187f6127c03b83b1133e257c365875f134a45444c5476193460ec604680da85c310b417083b08ea703d4303442995264544550441385a218bc0c7816f0486045448744058c96271a102c111021e271a0b6c6a7054e0a942ad8cae82570ccc4eb400d8f2e10a40b6812b1ea20034102890d1436211c8a88761162a2ad441b897a828f01dc15c8146840b10a40b68b2b0da22ca20b6c59d0f2e04ac7a8800d10ca134420982050fde454405084051062023c3b087690af60d4470b816d0572258a0b6cba30ea605b23b4ce330ed216144cf4761928a047c16987609063127c42b4405919e24a4458840512291fbe43284d108261f5c0068509011e16cc0508e3310620a22102c86509a2104c00682050142123c426870117161c543bc87690af62e6c5a286d116911da67a38e33097216143b4816c840b08143f7808f0b661344209849f014238cc14485850b0e2e2c5a18b7f0e0a130423690d890cb10a43cb4863941e1b3c5214429844604aa0b6c49f171605b43828b310f4210a23d9c4d50f661e9242ec947205a10f451248578e02252c514801f02d921464b686cf134914262688508909726b42c389ee904b0d048334281a2060a02410c89f012222ca40ec8a3011e24fa1f6c3ed15c11fe640e86d50dae2e02323c2c30c8d1fce5c98b8b14051fc619a81a11d71170e404802288cf384c0db8e3a825704ac528879708ce170c8a8849f0256297c23488db0646254a36fca750d9629ba2e1c12b14ea254c095800d13fa161c5d18a5a88cf04ac528849f02561e5c204800d11b61fc44fe8953011e0fec1928b8b06461c543828a5f0ef21e8425c84d5201611dc74f42418482170a20eca730da229ba204ca730d8e29d2095c12b093e0fce251897a86470fec046816d81e610f40ab847708ea1c5438987790f1a05b2144c5851d1d05b61de8821085d04ae006812b143624341448797064645442ce8b1508d205b2191c00d0256286c48682890f2e1fcc3fc816d839a25ec7b5856d0e261c142bd878d0f423d1c8c384d50972182c23a8b150d3e10ba095c797051204ac1f98467001a05b48a8841d081245741914409839a10245c5831b0ada1da45ae871306c615ec079878d08ea3d6c8c3441da2a200341f98a2912961c0442b843c82db123c42681cd02da107419f8409063615b48b38b810af6029c2368f47128a2dec25c884b020e2d7415d9198891f28f43688a4088cf04ac00686de82570a24006879710ba04ac047885110c620948a883250142257c002848f08cd218e3cb82890256214442e89a308da0c8e4c083fb09820c8a428c85110b904ae2ce8797051221744588325001a02445c580a10e2a1c4c38287790f1a1e840959151104a23a43fe800508cf2cfc413412b925a04ac26a847708ea0ef42bd8f47230e12e4305891b01e6119a42ec00d119e0fec4318a4122a2007c42e4863801a233c1fd846d10bb252c380885d16a6288242ec6ff04821c142bd81571e8e12e45144289851225ec144890d001a216e50d818316190a2600684d105121f5c284885b134a19f44cf485b839a10242b688598b0e2e0a284ca430cfa28f2144c28910b222c44d2850913012166006894a85130034380884f0e2a1cec14488530306143c5a54853863607344978587107d0a260068853119e1c042b3828890af130451048558b0e3ca2429c00d0fce40a441d8851811e0fec5188b8a909f17045c58a42909b267c36889a290972b3c3688ad290932a943688aa8904315ec410484796521b2c596483f971602445274205840a28ec3688a3e840b1b2c3638a3883f708140fd8b809077268c36389a4906f11a403b82b906360e0a418c5c31e421bfa412c62f0c12194c16a8824904f06246eb482583fe17cc32c86a09043182c8c348138cba))) (q (q (ReplayFast.packedGroup 6 0x1afc7a386390b2a130c11e841d068a2dec08e832106fa1cac02690b706a2087417e82810da20f0a36fc6a505411b6633983eb05422134276848e8da30db413f46c789d6139c33643d187a235e2350c02903d6433233ec7eb169117465fc80c08b7327842de89f08aff06047ee441d803e3d421b1c36917ee36ac84f4245848a064200fc01f148e0d8c00f8003083a083436f43658f021c1a1b1c01f06ca291c0018be708122f9c268822506c61be42bf88d912a227ec25184630e0e1c143d0823f14b115fe2688be70df20894250895311b627f423187070e0a1e8411f8a5a86c72f9c3738a5f14ea254c46d8a5b063e13041fa836286cb007c1b28a4c8a0b13cc56344d5811a022c4ff401f803e134428284d50afe15ac001457f8fae2a9433e8aaa8a0b0d9400f8a83044a135600f8a8d11d2280c0c1895e81c7038c3a643d9903e12ec368416fa08e1a9a05dc64b11e9007e00f816f0642000c05d84bb1a022bd442640bb867e22c44d2883b09420b5403b80bb0cca118c101c98107ea02bc2bf823e817722c403b84cf0ba2045c4b181a105723fb405d863522ba3dd20b7c36512da007e2828003003e05bc19484bb1a022bd4150416f8fce1f4c26887d705aa089426084a3125e233c35581cd0d421d0c3d085b909aa159c02b891b10021c3c389878d02de1be42e888f5066a0684101416f81e61f4c19084a302960ebc7b283d90c161fc40b788f48b73134440284630b711a86497831f0d561f9c3e982d50642052c38285cf100203ac48d86e50c6a23d4138833520dd007e0c1801f065215ac1068d01091d007e05783f50306130426886a10d8e32ac2df84630ce61be4373801e8d8f1344296822520511a861fa84a30a1219cc2318cab047d16e637386f88a0b0d9428280028adb313c0fa90508a0b141419484bb0ad604146808af50af60a84350848e8a0b0eb425184d1046e24545708b4b0ba60c7c3638b49044a0b5451081cd0e0e022c2b6870f0e2a1c4c2bd87410e061cec3c68faf03ba0fac269856700ae17e459885b90db21fc428286f88db303cc20b8f65085a1ad436c89768dab1b5c55246d195ea207a367ca2f0c962822361c3290d85116e22d8b488d971b5455446c39a021fe2350c1cd0ad9195e32b8b568c5f1b3c555434995ea12ec00142e7862a12b41a482e7132506f60de8e5c85db0bb488641c58c5e1a840dd81c51b311a867c381b91b7d1a7e256835a8c5f3eac6d381bd1ef1181e1d491768b4f01bc092459d935606244de45558aaa167409e813f1ad5167676581391b7915567d38ebd027636a22a0c0e120c905be1678233034605bc05280ff0322014400a8c728a6304a43204519801203f2289c0f3095240e224fc31b107d11de01f90f288db0b3c11991610ad242dc2a0804e88bf10642aa43fba09e1bac8cb871d0cea0fea214c015001242621fdc74504cd0fe61d283ae87e73db482043b1863e185459c8ff9093503de20b845f01ed0ebe2628f5283bf32cc0ef4377896210e21acc62903fd0d2604890c717150866256858501222e2c735821886470cac2d385190d850a1e16d882505b109fe82a83a2828f12b43a74053856600661438b92801b044408789c0800700640298b2900061b5c56d40038032014c0068b1d00062ad4594811108c612fc4bd890d07fe16fc0a387a280070064029884716521b445959151162a003458e8463097e13444bd869f02ee24341ff843d079a181c0458a870c16000c50d41d181d61b920a3c70b028d014e00c83f304fe0d1c00c800d0d9e014c58e897b165a118c1888323150e39943ae83af162a074455a4323857e3f64389878d0646286c0c4899305c61a02191c293101a182c7a68b1485c339941d7427f803209fc56d40e381c61c3a13fc01912f60894111890d10b6294212ac8ed0116281211ac2bf061a0d2200cc3650031074615b8358803300643cb40e38f223d5200cc00d046a095413f849f01c607448a8801907f20b8438084bf09aa20c43d085850e0a1ddc5cd8b8b130100668a8827f093e0b8425f832311560fec8168018864712fc24f892907f613541bb885c85c309fc24f8991123e0c8c5a741d1893e1f14247884d097e2e2c38287a109aa0fec15040e3801a08d412a827f1ea20cfc0a7849f0ce612fc21483f90da213543cf87a10f4a1c143c5870308da45441d881d105aa2bd4317865308fa07a40f782bd04e6038c07f812902e2029c5d388b105c2246a1d8c3b10ee511b615080770ec110a633984bf04fe0cfc0a7849f08da19bc8a88429043e074416a8af50c5e194c23e81e903de0af413980e301fe002409481a902e2029c23b83fb1956135223bc8d511e60ae40d09052885312fc24f892907f610a44ae875f130d10a61fd849f06460f34214446d8ce612fc24f82a107f613543cf87a10e0a1e2c4268b9305c221243ae8b5c84ab08d424f800d0e4e12fc231825509aa1e9438182410ed21f5a143c0f10e6909fe23184690f0e1f148a88b4e84ab0fec3eb4241933e1b2c4d24237968a1b2c5a5423584aa09fc7a8879704820c9411a8b3f0142454424f846d08c612fc380823707f613543d087050fe620ac3af895e846f00143fe88cf104e23a211ac33f064a454431782d50ca62bd414385f30bea11f411a82370d4202ec0ff854d073a0a14832827288db) (ReplayFast.packedGroup 6 0x162c438867309ee16143584067821e04444e2404b843e088c1bc9003041e087c1118153067a065c02582f105fe019c21483e70d8e199c31a8c88809701fc24b82f1090a0bfc7e2804b0af609b4004828111ba14dc63e83d50b1601dc5cf8b870572091a136c79b060101fe17882ff00fd065e370848d0926065c22941538446083c10f8153029e3f941bc826c8603237428187ec84db237472487ec80530c04014826c8daf08c40788e228dab102c33f46d1898e043c3b1400380062612365c00311e11b0e00188d28d7f000c4fc46bd800626d2358c00312411abe0018b228d4b000c4cb467d80062c12339c0031209195600186da88df000c2374653800629da317c0031565188e0018a2a8c07000c50045b980062a122cec00311c515fe0018a908a97000c54d454580062a72284c003153d13de00188c689db000c50344e3800628d226fc003143d134e0018a1689a3000c51144bb800628ca251c003133112860018972893b000c4ad448f800622a2234c0031575118e001894e88bb000c52a444f8006276a204c00315150ffe0018a368407080c1ff8409036e3bc42228f94889b316c1bf839888133dc42228ee687ff3e940db8f7484073cc43c28f2c83f711841c141df840607ec0ef43f5934a0f6636489a2879b11342a586771cf50d26256808d02b50cfe28b8e06866b1abc35880c085430c448918994851f12d427b424d80062df2124c0030b39071e0e38aaa84831a147e74203970a2c043668b8083f71b243628afc83bf2c0c3698b82838f1b2455440078006001a0d0c6c916c1060e36689f0822f000c49140b180060924469405380060922026c08d1655007e05880ab11bd000e029801f038e1344227881f00061b5c41186d5133e0f6432984a306222ca42bd853b011a1c543bc8c1d1689000e029801f038e16e4001401f809a080c001811700a6071c0fd81df0306007c1108241011645fc0d08a9507ea210a0c1d0230305045e0ef81c709a244441a481168483014c501420380a6257a0fdc6cb1505077e0e38053009a18ba0e3c04d00a6408c0c1801f038e087c50141c780a6068408b83f509da257a0d0c0531519060e02989be822f014c4744105830210341e940d9857e180a029c4d102f2045c06c810522a20c940298183000605042b584bb14521afc234860b02921274384828f0e0a0ffc0ac89468307041406c9151028208f40028325047a076c59f818905863e320a0c0f101ea262a08bc0d9020a4544192823d11621ff40018fd90ad612ec38988cf0d7e1d1c126410580a6090481187e9067e3f64389870b01e2128c02987d700ee0b0c0a4814109a6118c08386650ce62dec28480a70f990366029884d00a607ec19280030542014c082856b0af6123c04581df0e0d014e3cb82230f2e000c06c89531ea22f9c101866501b219cc0c1805317ce0cfc11e8545058601dc409811712c608c419a81a1038e0f342048730879b2e642008c6881b33d445f382030cca014c7ec833f01e21c4c38587150e060b0c03b81490282134c083913b01b1080e1e68953079a014c5f389a50942118c03b8202879b0f340294409934a19544a5418397ce014c41d8409079a19cc81481830cf90f367ec87130e1603c4231814880a7014c00140bb817624b2029c05309a20b7e5f3817880a71f4c3f388b11fb21c4c3a3856700a6199440988f504ce182c1a886a880a71f9c40182df079a0fac00187d30882014c47a82d309be246c22e892e89bf159c1b4875509bd0b7e001846905be12dc48d42df8fce11a4231891b0cca1034893836905be188c2bf84e2875f02b40b1c0d71bfe058a12ac0610249091e12a8246849b182c18a8189058609320b0c31f0d56043c0a5841701e61d348c1870f0e361e441d781611729014e251805288bb185422e405388c6014a22ec45d04f519563559140856b16fc15a462f8c5e2a0a2dfc0f101ea259a029c11100a516e61ec8a828a8b15144a544a796722c521ecc3d90ff111b6190846c8547122415141c9895207220f5c02903d50fb625383ec889f1fe4532441d883a2912160c31105810a3e24e844e83a70a3c0e942a389020a8a20fc151083d02fe35780be858b06241628f308b2b16e44dc4247903a258211dc23b0a21077612381dc8a9f160c59645458312257a296c94911951306380890c8897153488943e386a615e20d7c1af143505860b083e3089512fe3ff8d8b134d10f686190d50a8a0e82209c153082509a61348eda86cb3d8c2fc429f906e240a12ac08d04a901360268f50846f0c6c527917a841b411422b404d847a10741068221041a013411e841d0006087c1ec420d800608343ae804d047a107411b82230fa6218c21e86e709820fd4332846310a20d942df4237841a1d743eb8509048208dc383808b07ea28c2106c00309a205e4026820d047a1074111829f098208da21ec54f15c10a7e026820d04820a7c3eb850901161a9421e423fa1ce11ca026c003047a107402684d11d36088c296404d809a12fc11e841d0b2a087c150848f08c6213425187070e0a1e842df823f0ca918e61198321205e06422cac4d10d7a1b0c00144c39f76112477c404d8f2e013411e82230839013600187c5009a07ea08ec3a1102e1e6a026c7970ce61b6402680a70dbe0a844269167091d013625d83210eba)) (q (ReplayFast.packedGroup 6 0x102c29c82e1048e1a8c03686350c82406a123c539091a0cec2b285670536090c12380c70c3e08a2123c34f21cd01b62af800f024e0b4c2b285670d4601b410f80c7048d01b602d80a5024e0cec0cc82650c8a3d847fb8cd700da1db2123c2d30676157c10f861f195e3fdc3fd4197848e065a051c5490a1101c62a880710145166e26588088a93152414442818502286a064c0b70191063648a85bd11b501ce0c68073117915fe72581311ca515e637a8f3688b7116c5394509851218fc09881351ac509fe13f83a28317142409f818a8ac3137c575455b8da6268a2a4c12f026e04cc6b3453f876e3382284cdb3026e35da27bc1371af912e61a88ddb000a12e47a385f303590d56232835489db001c284434981560c6c03b834888a3252c301845109c5137e232846115c902ee05d891e828305040e344d5925e24b436488fe897f01bc7a2448f8dbe38541d98e16810b053c24c808502e101ae042806a88eb0d440d68b9f0196363a234c08d192111767a4906a889f051423a8b730e1110265c78e8087cf217c172849e84830f9c343867104810f9e1f38fd70cf63f321f3c6790d1e3f4a1abc07707a90d4e23080f321d61d32170c47f21710b7e2658616819322842c68956816f13540644053897e208445d400d801a0d4400686b30ba602dc0298f2305ad07f640883a882db18046f1400d8d66174c05b805308221acc2e980b700a602a425a84db099a14fc3a086b30ba602dc0298f231da2218405484b509b61334093816d001a070e1bd8b5482db0e541c486a90c5a1fda006c7330b120a2400686db07e21d9c48f40b782da166c2c780b70386090c82f86a6816f05b42c785a30b4202da0e1c16d0386133425a85f509b5070e0b685a30b420b840bc915105a617cc79c8117011e02840e1416d82da3b44204416d83fa05b45f382df0bf2103c0bc416d82da0d4c80584b507cd0d4e0fe816d0bf20c9417ec41102f1070e002800306ae37920b6c44f03fa15842fb855b018205b4113817906a612d40e1857882db15842ad844f018207f47a3918704460d2c16984810d2e05b417e8578889f1884308847f0d750b7e2ad856103fa1764680862105de17420fec5ef03fa0b7c204c22502f10b7e0fe85ed05be0f9e35985d300a60b845ba8003000a045c050808f1bca05e48c382d31cce0d5e6ed81c11bad000e001857f093907fe3038c5a83fb0d5c2d085f1096a136c26681fd0c5a18842a481fe86af12d443885f10c390b9e1dc83b71d810ace8c3872902f10a4e03c806507310916119833b0489099e18b85ac84cb0c8443241a183422d7a0e2ce011cce071435a8e20849b138c35286af03120b9a125c7c909bd08c622e86bd015e113a029c05302f1023e2c6808f09a5014e126815500a50566803826680a7014c11284a300a62f9c0ac82310c5e194c27682650e2a1c0c5d584688463014c0ac8be70462180c26982650b1a12b438a87130ef21d1c133860b230e15ec60e84de8463014c5f38159046216e45c587150e062eac20442318636014c5f3808f03120f9a0accbe70d9619cc2ce848f04620acc0788317095a056438987470496182c149835709ed117605580ad08b9014e029892887770e941f883ba8db71d442a5c10f0222270a006c6db001a2ac2288c9f70d8a27d21b0c4eb06c11416282911489830cd4288414985860b342a5409181ea11840a4408f811e19cc048848e811f023c04584a08503076c14084c08e8b38646f781351a791d06208856707321a9c7ae91788c03180409d81311a6d18066ea81351a6915262b384110a92151c30085348e6b24a447f86cd125d16fe39a892c856b0ad42df89548b9f2a9407885ce8e6b24a436988fe8b5316dc00287fd0b523afa399c7330e6a3b5409a8d828e6b04dc09f8d6e8e673b7479881331b1116962d28eff1f2604cc6d845a58b4a3bac09a8d9e8b4b04dc09f8d748aff03cc2bf45298b4a14a2398c59312fd09fe13f85688e4f3bb46d081351f35070e24484da837b06f46ab8e73036a39a20dec1bd1aa206dc6a741bd838606f2383c04922d645646c946f98dae2ca237acfad036e3dea375c27504660b62283c5071f311b9e1758d048dc30b2416682b915591b7e7c78f9f076a387236dc00d021a273a36cc38700de1ea236bca510b7a2c32346c32b0b2e1fd2181c3030d191b0e14e8f3a8d7f0b1c73d46b186221f022e7caa501ea261a2c5c02f0c4e106426584b51e8e1ab424c80dd0cc20df4299427d896a09f22c1c6352309155e3628b4a8a9f0c442ab426188c20982231c81309d9114607887ad0b9d098615f80f504c110a651e8a410d8a290a20ec4bb0312152a058c41d016108fe19e8321046608fc137415d863605740f0441d84460c56029811683bb081c14e4155800e045a058c0b102aa1afa0e2ce451e72392420081c48163089405841558d86001c20e83150312118c04580f10586055438a87130e761d1c0ee43e781e231d436b43d581b628640aa43d187fa456a1bcc2e5197d0c066f38e1d027a38f2178c2f11d323bcc09c8d7a85e30bc475d812d1b4d0bc6099812f1ad10a2614483d1027e04f46ae42899ae63bbc09d8e9285031c04045897a835f06bc14085850a9d0a0642c8b2884db25042c18978848f11444d3858313a9065e42589d082a7251c144897480ff) (ReplayFast.packedGroup 6 0x3e4c2248fa88193111428340c3882202a2058c3b5077236da042c3b31a7d001e0b981168007000c08b8223000e122426584cd123e02145f380b1117e236c497891b06721b4445840b18822313c29883690be600d4055c293074502160428003044a233c0068003022e001c265891f044a088c055875d032a0d4405880c3121222b446b869f11c9030e0508465059a0b140648e188163045c265891f099a22f445b8465058902ae001811710e215ec00384cb123e13341128223015602c445a40ab8006045c00384cb123e089411180ab11b5001e0018117082219fc00340b1839a02ac45d849f113d02ae84a871d0e0a0a7c27288b0800f001c042c223044a000c2d1406381460dec1d1400780061f2c08b4003810a000c05680ab0401000e0018063002e001a031c00717ce1994042800302e6043c5ca87210e06018c0938351016202242d080d31ca604fc72b40b18446001c0018173010a2f9c332810f00c6049c0584063800e2f9c3328085172a1c843818063011243ba031c063000e2f9c3328085021e000c0b9822301630d4420787cb018a122472a8dc51ca6395c068813d1a9a14c48658e4680c7001c001840f02e60894111805b011e0d3c1a887af0f562f74031849503b214bc3618e8b00ee1422031c0070006103c1a884b3044a018c1e985f316ed023e02d916f0ed90216042800302e6088c0be4085844a001c5f3800302e627dc4d890dd1279018e29b9145016a1d2a001c00309da08f4031800717ce089411181891296114403b82c316a2041c047823f000a440c25b8351174205dc1a580b10c4610645bd84cf010a030a058c4650a4612ea047c225129613b403b806305862d44083808f01230d44051408f89da018c112894b158a1c643ef87130e16001c5f3902b047a114418c911d06c6134430a809108d6056431184630975000e276823d000e0894111808f1d1601dc0588711163e0b0c7c680032272445c00040b189da0d4439c408f881a001a031c225000e2f9c27180b10d4a022c2384007844a088c04780a10b1a001c1a7835102aa13b40ad8063001a2cfc0a48e01083a062425c80f11295056e2c684ed00ee0b0c0e28d3d03121c4458f85e31295018e2a282c30499001e0b98063044a023c2c680a100ee001c29b815b04460d4469e84111a7e35041d98d470be635141ce81bb0fc234ea0adc225000e14dc0318dc100721044149400780ee001c112808f0b1a028469c81b902b63da20dcc22320b1056e0038225011e1634050806300ee34e411280a10822000404a90cb11ee3822031c225011e001c2c680a1044603141188dc70462031405081551c8a10041a88dc91a6606e46e54007811e088c11280a10b1a001c03b841102b60fc403182018446296a0adcd4120b220a46e640638446023c11280a10b1a001c03b835100c634f40e08d450be621c41a440638b1a41640ad8dcb038206cc6e880631b91056e2c680ab015e24dc25689a9039a08dc2bd858710e2277a003c225011e02c40038249067202ac0ad81b50402252c1258602840307340c48201093a3c843a1415b8162089400382490156023c2c680d30dfe1c142518b8b07fd023e04782250501023e047815b0446031403b822501420bec05780d30dfa0d4438d8dcb0f8e0b3449a89d3204a00344ea408f844a0bec0b9808e82b70bec112867d142201dc4b7831b0116056c0b989cc811f134c04784a108e30c6c38b84ec85f7088c528415b8156034c0ad86fd08e20bea1a4c349127a252c4d280ab0a1e01dc39e86ed01a50d262d68a43069227da2d6c5c10e2a1c0c39d850f13d626c22d1c90d119e22c442988da8b4308941118a5c8b3b373c09b8dc48aeb022c0e5431d863e0c744a545498ca2045a298c40b20a110262048f0087a30c441e840d5811a02b41f880d50dfa1bfc38d87050a33215c61f44c39c5238bc2228df288e737dc71584451c75117e2618fb0875f262c252897a860b13241d740d9861a0362140c70105010916167824486070c14181433f8bde031a03fc57b00fd0a8e24b82a285e717a419f402985e600a213ec27d02a910c6791815486c710341b14011866a00421fdcb2b0d922cb217fca730d9229d2173cb490d922d2a123cec905ce378211fc0150a31085e02d8640831b0cb48a88664831704f4013416f83161c9a00cc0f1066e043400c847107f500661638159003219d41414021a016008435d4123865a3d1c33240fd867a0c22070c18d125101b610b816f01fa1aa2004c009042e01b407080fd873e0e84205837a81c30384823806f0d4e0b4c0b9812280db1aa416982d50039002600485650ace1a6c34b806d0cba0a6c12180fd02e6016a07ec33b01c203f4190826f191207bc10f81eb018e125c5fa406d803a05cc0938815096202541c8881a8013002416982d50d3a007600285310962117a004c173048e10c4052806d003a087c2b3833d048e10c40028f230b661a8c2658e0b0012323c85182ff08e608fc3ed8493090a125c3ce4431812a0e2c29942ff8abe159419a8ff71f8a0a943fd800508620bfc17a8575228d091e02d824680db14e40b984cb00d900762af8caf0d46382c10b856702e640cc00e807702fa14266a98d4f0366354200ec0c712520634280801d027e366c0d98d8c848f038409386ef01f901b609382d300b6)))) (q (q (q (ReplayFast.packedGroup 6 0x89a0b6c1cd0ace1fdc5aa86a7208e445c031412d82da04b46a1444782222afa066c1bd1b761c1c22380cf019a34da1e9c52506b61e0c5d985cb07a6100a272c6690f722cc21ecc3d9134111c6823839e88370fc426a41c3802e070a1dbc3b7100e03340688d5a876f35246f4813b1c8102161db8084837306e422a417789ca05dc20d83fd122905de0bb84711219139620d81771689106e594890d07ee2c321bbc41b0bfa0dda271c31502e1019e0338ac1021a279226dc4310009135e0aa85e11e0913464948007121a160445744cf9b4221146d944438eb2247a1d6c5bd12a509fe10f80c483ef11b411e8279060e134c2b583ad03b605cc20683b30cca049c244851721e60d2480c827f0a8607dc221907500020ec64bb87250065007e183856b14ce007c1b483b0803f087c73f856b14ce13441ca80c5000a0d442678555003e116a268c279060e134425044d386720bf2268c30703ea0eca267c5a9058623a2266c3950abe132e2cc83b2897705cc0b484d505b21b843dd44b9859a0b2447d44b7800e22c2173c2e715c10ab616d82ad05b112d620c9168820309ec08044b38b022b6a258c27b20150dd60c8837488bf1b345a5444388be12c422184451df912c634a8ef68317062c12344a384f212861e7848905f9127e17e849d862a126e001817487c7030414683e2892b2ca424a8b2c892f282c0458968835b125c34981ac892f38ec3488e18892b1b3456d447187ee2ca2231c4690eea1df438d87190a3105e620c8432816f02dc0bc401d803a05e222ad00d02f111468c68178831306240bc40c3818605e2059c0b302f111262988178886745240bc41c5838a05e2035c06b02f101c60388178801300240bc441d8b0605e200bc01702f101b6036817888231d2c0bc437786ee05e2207ced702f1103629c817885c30b840bc42df85be05e2205d11b02f102a605481788803162c0bc43ff8cfe05e2147c28f02f10fee345817887df193c0bc43ed8b6a05e21efc53302f10be617c817886bb0d740bc43b9a30a05e21d9d0c102f10ec68c58178805f00bc0bc43af8f9605e21cec87102f10d9e76c817886c716bc0bc435ba10605e21accae702f10d2680881788673132c0bc4319896205e218ac4cd02f105ce0b98178860f102c0bc42fd89b605e2141c4d702f109ee25a817884f312cc0bc4095812a05e2084c10902f109c67618efb02623eda137c0651e89090e219839e8307060c4e5423b836635c2117c72506cd080610181c103663ba20f5c7b702f1074631a908e830f1bc441941178a2227c2089c3fd060d03ee73c813b1c9503d629080e681df2cec2e040b786563b5c80587930bfa115203fc3fb15b5007e4148688803b195c169833b02e60c8431a82330dca080407d86ef0d5209bc32d86310126140c07a8243043e125c19f8bf4800f0074169800722a2000c494890d095a24bc18f8581003e247c89882010c1623a439786b6803f24340018929000e454408b801d125e16040b988bf05a612b4263810f003e087c46d833906b6460c0e888e8803f02842d982810602002414f4007800e23d400f8117000624a4486807f005e182c05b891f1236118413d88e8816f045c48680031252007c169807f096a3d1c32e80a90d4e0f1c3f18117005e18840018929121a1fec48a868d0432233a03fc07f1235007e0018929121a0b54218801d125e0cec1908581063e08cc256891b10021c643ef86b70c163b8c137818720f607ac70188ce803b23d4003c003022e007c8a88929000e243400e832105aa18d435486a3117e02dc1ae8391012902de324890d123e044c497401d917e045c2588279095a0cdc08688e923020564141891f0c1619247f3801d0d15007e48d811702e6007a03fc8e9076224ba00fc90d003e03cc03f8225043e24a446d88bf0b26245203fc2d50846028415c807f020e04340298ddb21961d1203fc43105aa045c001807f0b663bcc0048eba803f08bc1388423000a03bc13c8117121a12b435684b5001a3d1c01783250a3e182c310801f067a087c050803f01ba02dc6f18bcb08c208ec2cd891e816f056405b401f801a03840628e4f02b222dc00f88d085f7087c00180c684e3045c11784b5001a3d1c017856f0a3e16c410f80c6845f23a448684ad02b218544974113863e044419b84c71592460c38e80eb0fb2126c3058271045e0ae408942d18da624a20eac6c51251063e2c68a11011625ba096c12d1be902f605e8c8282f305e418a40f5831e004206cc1d508c209ec4d280f507da03643c742c58d9a2b520eac1d5099a118407a827b084603643c78f650daa0eba0d8c7e103610ade1138345107208240b842b5976a17ec30d42a5813a3d24092429f9bf238f409b8e1c85271bac16d426da08e44041524183830627da126c9f50da6272a125c60b04f9008627984e7007e0082124c2b5000a183c75f4237856e0a82069c0d316d508c636f853f091d054e0a9894b0b0a09b2111c0f301ea24ca100c2d10c6a44c20ecce8d0bce3a0a0eac00d0629073e1ee83df1cf905e60018178839b000c17e41c58996349a0dcc35904f906560ea81cf013501ae25884191d5201ac24c40d381a62b3a0c4c2e1016505de1f883ef1251056e3698ada82ab3c0c2f28f0e8293086c2ef85e71f5a06cc7c440d38c962e02064c4fd0192) (ReplayFast.packedGroup 6 0x1dc1f88da082ab019c1384153856e0d440ec82d716520a240aa80a102a60a0413b85df0bca390a13bce350bae38ca0a9c15500da0b5c1148a1b121a028414481d9042201dc0bb81531b8201240d78f9f03663e0a0a9cdb71a82022c0a9415580da0adc10f833f056e05cc15b821f05ae2ca4144815483b301b415b82d716520a242d982f3043e05cc0aac17704fe1b5c0be8e8280db0b5c59482b7051209dc0b9835105ce07640aa85e51f963eac09e813700da3b320aacf9d1f8204f409b8ec700db01b40aa42e7856e0a2413b835105ae2ca42f085e705ce3e7c7e1813d026e3b2403684d685cf0b5c15b817303b316cc10f81d884ef0b5c13b41d985ae2ca414480c5018e05f436b81d885af000c15bc07f055f003424a4289839a1254144817313ad0a261448b2c852b31bc3904289921a0a541f5897b05122a1c56287150e0601dc48682af043e381452842af92f6243414080ee85130a242648b0c85130b544bd890d07d60a2400e8b1510021c3c38a871b0e062bcc528821f05023eba144c15f156a0cdc3b2810d23062c54075841d0c6a049c354843b072a0a2214ac1cd04ef2ca459586c5165909c633380d31afd005613c8335202e030400a83a7207509be1fe808d1676427212fc65b0d4d065619e819504390976520808b134508de362892e845f0e742b984ee83bb07748214225933e0eb44c04213828a0b8c386420b8a96101a0ffc57b08a907f624d81cd03fa19bc18a817307fe0b9a0fec00d169107e618a840c838f05cc09341c39b7a13dc6d441b79c7619e4720419b843e02820c9c9d7011a24f20b8cb6316ba1b34574416d82ea0b5c0b48944825309ec1ce8323045904760e380f107e903365708a0f12da2bf410c8ada81570f8473a406387ba0f9473b40178e220952008c9510d922532006c01100060734170817506863fc40068b550a6a0a5400b400d80c60734008800302ea0c54205800c80c7159c0e68011000605d418a83af08160b847f884e703fd00b6023840a804b393c3b88e7c802f159c0e6831502e2112c08e400d839a0b842b3800d062a0d0c7f882fd002e0ea440b84f30cb6440429a84590c89005e1ad80aa802307340088017004a000c45888f5012a003403188fd005a2462031c31f0b821c143ab88ff00b30cbc86840258022009402c83af096e23fa02cc01100061522012c347001a199401280110ace07340ba8315075e102c03182af0f7a15343fb40258022159c00681cd0d4e0abc012831502e6102c332805900c723d4458880b05d2246a02cc8eb114a23f447c831f05d1009600b8011001a199449788f5117e2b2438e8fef1161005e00b8025039a0c542058173002223fc45888f5123600b61978236804b08940ba401780b20a02008c567039a0044012802d002e0884050806307460334140812c819b07342698483012a0ce483281c304ba000c15b817480c700b400b8011039a009411080a103120dfc2b3806322060a046fb8e3b02623792031c1cd00220094016801705be19640c4837f0442018a032d0e50009018e050834d1fbe440c14080631bae38240988dea80c702840db82811bb2384c0988dec805b00b402cc49d075d00b602c8567039a004401687550d8e0b84006822100c61ef413b83350cda0ea4826835b06e217e417e84390426082c24690e480c717141b240598ace0734008802d001a08840328b550f7a1f3c1b2402d8ace073429a86a7005a149402c83a906b60bf4244806308060192031c0590a6a14942b386a700c61894032c00305ad018e0c083e280b3159c00681cd0b8a088400185f91ec60ebc023c31502e900b62b3800d039a0e8c1cc8c5b00ca09bc2fc822121fe3d8c1d78489069100960088567039a00940948127062a0ebc205802d0a6a45dc055402d8d8e01643aa40258ace073401290470e5500960e682e10ace1a9c29a810906fa00b41d19045039a134c2428024805b0734170810906fa14d42b386a709a6121404a801722ee428c012c173068a0b5c0cd825f04a6439a008c567039a018c0b68535004a14940c983a1000600b402c84d306fa12140ba816b05ae18241298011044d00b60e6802502da14d4292804705be00b2023c0c51532011a02cc129024e011e1ad831505f900b600686650ace07340b6802503260e8402c802d006a011402380cd076d00b60e6816d0a6a0094292802c832714d429281cd007600b61ad849e804b05b429a80630ace003433781cd0ba60e8c1cc80650dc601640c9852b06fa199400190ff00f2445c881822705ae361c0128fd50002076c11e81f908c200cc138802d088e37c2019c515045e00ca0fcc46703f200b6285802d0e4615620fcc2711f820ed41d841938ace07341cc83a300ca05b429a8063202e000c0ce82df02ea089c16b816b0c1218cc129801082db159c0e6816d0cb2000c0ba819307460e6422690ff208e0d3488b822716f61374373419382da19642b381cd03f213a4290819283f305b400b81cd012a0a142b3800302ea018c34c80e706e20e8454c8045208e2dec6d282d6825b1804096416d8ace0734363875509360c541d7840b01ce07f41b84063839a127c2b386a716aa073418c82790fee411c03180ed0ace1a9c0e6831904f21fdc823854d000605d45aa81ff02da2dec17b82eb00c601941a68f5d03f2)) (q (ReplayFast.packedGroup 6 0x138c36c8945062a0ffc25d403582ea0c540e683ff001a004401a8169044207340fe8189065a008c03f80a10502130a01ac041072a0734008834509c63c74251831507fe00342f985ef006a0fb44a2832d0132073401382d680830c540e683ff00220d14271800d03fa0e6c020861904420844031802307da0b3405085410a5a01fc03d40418bde07341cd831507fe00441a284e3001a07f405e8221006a04540118041008a01fc16b84d50b1a01ea01ac1cd05b21b8403140338b9613ac000403180ee1352008c49b062a07341ff80310cde102c01a915509ce0ebc0fe80110066445c073855d128a1d5412040358936000c0188315039a0ffc1d782d703fa00cc076911700220d0c27187ab001600d2008c1fd0066445c24d8315075e03b400181cd07fe00c4337807f09aa0b5c16682d901620614057808d002100d60e68343128a138c196811508ca0ea401d85f3004d00ce001849b062a07341ff80310cde0ebc03f84d500ee0b5c166814f03b236cc16c82db044e1a3c232867b064e36d419680bb1b7100c6018800309360c5400683ed11f622b448b833109720a82018c03109360c540e683fe8063126c18a83af001a126c00182d701d20c540e68227006a0fb40a0871104b600c401980490b6e095c193802903ca123c58786e080930b5c00181cd00920c9c5df8ee3050a1b8424740338006089c2cf81ef006609cc024c64700be376a019cf170b6d00c624d831507da1c4412d8003044e076c0a782d905b60d0c119823d064e093c13a915504ae00c42cf81e9066a2c3a018c2d7039a04147128247009200c40198427004d050616b800301d2073403b80351a82041603f81fc806b000c113807705ae0734076809d03e2079c01a810505b6191c0ec81fc806b00d416c81a91fda2b4a082c49b062a0734587848305f903a604683d9101d00de18c8419006d02c60e682d90dc239da03fc41b00fd02166d680851a8e02c46d740df92da037c4cf40e582da115a071c4c7021e119407984a9079a0b7402691990cee038a06fc6cd1349034e20b8461085902ee2b181d2816b354c6aa813d1a9502ae25a80b280c707f40558f9100c63e82055c1cf01563e5a043c311010d027e0fe8adc8133118423281a109bd00f601e917d0135025e5ae8afd132a267a047ce5f172901f65a286d315c101e62ad804d16c101c62bd8372809b17240e4403585fe292a00fc01f1cae39e40978e4c803f15fc09e81371c8d006e12689f0802b00545948929011a267a00ac5bf001e203c026855a801f1b4c8af4001804605cc001806700020054183839b00e2146c0f5840d091a006c3fd855f001e199400f81c70cda00d40028090806b0b5405185a501921a8c07c820504d610f401a80de803f0cec03c83210466007a03cc2d30676001432280a30d460a6c1a7801fa1ce334c114401b802a0004038830703d6019c206801b024e11b41f9801f005e321c0478cd680370e6c28d8569102242dc41e8351055205bc00d80770386177c0aa40718002005418383a0803724a448f80bb0ece177c78a400183f2126c0338001060e00540388399102e0dac388864d04aa05d4063822900fa0d442b5861f0cca030400d80790aa5021e18f8afa80fb205c1cc822b04520d4413b856b0d5219941e9801a80f30dd43334071872a0c1c13c84a1223a0e5418384cd02ea07dc00f406786721032000c30704f2134c0fc800080bf0504124400180be0c1c000839500ce128c23d83b280cf0e5410f827700e10006388825505120c1c00a82790732205c1b4864d00f201f4043821f0a6e086c000801b123e199409183250a520f2c12d80970a8e0aa4353806707ee179c1058b351e223bc43418f0880cf034c599806713ca02b472d409785ea052477290cd00ce263451685cf01163752043c01505121c4412a83070732205c326836b065a006c0cf85cb04e101f611080030a6e006c1964071a23a0d2201ac1bf0475006e101801b038206ec78f809f1e35006e00d820103663e142228f7c80373d7c7a584451dbd005604b836b006a005400d807d060e021c05a8389045a103403884d8810f025c1c48035002a006c03e8551056d008e0fc81748037150c1c3834906b20e9c3fd90f2802b00d41838015070e128a00ac035012e0dac00d837d0aa2005200dc27901820e9c0824015801a000c04b838900fa360416c882f06d20dac01a836d060e09e400d8cd7224a00542a6817506860454156401b801a000c04b838900fa360416c82db04660264417836906d600d417c863d06da0efc0c0854d0702008c00d842107920c542d382ad0aee0bdc04340239b020264417802301ca011c1e440e585b203a407282ed0525025e01a8277069100d629e8195006a06d404b8307044e0e8c1b583cb051a17e20cac097045a00d629e81b5012e01f4183827902e60e8c01a840d09a645bc80980711e8a06f40ca817c836b025c1838279071e0e1c26985c6812f0c1c04b81b50a86132a0dac53d012e0c1c1d14099856a0fa430681b5193d025e1c4807d070e09e41838099012e0dac1e0827f22020ade6c08289881a0c54854427f867229241bf83350b8502d613c80c10b32465203ec07d060e09e42a183870a3a03041d38fdd016a104213bc489081901f603e830707460dac1b685cb012609c666b840c83b3) (ReplayFast.packedGroup 6 0x1c441cb8057163d001e003806d008e0ce418a847d00be0114332812313222dac4f48be70175011602f800700da0ce418a8283008a00444f8810f015a018c0bb840880c70044003831513e201b402f899f0e921c743c587050506121c038808902ae17045ae8b8300c6406a038c48908fa0f3c224835f16ba12a407980d2808b0044023800700da017c2328461062a27c45c08b5d133e1d248a8871d17061c1418f8045210e2ca2036c1fd1689017e00380111251001e19c805f123e22c4036892d000e01c4230891a80e3011c19c831500be245445f891f021e0a0c0388b8f00da24b4458814d097a0024003891b095203cc0b08c331d8a393449783db005e182c0bd40719e02177c2f385e51e1a3c2487a8f0a80db017c02388b106a20c5445f8339123e043c23280e3123601b41668eee80db0ce448f846511620c5402d806d11d2190416380f11d6d01b63ae8236800f011c8a8892f0912121c003831f095e01140e883ef211e1c64474857b0c161f7c89f40638ad61d743df405f80be0ce459b898105060c544f085d30912018c0bb806d172a1c743828071144215ac2b68b4b10022cc2038c98105060c6c272406d808e0ce459b834b13020c544f0810f091a122c244847d090e05f4067821f14420c6c1a98b310892406c1b490f70f7e09a421a406380be011c19c8b3713020c544f0810f00c605f410f8a2100ee022c18d835307aa03bc59880f116961d74546406380be0ce459b831513c20a545ca405f87ee018c056805f01320ce405e899080bf017c031833900da26445178ac3066e1ec202fc05f0672121c0368665132228bc308821900022c72036c3f700c602b404c405f862a011c19c806d0006018c1fb85d3091a122c03f8093011e0c8402f863908da08cc167836100b6411c00b83c31912090c1e2406380da0fdc19c8047062a12344f48071000627d4031807b136224f410c808b063601dc16689d701de07ec00089f713c613cc117877e80f7011c2e9821f00f501c62e983f700f6011c18a8071043e26c2038c31507ee01c449e80770432022c18d89d707aa000407580f306ee278a03dc315018a031c2ca882900f501c61fb80ae80db0fdc324806d00e202be03b8315127a011c05782d300be26fc14180f1058636843ee8eb4815f0c5419c89e9008e049c4e3811105720a0c1a88eec80e30fdc19c80ad015e02b403683f7067201c40588a2f031a1f342548b4e816302b41fb809880e302b41fb80c280db0fdc03680ad00e202c4061c099017b0ce423e8665024615ac05dc57b08c62c72058c06d015a0fdc19c80ae80e301b405683f7067201c4057c99101330a543a4407180da19241fb80930132017c038409987ee0ce4367808b16f20c140878ac2811f02b419c80711322257c23280770586023a038c3f700e20262049c33916de09740494071867201c42ba8a2e81330ce45018a970116024e087830480ff174c114407b85063a0a038c749021e1c7c385835480db19242e98339008e0c544f489f508ca192c4e3805f137e24f4078831700da26c410f80c5018e16544148e8880db0fdc045835680c7174c0238315064a045a02fc04706760ce418a848d00a21bbc1198321059e016c3508c7880932cac15784310f6a129c5434045860e19a200dc011003501066ac8e59026a3a2201dc01103bd00e62be842f04962a9201ac2bf07cd00ce2bd82e305620aca018c3eb02e609ec55e8ab5155e12b404683a519ee1c5410c8779141201c41de402b833a10fa001c00300561dac4f4402b840a000e093866706a23bd4166800300620c1c0158f0680070d4477a82cd0006087c17d845b1e2900ae093866706a23bd4166800300562e02018c0a10a5a37f2015c5e50bbe179c0158f1521ea3c42016c1770023000c0e6802d008e0ebc0198011006a003411081cd006217e4858857b014207f426a807f00da0a0403b8e311c6e036c6a086850dfe432c07a8777085611a44c44031802200c400682d9068205d410a894509c612fc08d804080670044006803105b20d0416d86ad0eba115474d827d0652163c209910f07560a1c1048047018609ec35687d509c605d2018c1cd02ea0c541ff8011001a05d41a2831507da088401886e1059a1354164807715fe25ac5068ae5063a43143a680f3014e1c4c27189450e16041c2b08142806300340198031006601d40228175062a0fb40088345029e00d4356827b018606e422a8e9b0b1e13cc2e28039017a36041d580930dd2126201cc1cd2202083c03140338022011411080330072003426a8e9b014224343808d3c8067004401a81fd039a00e46d080330bda36a41f08d53041e36045d983a2806700e40088035008a00340fe81cd0bf2115410a821100fe1eec0198d808073004401a8175068a0114110800d03fa073488e80490bf2115410a908d09c61eac01c803b04360d6403f404982ea0c541f6871104b600440228221001a07343c4827300460ffc858404582ea0c541f6800d0c8e07f40e683ff0b6e092400281cd023a3ad41d7807e808300d40e686fb074100d601a80410b220ce42b1855d001a00440e6817505fa05a4240872d008a0b6432f85f307c5011601a8023039a01042c8817502d2030c1c7800d03fa01fc0b740418022008c02082210141010601a801102ea00341c781cd068a))) (q (q (ReplayFast.packedGroup 6 0x4450540b1802228f2057c011133d02ae008893a814b00444cd409987ee0062049c011018d02260088b28810b001c17e407f89662c0a037c5bb0031013612e8018803b00445c0401980320134042892f02e622fc03f892d1162007448f806f123631f4200406f8022001c03d804d11620224474831700fe24b41638085125e05cc45f801d123e00bc13d84230baa01bc7b68107016d0226026807f125a02144978173117e22c400e891f00f6243425680190eba246c23582cd005e18a4167860b073a1ab4044810700a219840bf87930ae602841408bd50a5d02260799199028a0b743848e6102c900660268085125e05cc45f802f0c1601fc496807b121a23d41668337021a22c4256801911d21d7448d846b01e6113c0b24085802201fc0ea892c809b013447f407f809a000447f404d80f622c403f8085009a022448682bf16ea15ec3da83e7119d0136026891a81130044042807f0f6a10c403d890d12522284460821911bd01fe008807e809b0d1c0ba8089123e2454008808500f6243449488b1062208640268093119d0226008807b010a022448689290132047c48a88b1125a08643e188cf06fa0a3a04cc915002201ec48684a5010a0d1c49488f50b7e22c4218821911d2233c0ac80938c160d9a042c0110109023e0038419215e317c229408980220b42042c3470e6901fe1a385be80fb0484673401d81c6246c017875d0c1623a4078801c80f7001c206402184f60082038c27b017d01be000836280070004001406383fa01f202fc01108ed015618c805480b70004333405784f613ea027c27b217d011e0088568808b07f45a0404384f60dca020c0110459009e008810a803f0ee41ae836f070a1904055401d858e1afc232810f05ba084a006c07704dd00266ac8e890276393a000c351000e1034003800d0816073400e8001003e071c0638173018a454437b800902f20e4c2aa8153096e05f411280b5011a016c07d401f800e00740068173018a102c0e69151081a007c22880c7071a0e2c051805702a612dc0be845d00820894046805e803f00348a88665000e003420581cd003a031c2068173018a45440008153096e05f41028e59003e165411280eb172a43a484e401d843e0074003840d01420a04022401d800e003400081c7043e102c0e69151081a00240508179083a0e4c4308070801b001c00e86a9081a000400680f906f6382c881839f21863602006c007003a1a9c354840d000200340518173214645dc013400d801a00040b9904520b205f400f402788e2028a006c007081a087c0508027001a054c03784b6804f001c00e8f5d0d4e1aa4206800d00021ab41ce8173064a10c431580270e22181463e80430b6215cc07e8007081a00743538f5d000205cc354862b004e1c44218860518fa010c00682288087001c192827b0d5a0a3c32c842106061732013c0a3208e428c1b8839e803b001c0008027038e00741c5914b0ff6010c1ce802f064a10c42b9869702120d2c2484043800e010c0008027008e05cc3d3840d096e013c0be80770169016e09c8dc2809f001c20680430002009c0a9800d096e05cc37b821f00dd0076003840d001a010c0008027008e05dc00e84ce808f05cc8224027800e010c206800d02e6028c1cb838f01da0ffc0c48045004e087c02d4043800e1034006800901f2440c0bb8043071605ba021c007001205cc023840d01f2440c25b855f0002435428680ab0086323c03b804e80bf16743a2404f800e05cc206850902fa087c14087451a6e04dc6a14047800e103402f800901f2440c00681730a1a00043328205008e34dc140821f00f5011e003840d003b01dc25b4001800e000432e86a7003a048400885650d460cec20680090abe0cd4027840b05fa02a41708485038a05dc02383870c8a11e414881530362066c0c58230809f001c000865d0d4e007400483970abe1594351838b07be452c09083350212124c0238645051e0c940ee847f1e6a1acc1c884410cde0d1c28084ff08de1e543f28654808f0c840ee804e803b115c1c582de80030cec0b9801d0cd600040318011008d018e0b9801d0142027410f824521fe11740514047800e05cc00e8047043e011403d80a300b60ffc147839704bd016e05180750cca054c02d84b7098e0234031407b80be19940a9805b098e12dc046807700c7267c089895280b7064c45f404580c601ec02d80450e8a04dc0998d4280f704c40978e1880c737d46f7813f027a34dc02d8045808a432a023c173003a011c02f85b3050206bc14f405fa2a2136a023c00702e600740518027073a00bc1ff9151086218ac2f58397071a0a0402d82630b9e11cc2ed804680b7376c6ea81371bc5011e71f8dfb088a38b2013c6650b660a041808197021e37d46ea813d1bdd0076003833b00b600745c7800d081a0a940138017008e017c10f8199069e018c038839d0b6215cc2f5821c80e316cc0a9806f09a20a04706406f8b6616340d7830080c706940d38207024a0cd40a8829c80bf001c006801d002e031c2aa83d70b2a131c070840d0df208940468177020e05f40b14027802e001c1ff840b081a003402d81ab004e01bc0f99016804f001c1ff82a500b6011c1b88153004e08c409f8084808f0cec2b286a90d4e149414d826d073d007602d8217003a0292022c0070816) (ReplayFast.packedGroup 6 0x42328b368047004c598802301162882011c00102ae11ac00087130e1603cc08a401d809620b2009c001001a01b400080430af6004c0318b0d043e01bc52d4013800215ac006c55700d9002e337800180022d240068173000227d4000800b02761c8438180ad003a026409c400d800200ec0008165001a00d40118013005a0c6c506856b019d00b601a8001005a2d2201ac0010089008e3ae8001001a2d240118a7f062e00b60168307017d00b6000856b008600d456c402380022d2418880230ad6010c01a8b2a804700045a48a410432008c59540138002002c0bd831116c201e407984a90c160acc207827d0af60cac554804d14821a04172815c801b0074000c02d00f6000456d801308622a0c00680cd12da010c18b80358af60062006c013086200b40008a7b013e01ec56b896501e20032016c013086200b401c806d151a01245108585006a2602024c02d002610c4546800b06ce1ed43058b3101b209844f04039805a01ec586402d802610c403d800b005a0224543803900920a040878a1a809310c454383670f6a182c06c8b14807301ec016808912f600044eb812b025e00e438e8a1b0e0a0122016c013086201ec02a802d16ea1ed42bd830f0e02013c00c810f129500b602a83a5002610c403d802d00b20acc1b3857b061e1c0402780191316252c25283bd0efa1d6c39f81050469016602a8013086201ec005860b00fe013c000817500b2036410c8a2880ff182c00984310002002c021857b02ea016404680c280b3257c06c898a80ab00040ba8013086202f4186807b00160154050805916ea15ec00c80ae80b31c04002814d1bc611840744055802610c405e830d00160d9c3da80430c1615ec06c801901a5004e03d80010016054c00984c5074a016403f86ab0d9a0c4c25580df0296023408980190e1e1c5438286b507f21b743bc875702e210540a3835f00aa10cc05e80eb057e099c171823480ff03bc02c800100f6054c06f807702dd016600080df00f6054c000801300b20c7c00c858101e901660008b0280272b8422f806c8017002c00080130081013e05e895f140608645434013801600041968013051e0df402185970862013c3fd81870d821ae4072401b862e0062009c00b0002006c02c801301be01ec0a9807f00320c7c581407f800201fa02cc01b0016000419686cd1696026406f807b02a601640b0401b80f6002c000832d003601b4016815300b2058406f4059814e02b40b1894501be03ec08987050eae016200dc00b000203d2009c00b00022b82005c00b0cca004c00e801b004b05cc08b401b8036050c5a48b85013202b40ac89a28037006c03381530b262d1c2c0802d02a6046c398401b843e29ca009c03b00170094196801b00ce01145a480a50eba025400f801d0016039c10c8b2a8017189c31b827b0d5a053c20c80bb0ae210dc06e8f6701c604944a2837d0016004c047828b0212094427a40e780862902052c0450036019c05280cf808615ec5a481351656030e00c814906221df4574871902ad0296016852d014a055c38a87050e061d5c06b80a7017e251402c8ad2817f2b7c05f8ad90432283202cc31100b1029659780cf16220864513404582f625aa00dc067005a006c5a48045015a042c039c7210e0604e2022c333160100960b9839d0af6009402280e7014a030c0b3806701110096012806716dd01c618d808b00720de40814025873a00bc28f857b02e60c94356827b02ca01c4012833d043e0284296803f0bd6038c27c857103ae04c40398c8f0096130405d877b08321f44844879b025901ce0eb84f9067a0874155835100e6176c71f8bf11c3e130409b82971bf501ce71d8be91c36130409b82971bed00960b98073018a05040498025014214b46e94071966a263c4f3816716350096049814102e601cc0628e89004a04fc1a88e7c804b05cc062807301260504607839d005e147c19286ad1ab20d2c1a881e900e20c24012803704b104d609a817b011a2caa0bdc55b014903ee16280fa820b0b940904019820a39ac0a4400d801a00620bbc425003100e63d880188023004401c403180620062015c0110055001e003840a806f001c01b4129802204a200ac0110029033600880cc812f004404b4171802205c2043c011010d05be1e8801882db004424b801882cf118c00c4165800e0ffa05bc007016d058e008818282c3177400c41178022045a0accfeb003105560c780188043004401040d581aa0062035c00700d5054623a8018829b00442e7414988d200620a3c3bb0031051600881968287004421441418022116a09ec0110b2904ee3a4801882732e9c00c4135901e0062098c007101104be6768018824f059c00c4125800e107a091c2c1003104863cc8018823b1bcc00c40b98172006208dc1470031037e00880de8207040c00c4115a0e2006201fc011007d044e67b8018822342d400c410f83960062086cd290031042e61f8018820b14ec00c40fd97ba0062045c08b003102b60568018811b023400c40fb80222b3a07ac01115f903be0088b8281d300445ae40e780222da206bc0d70031038e00885b081c300442d940cb8196006203bc07700310346068801881b7004457140d38022261a067c01116b1031e00889c8818700444f640bf80222be205ec011154902ee0038498816b)) (q (ReplayFast.packedGroup 6 0x94019802b08ca007c01040258016003400783c7073a0092011c007002100660088319001e0d440428015800200340078173059a005418380a100a6386200ac00d000200142328021060e05e40508053072206b2008c00f02e60034000800f0676001400989e308d6006400882cf04ca01a400a81ed22dd006e0008005059a3ada008c00d0002278c23580050022006c75b801d86a2003a00cc011001e00641a88001001a278c00d846b000a3ada00dc00d04450066000800d001600444f1846b022e003c00281a304ca149c167802904660c84009839d0c5207bc00c801b0a5e044427080810135006e011800e8033002c19d8083003a1f42002c00f02e60064002821700f6117403b800f06a2006a010c00d13d1006e0008013001e006c166821f1b46031423284431aa5007e2008024800b0034005800f003e0064002823f00ce11740138641191e0084015c0010026003c1a882cd17fa2e7c0658bd4804f000404a8013001e11441c5802720060b340a84027801a002c00780218802045a00fc019000a025411f901d08a20fec2a6800b000a43b400f40198032008400782cf000705cc00140218032003c0b9802d01f2425c010802b00790086005801900420c1c007832102e600b407c90970026000c0c886ef048a46e414c820f01f900860078173003200b407c90970056002c00c802d0a1a003c0b980f9212e009c010802e805b0004006800f02e61d7403d866508ca00c4019821f028a038401640338002004c06280148063003c04e80a1054a00ae10f8245000500860108003222a1bba013c00d0026014c0a280e11bf2351c0998e1c80370034000801300f6014c015401980321d740184019801a0004033850d001e05cc4f1846b0036323c00c401b801a0004007817313c611ac033850d01fe40fc00cc351002f00040098015859a0442009c00b001a004c0078015002e1c4401b825b0016005c01b801b0032003c013900f0a4e09947ff402d80a638f2013c001001a004c00b803713c611ac00d8027001e0064190805700ce03b41a8800d0002003c0d68053043e04f41668fa68033005c00d800f006e006200bc00b0036005c282800b001a000400b802d0036003c2fe8013073a0c9402b8637236e4454856807b09e2038c10f813d14d20b341a88578802f003c00d805b0bfa004c0198017032100ce00591b6805b002c007801b00b617f400c802d236e0642016c00f0036006402d801300c244a41a682648033002c7b680188037004c01680170016006c0078013005a000c19d80511c2216dc7b6839d0a3e030411c8351054d006e006800f002600b4001803300a2001c183838d006a0e742bd8039127227644dd801b139d00e6000800f059a0d440644035801a002c08b40338026005a016c02d07be0e3404a402d802600b401880a9071a0832018c00d0016004c08b402d8016003c03e802d0b6e014408c800f059e0c841a6825b18f100b6005800f073a02a428f838d08ae042408c85ff04b6190c0cf82648033002c2db8e11064a040200ac02f022d000e001800d000210144f4401382e6003a008c2cd0001003e008800f12d90046000800f0da602ba007c00f00f600040188010801f000400780350ad6010c016857b0032018a007c00f065a00d4185831706220c6c258840f1506283c305863b0b562ba4016851302ed003e01a8015001e2104009402b859a1d12007c00b0002019c01a86ad002200ac054800f035a02841e38042801f003c0004015806a02a400a804080631b4c0664015806a010c019801500ce00d4356827b0b2e07a40928001006a0cac0338011081e05d4887816b02d2047c15e803105160aec3ae825302221b4c2358ae88067002c000801500ce00d43568011072e00ac00781ac802b019c01a80a103ea010a008c015002200cc0b88039000100ce0088087002a1c24382874d02e1004600a80110066036c01d87090e0a05dc2b5808880770004019801501b600e6079846b022900ce000801104f6005401c80bd01d212a42a7899501ee184c0838713065a1e3401980b68073004400a856b04fa1154044860b0c5212b408987930e261e3407480338002153c23580f3085e07240838415065a0df40594011801a0004356827b002a0b3401980c701b605b405a814f095211ac079815706360e0c38985d500ea1e340838011082a105c05d832d03c602cc03384d306fa0e2c05082a3035a04b417582ef00c900ce00082cd002a0c44074809701620a8438a808b02460b9439d80bd03fe078200ac001001603d4188807b011200d43ae80bd01e2044c3898747002a0b2c036801900661ac201ac00b0075003603b8039006a003406a807b011100e601f803900f6054a01fc15f007e01ec0ba8039006a00341ce8a1b0af601c201fc039001a0264264856b007e0474528403f8ad6087c0164039806a003404681670bae02e416e810c806b02bc00680ad013201cc85e800d006a25ec09d8067132100d60068099015a13242c98953043e252c380812701ae0b9416e86ff0e6e0482006c00d130100b6000815b0111004e00590d30252011a006c013001a0002009c07b0025008e1a88cb68027000485e801300460b340178627073a1ab418c80a102aa00fc06e802d083202ec1a88bd4805b0004005803f0cc600b402f81b6805b) (ReplayFast.packedGroup 3 0x50016000c000800f02e600443d380c5207e323c1fd804b00ba01aa002c005001e0004003821f06a20052002c00d001e05cc0028013012604f40be800880030034007817313c60074000846b001e05cc00880050026028c03d86f70f4e005a003c00d0002001c00781730022004c00c81c7003a02544f182cd08d6368c7cd80d11c31006600280130122003a003c00d001e05cc00c800713c50066000800d001e05cc00280190142004437b801308d60d440fa801b0b120bc407985e50155006613c808480070044001800e8023003c1a8800100160034007817300320044011821f018a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28656 : (runProg 6 (evenMask 217) (s28656,get4 s28656 0) p28656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h72 h76 h78 h80 h84 h88 h100 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28656 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4132 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1169 u24 24),Z5438,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2051 u36 36),Z6136,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2928 113),Z6948,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4670 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1381,Z5606,Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R Z6376 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,(R Z7145 u108 108),Z3061,Z3061⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4868 u72 72) u103 103),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z5751 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z6630 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3394,(R Z7370 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1801 100),(R (R Z5870 u63 63) u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2748,Z6793,Z2748,Z2748⟩,⟨Z3684,Z7606,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1231 88),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨Z2973,Z6989,Z2973,Z2973⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4755 u72 72) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1406,Z5647,Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6430,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),Z7206,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z558,(R Z4894 u72 72),Z558,Z558⟩,⟨(R u93 Z1527 93),Z5808,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),Z6678,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3464,Z7495,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z941 20),(R Z5190 u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5988,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2774,Z6831,Z2774,Z2774⟩,⟨Z3759,Z7708,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4436,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R (R Z5507 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2189,Z6220,Z2189,Z2189⟩,⟨Z2995,(R Z7020 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4800 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1426,Z5694,Z1426,Z1426⟩,⟨(R u45 Z2384 45),Z6516,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3208 u128 128),Z7249,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5093 u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5832 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),Z6723,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z7525,Z3536,Z3536⟩⟩,⟨⟨(R u20 Z1004 20),Z5249,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1957,Z6020,Z1957,Z1957⟩,⟨(R Z2813 u63 63),Z6876,(R Z2813 u63 63),(R Z2813 u63 63)⟩,⟨Z3842,(R Z7797 u108 108),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4590 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,Z5572,Z1347,Z1347⟩,⟨(R u12 Z2246 12),Z6280,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3045,Z7085,Z3045,Z3045⟩⟩,⟨⟨(R u65 Z434 65),(R Z4831 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2492 49),(R Z6574 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3319,Z7315,Z3319,Z3319⟩⟩,⟨⟨Z741,(R Z5129 u78 78),Z741,Z741⟩,⟨(R Z1733 u36 36),(R (R Z5851 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2665,Z6751,Z2665,Z2665⟩,⟨Z3633,(R Z7547 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1987,(R Z6073 u108 108),Z1987,Z1987⟩,⟨(R u64 Z2851 64),Z6909,(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1177 88),(R (R Z5453 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2056 u36 36),Z6148,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2942,(R Z6952 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z247,(R (R Z4690 u63 63) u127 127),Z247,Z247⟩,⟨Z1390,(R Z5626 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3065 64),(R Z7154 u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4873 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1499 93),(R Z5793 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),(R Z6638 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,(R Z7377 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u20 Z894 20),(R Z5175 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1848 100),Z5956,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2755,(R Z6799 u108 108),Z2755,Z2755⟩,⟨Z3694,Z7619,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z5493 u63 63) u127 127),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z2152,Z6192,Z2152,Z2152⟩,⟨Z2979,Z7001,Z2979,Z2979⟩⟩,⟨⟨Z303,(R (R Z4763 u72 72) u78 78),Z303,Z303⟩,⟨Z1410,(R (R Z5651 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2336 45),Z6440,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7210,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4900 u63 63) u72 72) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5813 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),Z6690,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3501,Z7499,Z3501,Z3501⟩⟩,⟨⟨(R Z983 u84 84),(R Z5214 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1906 109),Z5996,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6835,Z2779,Z2779⟩,⟨Z3764,(R Z7716 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4466 u63 63) u127 127),Z88,Z88⟩,⟨Z1329,Z5527,Z1329,Z1329⟩,⟨Z2209,Z6250,Z2209,Z2209⟩,⟨Z2999,Z7039,Z2999,Z2999⟩⟩,⟨⟨(R Z352 u103 103),(R Z4809 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z5701 u63 63) u127 127),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2397 45),Z6528,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3277 64),Z7267,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5099 u78 78),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5836 u63 63) u103 103) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2613 113),Z6729,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3569,(R Z7532 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R u20 Z1014 20) u24 24),Z5264,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1967,Z6032,Z1967,Z1967⟩,⟨(R Z2835 u127 127),Z6888,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3850,Z7810,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4608,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,(R (R Z5580 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u12 Z2255 12),Z6349,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3049,Z7089,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z7326,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z755 80),(R Z5144 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u100 Z1749 100),Z5857,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2676 u84 84),Z6759,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3642,Z7553,Z3642,Z3642⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z5302 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2001,Z6078,Z2001,Z2001⟩,⟨Z2867,Z6915,Z2867,Z2867⟩,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4176 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1181 88),(R Z5473 u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u100 Z2073 100),Z6156,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2959,Z6956,Z2959,Z2959⟩⟩,⟨⟨Z267,Z4709,Z267,Z267⟩,⟨Z1394,Z5633,Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z6406,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3070 64),Z7174,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4879 u72 72) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1503 29),Z5799,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),(R Z6648 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,Z7386,Z3452,Z3452⟩⟩,⟨⟨Z928,(R (R (R Z5182 u63 63) u78 78) u127 127),Z928,Z928⟩,⟨(R u100 Z1856 100),Z5964,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2763,Z6808,Z2763,Z2763⟩,⟨Z3716,Z7697,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),Z5499,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2172,(R Z6206 u108 108),Z2172,Z2172⟩,⟨Z2986,Z7010,Z2986,Z2986⟩⟩,⟨⟨Z320,(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),Z320,Z320⟩,⟨Z1414,Z5674,Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z6500,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7216,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5058 u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1555 29),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),Z6704,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3509,(R Z7515 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z988,(R (R Z5221 u63 63) u127 127),Z988,Z988⟩,⟨Z1931,(R Z6004 u108 108),Z1931,Z1931⟩,⟨Z2783,(R Z6849 u108 108),Z2783,Z2783⟩,⟨Z3793,(R Z7734 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4510 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1336,(R (R Z5558 u63 63) u127 127),Z1336,Z1336⟩,⟨(R Z2236 u108 108),Z6264,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3023,Z7054,Z3023,Z3023⟩⟩,⟨⟨Z366,(R Z4813 u72 72),Z366,Z366⟩,⟨Z1443,Z5705,Z1443,Z1443⟩,⟨Z2435,Z6548,Z2435,Z2435⟩,⟨(R u64 Z3281 64),Z7285,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5113 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5843,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2617 113),Z6735,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,Z7537,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1076 93),Z5281,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,Z6048,Z1973,Z1973⟩,⟨(R (R Z2839 u103 103) u127 127),Z6895,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z3856,(R Z7825 u108 108),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4625 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z5584,Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z6360,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3053 64),Z7096,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4844 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1487 93),Z5743,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),Z6596,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩,⟨⟨Z776,(R Z5159 u78 78),Z776,Z776⟩,⟨Z1763,(R (R Z5862 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2713 113),Z6766,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,Z7579,Z3649,Z3649⟩⟩,⟨⟨(R u88 Z1135 88),(R (R Z5309 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2034,Z6086,Z2034,Z2034⟩,⟨(R u88 Z2876 88),Z6922,(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1192,Z5478,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6170,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2968,(R Z6985 u108 108),Z2968,Z2968⟩⟩,⟨⟨Z292,(R (R Z4728 u63 63) u127 127),Z292,Z292⟩,⟨Z1401,Z5643,Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3082,Z7183,Z3082,Z3082⟩⟩,⟨⟨Z554,(R Z4887 u72 72),Z554,Z554⟩,⟨(R u29 Z1507 29),Z5803,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,Z7491,Z3458,Z3458⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5186 u63 63) u78 78) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5977,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2770,Z6813,Z2770,Z2770⟩,⟨Z3733,Z7703,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4368 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z5503,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),Z6212,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2990,Z7014,Z2990,Z2990⟩⟩,⟨⟨Z325,(R Z4772 u72 72),Z325,Z325⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5681 u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2361 109),(R Z6508 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3201,Z7242,Z3201,Z3201⟩⟩,⟨⟨(R u12 Z579 12),(R Z5067 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1567 29),(R Z5828 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),Z6717,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3530,Z7520,Z3530,Z3530⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5234 u63 63) u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1943,Z6012,Z1943,Z1943⟩,⟨Z2787,Z6861,Z2787,Z2787⟩,⟨Z3821,(R Z7749 u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4546,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1343,(R Z5564 u103 103),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6272,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3033,Z7064,Z3033,Z3033⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4824 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5722,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u80 Z2476 80),Z6556,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7311,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z5121 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5847,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2649 u36 36),Z6744,(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3616,Z7542,Z3616,Z3616⟩⟩,⟨⟨Z1091,(R Z5286 u103 103),Z1091,Z1091⟩,⟨Z1980,Z6064,Z1980,Z1980⟩,⟨Z2843,Z6904,Z2843,Z2843⟩,⟨Z3874,Z7844,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4648 u63 63) u103 103) u127 127),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1360,(R (R Z5597 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z6368,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3057 64),(R Z7121 u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z495,(R Z4852 u72 72),Z495,Z495⟩,⟨(R u93 Z1491 93),Z5747,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R Z7355 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5163 u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1788 u36 36),Z5866,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2731,(R Z6772 u108 108),Z2731,Z2731⟩,⟨Z3675,Z7583,Z3675,Z3675⟩⟩,⟨⟨Z1146,Z5426,Z1146,Z1146⟩,⟨Z2044,Z6116,Z2044,Z2044⟩,⟨(R Z2887 u128 128),Z6927,(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R Z4044 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4138 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1170 u24 24),(R (R Z5442 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2052 u36 36),Z6138,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2933 113),Z6949,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4672 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R Z5607 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6378,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3062,Z7148,Z3062,Z3062⟩⟩,⟨⟨(R Z509 u76 76),(R Z4869 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R Z6632 u108 108),Z2522,Z2522⟩,⟨Z3395,Z7371,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5871 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2749,Z6795,Z2749,Z2749⟩,⟨Z3689,Z7607,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4218,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1236 88),Z5489,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z2975,Z6990,Z2975,Z2975⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4756 u72 72) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1407,Z5648,Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z6432,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7207,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4897 u63 63) u72 72) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z5809,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩,⟨⟨Z962,(R (R (R Z5191 u63 63) u78 78) u127 127),Z962,Z962⟩,⟨(R (R u100 Z1870 100) u108 108),Z5990,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2775,(R Z6832 u108 108),Z2775,Z2775⟩,⟨Z3760,Z7710,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4438 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R (R Z5508 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2197,Z6224,Z2197,Z2197⟩,⟨Z2996,Z7027,Z2996,Z2996⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4804 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5697 u63 63) u127 127),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2386 45),Z6518,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,Z7251,Z3209,Z3209⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5096 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1591 93),(R Z5833 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2604 113),(R Z6724 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3538,Z7526,Z3538,Z3538⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5250 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1960,Z6022,Z1960,Z1960⟩,⟨Z2817,Z6884,Z2817,Z2817⟩,⟨Z3843,(R Z7798 u108 108),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4592 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,(R (R Z5576 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u12 Z2249 12),Z6284,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3046 u127 127),Z7086,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4833 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5734,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2496 49),(R Z6576 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3320,Z7316,Z3320,Z3320⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5137 u63 63) u78 78) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1734 u36 36),(R (R Z5852 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2666 100),Z6753,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3635,(R Z7548 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z5297 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1990,(R Z6074 u108 108),Z1990,Z1990⟩,⟨Z2852,(R Z6910 u108 108),Z2852,Z2852⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1178 88),Z5460,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u100 Z2067 100),Z6150,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2946,Z6953,Z2946,Z2946⟩⟩,⟨⟨Z261,(R (R Z4691 u63 63) u127 127),Z261,Z261⟩,⟨Z1391,(R Z5627 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6388,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3066,(R Z7155 u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u12 Z516 12),(R Z4874 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1500,(R Z5794 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2526 49),(R Z6640 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R Z7378 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z908,(R (R (R Z5177 u63 63) u78 78) u127 127),Z908,Z908⟩,⟨(R u100 Z1850 100),Z5958,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2756,Z6800,Z2756,Z2756⟩,⟨Z3708,Z7625,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5494,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2156,Z6196,Z2156,Z2156⟩,⟨Z2983,Z7003,Z2983,Z2983⟩⟩,⟨⟨Z308,(R (R Z4764 u72 72) u78 78),Z308,Z308⟩,⟨Z1411,(R (R Z5652 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z6444,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7211,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4901 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5815 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z6692,Z2575,Z2575⟩,⟨Z3505,Z7512,Z3505,Z3505⟩⟩,⟨⟨(R Z984 u84 84),Z5217,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1920 u103 103),Z5998,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z6837,Z2780,Z2780⟩,⟨Z3765,Z7718,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4468 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,Z5539,Z1330,Z1330⟩,⟨Z2211,Z6252,Z2211,Z2211⟩,⟨Z3009,Z7042,Z3009,Z3009⟩⟩,⟨⟨Z354,(R Z4810 u72 72),Z354,Z354⟩,⟨(R u12 Z1432 12),Z5702,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3278 64),(R Z7274 u108 108),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2614 113),Z6731,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3570,Z7533,Z3570,Z3570⟩⟩,⟨⟨(R (R u20 Z1015 20) u24 24),(R (R Z5267 u63 63) u127 127),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1969,Z6034,Z1969,Z1969⟩,⟨(R Z2836 u103 103),Z6890,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3852,(R Z7818 u108 108),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4612,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z5581,Z1353,Z1353⟩,⟨(R u12 Z2258 12),Z6350,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3050 u127 127),Z7091,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z459,(R Z4838 u72 72),Z459,Z459⟩,⟨(R u93 Z1484 93),Z5740,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,Z7344,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z756 80),(R Z5145 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u100 Z1750 100),(R (R Z5859 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2681,Z6760,Z2681,Z2681⟩,⟨Z3644,Z7558,Z3644,Z3644⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z5306 u63 63) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,⟨Z2869,Z6918,Z2869,Z2869⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4180 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1183 88),Z5474,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6158,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2962,(R Z6964 u108 108),Z2962,Z2962⟩⟩,⟨⟨Z269,(R (R Z4718 u63 63) u127 127),Z269,Z269⟩,⟨Z1395,Z5634,Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z6408,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3071 64),Z7177,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z531,(R (R Z4880 u72 72) u103 103),Z531,Z531⟩,⟨(R u29 Z1504 29),Z5800,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),Z6654,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3454,Z7390,Z3454,Z3454⟩⟩,⟨⟨Z929,(R Z5183 u78 78),Z929,Z929⟩,⟨(R u100 Z1857 100),Z5966,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2764,Z6810,Z2764,Z2764⟩,⟨Z3719,(R Z7698 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4360,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5500,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R Z6207 u108 108),Z2182,Z2182⟩,⟨Z2987,Z7011,Z2987,Z2987⟩⟩,⟨⟨Z321,(R Z4769 u72 72),Z321,Z321⟩,⟨(R u12 Z1416 12),Z5675,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2357 109),Z6502,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z7225,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z573 12),(R Z5060 u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1556 29),(R Z5824 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),Z6713,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3510,Z7516,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z991 20),Z5229,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1936,Z6006,Z1936,Z1936⟩,⟨Z2784,(R Z6856 u108 108),Z2784,Z2784⟩,⟨Z3794,Z7739,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4518,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1337,(R Z5560 u103 103),Z1337,Z1337⟩,⟨(R Z2237 u108 108),(R Z6266 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3025 u63 63),Z7057,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4821 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1446,(R (R Z5706 u63 63) u127 127),Z1446,Z1446⟩,⟨(R u64 Z2452 64),Z6550,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3282 64),Z7307,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5844,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,Z6737,Z2626,Z2626⟩,⟨Z3591,(R Z7539 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1077 93),Z5282,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,Z6052,Z1974,Z1974⟩,⟨Z2840,Z6897,Z2840,Z2840⟩,⟨Z3861,(R Z7830 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z139,(R Z4636 u103 103),Z139,Z139⟩,⟨Z1357,(R (R Z5585 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u45 Z2299 45),Z6362,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,Z7101,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z472 12),(R Z4845 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1488 93),Z5744,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R Z6604 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,Z7348,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z813 80),(R Z5160 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨(R u113 Z2714 113),Z6768,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,Z7580,Z3651,Z3651⟩⟩,⟨⟨(R u88 Z1136 88),Z5310,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R u88 Z2879 88),Z6924,(R u88 Z2879 88),(R u88 Z2879 88)⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z5480 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6172,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2969,Z6986,Z2969,Z2969⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4730 u63 63) u127 127),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1402,Z5644,Z1402,Z1402⟩,⟨Z2329,(R Z6424 u108 108),Z2329,Z2329⟩,⟨Z3087,Z7202,Z3087,Z3087⟩⟩,⟨⟨Z555,(R (R (R Z4888 u63 63) u72 72) u127 127),Z555,Z555⟩,⟨(R u29 Z1508 29),Z5804,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,Z7492,Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),(R Z5187 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5978,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2771,Z6814,Z2771,Z2771⟩,⟨Z3737,(R Z7705 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4418 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z5504,Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z6214,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2991,(R Z7016 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z326,(R Z4775 u72 72),Z326,Z326⟩,⟨(R u12 Z1423 12),(R Z5682 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2363 109),Z6510,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z7243,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u12 Z580 12),(R Z5069 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),(R Z5829 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z6718,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3531,Z7522,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z998 20),Z5241,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨Z2790,(R Z6863 u108 108),Z2790,Z2790⟩,⟨Z3823,(R Z7752 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4550 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1344,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1344,Z1344⟩,⟨Z2241,Z6274,Z2241,Z2241⟩,⟨Z3034,Z7066,Z3034,Z3034⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4825 u63 63) u72 72) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5724 u63 63) u127 127),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6560,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R Z3287 u63 63) 64),Z7312,(R u64 (R Z3287 u63 63) 64),(R u64 (R Z3287 u63 63) 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z5122 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5848,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2659,Z6746,Z2659,Z2659⟩,⟨Z3619,Z7543,Z3619,Z3619⟩⟩,⟨⟨Z1095,(R Z5287 u103 103),Z1095,Z1095⟩,⟨Z1981,Z6068,Z1981,Z1981⟩,⟨(R u64 Z2845 64),Z6906,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3875⟩⟩,⟨⟨⟨Z194,Z4664,Z194,Z194⟩,⟨Z1368,(R Z5600 u103 103),Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z6370,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3058 64),Z7122,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z505,(R Z4856 u72 72),Z505,Z505⟩,⟨(R u93 Z1492 93),Z5748,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),Z6616,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,Z7356,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1789 u36 36),(R (R Z5867 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2734,Z6774,Z2734,Z2734⟩,⟨Z3677,Z7584,Z3677,Z3677⟩⟩,⟨⟨Z1148,Z5429,Z1148,Z1148⟩,⟨Z2045,Z6120,Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z6928,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4140 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1172 u24 24),Z5445,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2053 u36 36),Z6140,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2934 113),Z6950,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4681,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,Z5620,Z1388,Z1388⟩,⟨(R u109 Z2317 109),Z6380,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3063 64),Z7150,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4871 u72 72),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),(R Z5791 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z6634 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3397,Z7372,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1845 100),(R (R Z5872 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2750,Z6796,Z2750,Z2750⟩,⟨Z3690,(R Z7612 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,Z4240,Z35,Z35⟩,⟨(R u88 Z1242 88),Z5490,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2150,Z6190,Z2150,Z2150⟩,⟨Z2976,Z6993,Z2976,Z2976⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4757 u72 72) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1408,(R (R Z5649 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z6434,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3102 u108 108),(R Z7208 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4898 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),(R (R Z5810 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),Z6682,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z7497,Z3495,Z3495⟩⟩,⟨⟨Z979,(R (R (R Z5192 u63 63) u78 78) u127 127),Z979,Z979⟩,⟨(R u45 Z1873 45),Z5992,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,Z6833,Z2777,Z2777⟩,⟨Z3761,(R Z7712 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z5516,Z1327,Z1327⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨Z2997,Z7029,Z2997,Z2997⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4806 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u20 Z1428 20),Z5698,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2393 45),Z6520,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3275 64),(R Z7265 u108 108),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5097 u78 78),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1593 93),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),Z6725,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z7527,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z1009 20),Z5254,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1962,Z6024,Z1962,Z1962⟩,⟨Z2820,Z6885,Z2820,Z2820⟩,⟨Z3847,(R Z7801 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4593,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1349,Z5578,Z1349,Z1349⟩,⟨(R u12 Z2252 12),Z6286,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3047 u127 127),Z7087,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4835 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5735,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),Z6580,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3326,Z7318,Z3326,Z3326⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5140 u78 78) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1735 u36 36),Z5853,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2668 100),Z6756,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3637,(R Z7549 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u88 Z1122 88),Z5299,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1996,(R Z6075 u108 108),Z1996,Z1996⟩,⟨(R u64 Z2854 64),Z6911,(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4156 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1179 88),Z5461,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u100 Z2068 100),Z6152,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2947,Z6954,Z2947,Z2947⟩⟩,⟨⟨Z262,(R (R Z4706 u63 63) u127 127),Z262,Z262⟩,⟨Z1392,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1392,Z1392⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z7159,Z3067,Z3067⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),(R Z6644 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3437,(R Z7379 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z926,(R Z5179 u78 78),Z926,Z926⟩,⟨(R u100 Z1851 100),Z5960,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2757,Z6802,Z2757,Z2757⟩,⟨Z3710,Z7689,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4336,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5495,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z2158,Z6200,Z2158,Z2158⟩,⟨Z2984,Z7005,Z2984,Z2984⟩⟩,⟨⟨Z309,(R (R Z4765 u72 72) u78 78),Z309,Z309⟩,⟨Z1412,Z5660,Z1412,Z1412⟩,⟨(R u45 Z2338 45),Z6496,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7212,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1553,(R (R Z5816 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2576 49),Z6694,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩,⟨⟨(R Z985 u84 84),Z5218,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨Z2781,Z6840,Z2781,Z2781⟩,⟨Z3767,Z7719,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4470,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1333,(R (R Z5541 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2212,Z6256,Z2212,Z2212⟩,⟨(R Z3020 u63 63),(R Z7046 u108 108),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z357,(R Z4811 u72 72),Z357,Z357⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5703,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2412 109),Z6540,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3279 64),Z7278,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5104 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1644 80),Z5840,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2615 113),Z6732,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3572,Z7534,Z3572,Z3572⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5277 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,Z6036,Z1971,Z1971⟩,⟨(R (R Z2837 u103 103) u127 127),Z6893,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z3854,(R Z7820 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4618 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1354,Z5582,Z1354,Z1354⟩,⟨(R u12 Z2261 12),Z6352,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3051 u127 127),Z7092,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4840 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1485 93),Z5741,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),Z6590,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,Z7345,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u100 Z1751 100),Z5860,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2682 49),Z6761,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3645,Z7559,Z3645,Z3645⟩⟩,⟨⟨(R u88 Z1133 88),Z5307,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨(R u88 Z2870 88),Z6919,(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4182 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1184 88),Z5475,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2083,Z6160,Z2083,Z2083⟩,⟨Z2965,Z6982,Z2965,Z2965⟩⟩,⟨⟨Z270,(R (R Z4720 u63 63) u127 127),Z270,Z270⟩,⟨Z1396,(R (R Z5637 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z6412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3072,Z7180,Z3072,Z3072⟩⟩,⟨⟨Z550,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z550,Z550⟩,⟨(R u29 Z1505 29),(R (R Z5801 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,Z7393,Z3455,Z3455⟩⟩,⟨⟨(R Z930 u84 84),(R Z5184 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1860 100),Z5974,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2768,(R Z6811 u108 108),Z2768,Z2768⟩,⟨Z3727,Z7699,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4364,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),(R Z6208 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2988,Z7012,Z2988,Z2988⟩⟩,⟨⟨Z322,(R Z4770 u72 72),Z322,Z322⟩,⟨Z1417,(R (R Z5679 u63 63) u127 127),Z1417,Z1417⟩,⟨(R u109 Z2358 109),Z6504,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3169 64),Z7240,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z5064 u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1564 29),(R Z5825 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),Z6714,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3512,Z7517,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z992 20),Z5230,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1937,Z6008,Z1937,Z1937⟩,⟨Z2785,Z6857,Z2785,Z2785⟩,⟨Z3799,(R Z7741 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4526,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,(R Z5561 u103 103),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z6268 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3028,Z7060,Z3028,Z3028⟩⟩,⟨⟨(R Z375 u16 16),(R Z4822 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1452,(R (R Z5707 u63 63) u127 127),Z1452,Z1452⟩,⟨(R Z2457 u16 16),Z6552,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3283 64),Z7309,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5116 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5845,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R Z6741 u108 108),Z2628,Z2628⟩,⟨Z3613,Z7540,Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1082 93),Z5283,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨Z2841,Z6901,Z2841,Z2841⟩,⟨Z3866,Z7835,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,(R Z4640 u103 103),Z141,Z141⟩,⟨Z1358,(R (R Z5586 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u45 Z2302 45),Z6364,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3055,Z7119,Z3055,Z3055⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),Z5745,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6608,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,Z7351,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z5161 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1786 u36 36),Z5864,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2719 113),Z6770,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3671,(R Z7581 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u88 Z1137 88),(R (R Z5311 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2039,Z6106,Z2039,Z2039⟩,⟨(R u88 Z2882 88),(R Z6925 u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩,(R Z4036 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4194,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,(R Z5482 u103 103),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6178,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2970,Z6987,Z2970,Z2970⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4732 u63 63) u127 127),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1403,Z5645,Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z6426,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,Z7204,Z3093,Z3093⟩⟩,⟨⟨Z556,(R Z4890 u72 72),Z556,Z556⟩,⟨(R u29 Z1509 29),(R (R Z5806 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,Z7493,Z3462,Z3462⟩⟩,⟨⟨Z934,(R Z5188 u78 78),Z934,Z934⟩,⟨(R u100 Z1867 100),Z5980,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2772,Z6829,Z2772,Z2772⟩,⟨Z3756,Z7706,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z5505 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2187,Z6216,Z2187,Z2187⟩,⟨Z2993,(R Z7017 u108 108),Z2993,Z2993⟩⟩,⟨⟨Z340,(R Z4781 u72 72),Z340,Z340⟩,⟨(R u20 Z1424 20),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨(R Z3206 u128 128),Z7244,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1581 93),(R Z5830 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),Z6720,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3533,Z7523,Z3533,Z3533⟩⟩,⟨⟨(R u20 Z999 20),Z5242,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨Z2797,(R Z6865 u108 108),Z2797,Z2797⟩,⟨Z3824,Z7761,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4552 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1345,Z5567,Z1345,Z1345⟩,⟨Z2243,Z6276,Z2243,Z2243⟩,⟨Z3035,Z7082,Z3035,Z3035⟩⟩,⟨⟨Z406,(R Z4829 u72 72),Z406,Z406⟩,⟨(R u29 Z1468 29),(R Z5728 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),Z6564,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,(R Z7313 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z5123 u78 78),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5849 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2660 100),Z6748,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3620,Z7544,Z3620,Z3620⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5289 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1983,Z6070,Z1983,Z1983⟩,⟨Z2846,Z6907,Z2846,Z2846⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4666,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1370,Z5601,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6372,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3059 64),Z7124,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4857 u72 72),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6620,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,Z7360,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5165 u78 78) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1799 100),(R (R Z5868 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2742,Z6775,Z2742,Z2742⟩,⟨Z3679,Z7599,Z3679,Z3679⟩⟩,⟨⟨Z1160,(R (R Z5430 u63 63) u127 127),Z1160,Z1160⟩,⟨Z2046,Z6126,Z2046,Z2046⟩,⟨(R u113 Z2921 113),Z6930,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4142 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1175 88),Z5449,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2055 u36 36),(R Z6144 u108 108),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2939 113),Z6951,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z244,Z4686,Z244,Z244⟩,⟨Z1389,(R (R Z5624 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3064 64),(R Z7152 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z512,(R Z4872 u72 72),Z512,Z512⟩,⟨(R u93 Z1498 93),(R Z5792 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),(R Z6636 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z7375,Z3399,Z3399⟩⟩,⟨⟨Z883,(R Z5174 u78 78),Z883,Z883⟩,⟨(R u100 Z1847 100),Z5954,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2754,Z6798,Z2754,Z2754⟩,⟨Z3691,Z7618,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4250 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5491,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2151,Z6191,Z2151,Z2151⟩,⟨Z2978,(R Z6994 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z300,(R (R Z4761 u72 72) u78 78),Z300,Z300⟩,⟨Z1409,Z5650,Z1409,Z1409⟩,⟨(R u45 Z2335 45),Z6436,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7209,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4899 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5811,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z6684,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,Z7498,Z3498,Z3498⟩⟩,⟨⟨Z980,Z5213,Z980,Z980⟩,⟨(R u109 Z1905 109),Z5994,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6834,Z2778,Z2778⟩,⟨Z3763,(R Z7714 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1328,(R (R Z5520 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2199,Z6244,Z2199,Z2199⟩,⟨Z2998,Z7037,Z2998,Z2998⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4808 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u12 Z1429 12),Z5699,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2395 45),Z6524,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3276 64),Z7266,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5098 u78 78),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1606,(R Z5835 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z6726,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,Z7531,Z3566,Z3566⟩⟩,⟨⟨(R (R u20 Z1010 20) u24 24),(R (R Z5257 u63 63) u127 127),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1966,Z6030,Z1966,Z1966⟩,⟨(R (R Z2834 u103 103) u127 127),Z6887,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z3848,Z7806,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,Z5579,Z1350,Z1350⟩,⟨Z2254,Z6288,Z2254,Z2254⟩,⟨(R Z3048 u127 127),(R Z7088 u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4836 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),Z5736,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6582,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,Z7321,Z3327,Z3327⟩⟩,⟨⟨(R Z748 u16 16),(R Z5141 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1736 u36 36),(R (R Z5856 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2671 100),(R Z6757 u108 108),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3639,(R Z7550 u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u88 Z1124 88),Z5300,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1999,(R Z6076 u108 108),Z1999,Z1999⟩,⟨(R u64 Z2857 64),Z6912,(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R (R Z3978 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4158 u78 78) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1180 88),(R (R Z5463 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2070,Z6154,Z2070,Z2070⟩,⟨Z2958,Z6955,Z2958,Z2958⟩⟩,⟨⟨Z263,(R (R Z4708 u63 63) u127 127),Z263,Z263⟩,⟨Z1393,Z5632,Z1393,Z1393⟩,⟨(R u109 Z2322 109),Z6394,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3069 64),Z7165,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4877 u72 72) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1502 29),Z5797,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R Z6646 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,Z7383,Z3451,Z3451⟩⟩,⟨⟨Z927,(R Z5180 u78 78),Z927,Z927⟩,⟨(R u100 Z1854 100),Z5962,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2762,Z6807,Z2762,Z2762⟩,⟨Z3715,Z7692,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4338 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R (R Z5498 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2159,Z6204,Z2159,Z2159⟩,⟨Z2985,(R Z7009 u108 108),Z2985,Z2985⟩⟩,⟨⟨Z310,(R (R Z4766 u72 72) u78 78),Z310,Z310⟩,⟨Z1413,(R (R Z5662 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2339 45),Z6498,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7213,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1554 29),(R Z5820 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),Z6696,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3508,Z7514,Z3508,Z3508⟩⟩,⟨⟨(R Z986 u84 84),Z5220,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1925,(R Z6002 u108 108),Z1925,Z1925⟩,⟨Z2782,Z6843,Z2782,Z2782⟩,⟨Z3773,Z7725,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1335,Z5554,Z1335,Z1335⟩,⟨Z2235,Z6258,Z2235,Z2235⟩,⟨(R Z3021 u63 63),Z7049,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z360,(R (R (R Z4812 u63 63) u72 72) u127 127),Z360,Z360⟩,⟨Z1440,(R (R Z5704 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2421 109),(R Z6544 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3280 64),Z7281,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5110 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5842 u63 63) u127 127),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2616 113),Z6734,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,Z7535,Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1070 93),Z5279,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,Z6046,Z1972,Z1972⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6894 u108 108),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z3855,(R Z7821 u108 108),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4620 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,(R (R Z5583 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2263 u36 36),Z6358,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3052,Z7093,Z3052,Z3052⟩⟩,⟨⟨Z466,(R (R Z4841 u72 72) u103 103),Z466,Z466⟩,⟨(R u93 Z1486 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z6592,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,(R Z7346 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5157 u78 78) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u100 Z1753 100),(R (R Z5861 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2708 113),Z6765,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3647,Z7578,Z3647,Z3647⟩⟩,⟨⟨(R u88 Z1134 88),Z5308,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2033,Z6084,Z2033,Z2033⟩,⟨(R u88 Z2873 88),Z6921,(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4184 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1187,Z5476,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6162,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2967,Z6984,Z2967,Z2967⟩⟩,⟨⟨Z283,(R (R Z4726 u63 63) u127 127),Z283,Z283⟩,⟨Z1400,(R (R Z5642 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,(R Z7181 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z551,(R Z4886 u72 72),Z551,Z551⟩,⟨(R u29 Z1506 29),Z5802,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,Z7490,Z3456,Z3456⟩⟩,⟨⟨(R Z931 u84 84),(R Z5185 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1863 100),Z5976,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2769,Z6812,Z2769,Z2769⟩,⟨Z3729,Z7701,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4366 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),Z6210,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2989,Z7013,Z2989,Z2989⟩⟩,⟨⟨Z323,(R Z4771 u72 72),Z323,Z323⟩,⟨(R u12 Z1419 12),(R Z5680 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2360 109),(R Z6506 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,(R Z7241 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z5065 u78 78) u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1565 29),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),Z6715,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3528,Z7518,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z993 20),Z5232,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1940,Z6010,Z1940,Z1940⟩,⟨Z2786,Z6858,Z2786,Z2786⟩,⟨Z3813,(R Z7748 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4530,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1342,(R Z5563 u103 103),Z1342,Z1342⟩,⟨(R Z2239 u108 108),Z6270,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3029,(R Z7061 u108 108),Z3029,Z3029⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4823 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5717 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u80 Z2470 80),Z6554,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3284 64),Z7310,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z5118 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5846 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2646 20),Z6742,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3615,Z7541,Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,Z6060,Z1976,Z1976⟩,⟨(R u64 Z2842 64),Z6903,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3868,Z7840,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1359,Z5593,Z1359,Z1359⟩,⟨(R u45 Z2303 45),Z6366,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3056,Z7120,Z3056,Z3056⟩⟩,⟨⟨Z478,(R (R Z4851 u72 72) u103 103),Z478,Z478⟩,⟨(R u93 Z1490 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),Z6610,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,Z7353,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z5162 u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1787 u36 36),(R (R Z5865 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2720 113),Z6771,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3672,Z7582,Z3672,Z3672⟩⟩,⟨⟨Z1140,(R (R Z5312 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2040,Z6114,Z2040,Z2040⟩,⟨(R u88 Z2885 88),Z6926,(R u88 Z2885 88),(R u88 Z2885 88)⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1229 88),(R Z5483 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z2122 109),Z6180,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2972,Z6988,Z2972,Z2972⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4751 u72 72) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1405,(R (R Z5646 u63 63) u127 127),Z1405,Z1405⟩,⟨(R u45 Z2331 45),Z6428,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7205,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z557,(R (R (R Z4893 u63 63) u72 72) u127 127),Z557,Z557⟩,⟨(R u29 Z1510 29),Z5807,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,(R Z7494 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z936,(R (R (R Z5189 u63 63) u78 78) u127 127),Z936,Z936⟩,⟨(R (R u100 Z1868 100) u108 108),Z5986,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2773,Z6830,Z2773,Z2773⟩,⟨Z3758,Z7707,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4426,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,Z5506,Z1321,Z1321⟩,⟨(R Z2188 u108 108),Z6218,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2994,(R Z7018 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u12 Z1425 12),(R (R Z5692 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2383 45),Z6514,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3207 u128 128),Z7245,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z585 12),(R Z5090 u78 78),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1582 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),Z6721,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3534,(R Z7524 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z5246 u63 63) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1956,Z6018,Z1956,Z1956⟩,⟨Z2810,Z6869,Z2810,Z2810⟩,⟨Z3830,Z7789,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4589 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1346,(R (R Z5571 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2245,Z6278,Z2245,Z2245⟩,⟨Z3041,Z7084,Z3041,Z3041⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4830 u72 72) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z5729 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2491 49),Z6572,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,Z7314,Z3318,Z3318⟩⟩,⟨⟨Z724,(R (R (R Z5126 u63 63) u78 78) u127 127),Z724,Z724⟩,⟨Z1712,Z5850,Z1712,Z1712⟩,⟨(R u100 Z2662 100),Z6750,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3632,(R Z7546 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z1118 u24 24),(R Z5290 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1984,Z6072,Z1984,Z1984⟩,⟨(R u64 Z2848 64),Z6908,(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4668,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,Z5605,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z6374 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3060,Z7125,Z3060,Z3060⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4858 u63 63) u72 72) u127 127),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),Z5750,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),Z6624,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3393,(R Z7363 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5169 u78 78) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1800 100),Z5869,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2743,Z6777,Z2743,Z2743⟩,⟨Z3680,(R Z7605 u108 108),Z3680,Z3680⟩⟩,⟨⟨Z1167,Z5434,Z1167,Z1167⟩,⟨Z2050,Z6132,Z2050,Z2050⟩,⟨(R u113 Z2927 113),Z6946,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4130 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28656 ok28656)
