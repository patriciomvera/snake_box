import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s31691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 94564442800158) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 918834384642506806) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 1062950677531951160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1122437) (lf 100066832859171) (lf 1122437) (lf 1122437)) (node (lf 31339638464533) (lf 94569275064364) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 1144031961552699464) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421687) (lf 882780298319101960) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237015) (lf 139651063988288) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 810742497369554988) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1130517864806744072) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 9002947946860493013028) (lf 3326211) (lf 3326211))) (node (node (lf 125905692598437) (lf 95663954444316) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839618) (lf 95663954591790) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175145129) (lf 85222217875478) (lf 16175145129) (lf 16175145129)) (lf 3473717))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 98962489376798) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 8855401025763917086774) (lf 5704933395) (lf 5704933395)) (node (lf 132507124990184) (lf 1130537660042870852) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988683) (lf 139649252352126) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 1080962877890625588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 1080976068271931468) (lf 1810587) (lf 1810587)) (node (lf 135256306679992) (lf 9076680864566774104072) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1237129) (lf 116561319559252) (lf 1237129) (lf 1237129)) (node (lf 2056347) (lf 954857684640268332) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 738675560435449868) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 972891874627551280) (lf 3211535) (lf 3211535))) (node (node (lf 96218610196615) (lf 1080963973643681820) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973286921) (lf 954858784957300782) (lf 5973286921) (lf 5973286921)) (node (lf 110016382146554406048989228) (lf 1130517866685792292) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244349))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 138546787123230) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632852) (lf 954875276826345536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101521842143284) (lf 1062968269717995608) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 95667109314694) (lf 95668450885678) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 131952670539848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 1080981565830070358) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 8707836057283482812428) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 95660598870044) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 963864884700430380) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 747682759824424974) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 9076861034940148318264) (lf 3440927) (lf 3440927))) (node (node (lf 101716168335497) (lf 112156629106716) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 918833285130879028) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1130531060959739942) (lf 139104127590573) (lf 139104127590573)) (lf 3375437))) (node (node (node (lf 10134560903) (lf 131954482479132) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667154988) (lf 1080981565829988382) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 7986667603) (lf 138546787385408) (lf 7986667603) (lf 7986667603)) (node (lf 2023543) (lf 1108015258624950299) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 107214464090164) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937331252) (lf 1135039058768003184) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6376054815) (lf 698136016694919176) (lf 6376054815) (lf 6376054815)) (node (lf 8523849793) (lf 7674584207470803320854) (lf 8523849793) (lf 8523849793))) (node (node (lf 86441664369572064459407374) (lf 139649252048924) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650796011694) (lf 8855247898978539700270) (lf 139650796011694) (lf 139650796011694)) (node (lf 16577847527) (lf 1107970730014720014) (lf 16577847527) (lf 16577847527)) (node (lf 3244331) (lf 9076770976141740277840) (lf 3244331) (lf 3244331))) (node (node (lf 90068884478223274941366282) (lf 1144046255204073500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 9298077846437966217268) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735783) (lf 138004279394352) (lf 140203907735783) (lf 140203907735783)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 95661806960670) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223433) (lf 1080963973643763766) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695729) (lf 1130538758749208632) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1006739467) (lf 11274879011) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 810743601713020974) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 1135039055815114824) (lf 14564384981) (lf 14564384981)) (node (lf 9372058511608756486326) (lf 1062924286098276360) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 117660831105096) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 819749694476828716) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1130531058946473992) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 972868784883105830) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 98960341893148) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 963865983540854830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261412394) (lf 936833944711200790) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 34637904994343) (lf 918834384642424862) (lf 34637904994343) (lf 34637904994343)) (node (lf 16309215443) (lf 1135007169977778230) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1130522267685158992) (lf 1990771) (lf 1990771))) (node (node (lf 13758734477) (lf 810742501865848876) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424645268) (lf 1080963977402253366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 9372026965513663807564) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 8707836055084459556872) (lf 1024123) (lf 1024123))) (node (node (lf 14563860617) (lf 1080981571400237142) (lf 14563860617) (lf 14563860617)) (node (lf 4362575917) (lf 1135001672419442732) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 882790748511567884) (lf 7315693605) (lf 7315693605)) (node (lf 3162391) (lf 1071975465952673840) (lf 3162391) (lf 3162391))) (node (node (lf 127004935774343) (lf 116553870213148) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745221) (lf 963865984212058158) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873101) (lf 1071946881670430756) (lf 132507057873101) (lf 132507057873101)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 131948912115742) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 1135019264605519936) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1130538760896692312) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14026924169) (lf 918829992434565166) (lf 14026924169) (lf 14026924169)) (node (lf 101717107859607) (lf 112161461108812) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 9372026971011221946454) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 7969741115451901263886) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269907) (lf 116553869934620) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 1080958476085887020) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 828747553117241358) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 8781587035567761784900) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160357) (lf 116554675683356) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 1080962874132135988) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 1107976778201088038) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408207))) (node (node (node (lf 11208417415) (lf 107213926793246) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 138546787385374) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1144052852273938496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 1099009161364930670) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1220629) (lf 107214598111286) (lf 1220629) (lf 1220629)) (node (lf 171528109367348) (lf 6715398563727063498796) (lf 171528109367348) (lf 171528109367348)) (node (lf 17114587351) (lf 1130485978969063432) (lf 17114587351) (lf 17114587351)) (node (lf 8389533793) (lf 7674593222366639472676) (lf 8389533793) (lf 8389533793))) (node (node (lf 352291) (lf 918828887084204060) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 819750794525327406) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282160193960349040712) (lf 85222083657748) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506477) (lf 9076861061328427384936) (lf 3506477) (lf 3506477))) (node (node (lf 11745452171) (lf 11274879006) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 9371900851529957670964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 138004682096688) (lf 140203773452463) (lf 140203773452463)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 95663954444318) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418185) (lf 100062001168438) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 1130522266879852612) (lf 7584161873) (lf 7584161873))) (node (node (lf 24740957888523) (lf 117660831776854) (lf 24740957888523) (lf 24740957888523)) (node (lf 93091568025196665124454420) (lf 954858789789138990) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1007709) (lf 954875277631717452) (lf 1007709) (lf 1007709)) (node (lf 16577798361) (lf 8560117987306438590472) (lf 16577798361) (lf 16577798361))) (node (node (lf 14429642899) (lf 138551552344136) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 94562832351276) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 1130534357481406472) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 9076861025044543668262) (lf 3227913) (lf 3227913))) (node (node (lf 8412526037914533249156) (lf 98962489376796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 1144009971320029230) (lf 5436416069) (lf 5436416069)) (node (lf 16040943787) (lf 1071941933532561430) (lf 16040943787) (lf 16040943787)) (lf 3277113))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 1080963973643681822) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 9372080996614564446262) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 1071971070926241872) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750411) (lf 918828892922937388) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772698647) (lf 117659019165760) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 9298122900026426048596) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 9003074032256896827400) (lf 2072827) (lf 2072827))) (node (node (lf 1777813) (lf 131954482479200) (lf 1777813) (lf 1777813)) (node (lf 4094074909) (lf 8855355984270085161004) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 1044920335097200652) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 7969876246530466807864) (lf 3375389) (lf 3375389))) (node (node (lf 6715398561535624495238) (lf 138546787123228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852041) (lf 1080959575597514798) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900154029) (lf 137999849750566) (lf 130307900154029) (lf 130307900154029)) (lf 3195205))) (node (node (node (lf 73735) (lf 95660598911004) (lf 73735) (lf 73735)) (node (lf 35737416622125) (lf 963882476215304222) (lf 35737416622125) (lf 35737416622125)) (node (lf 9002984002601856041108) (lf 1080980466318344256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549813) (lf 1130534363923857512) (lf 16980549813) (lf 16980549813))) (node (node (lf 1712269) (lf 1080959575597105187) (lf 1712269) (lf 1712269)) (node (lf 7010591510958326464662) (lf 1144030864859971668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 1144052852273938528) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 8781623034677966864398) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478020865789331144716) (lf 138546786844700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 9372026947921477763116) (lf 4228309023) (lf 4228309023)) (node (lf 909415) (lf 1130517865209397262) (lf 909415) (lf 909415)) (node (lf 3309861) (lf 9002983993249698086980) (lf 3309861) (lf 3309861))) (node (node (lf 1044936279962468516) (lf 117654187327516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114947140) (lf 963869282075738164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 138001057775664) (lf 1957999) (lf 1957999)) (lf 3375445))) (node (node (node (lf 1188989884648439812) (lf 13087014942) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16308953267) (lf 1144052852273938462) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 1135019264605519944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 7969660047360073564168) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645083369476) (lf 1135014320695902262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515703) (lf 7895990184446622285868) (lf 1515703) (lf 1515703)) (node (lf 843877) (lf 85221278351368) (lf 843877) (lf 843877)) (node (lf 1729450434148171840) (lf 7674674287159932289060) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1400995) (lf 1080958476085461020) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 819750796135940142) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800392) (lf 1130517865612050452) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3522863)) (node (node (lf 26941055131661) (lf 138549740404766) (lf 26941055131661) (lf 26941055131661)) (node (lf 663627) (lf 9371909858729212428340) (lf 663627) (lf 663627)) (node (lf 1144046262788374702) (lf 138005219033136) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3195253) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 98960341893150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948557) (lf 8855355989767643299894) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 1130533261996294212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42334217805837) (lf 131952670957680) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 1144009974139043886) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 963882476886474828) (lf 1827037) (lf 1827037)) (node (lf 16443580601) (lf 8560172030501967134728) (lf 16443580601) (lf 16443580601))) (node (node (lf 963870385950048390) (lf 112163273048140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 1080958476085624876) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1130538755527983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 972885277557686320) (lf 3178765) (lf 3178765))) (node (node (lf 10847144907794593103878) (lf 918834384642424860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973352521) (lf 8855355985369596788782) (lf 5973352521) (lf 5973352521)) (node (lf 68727060930605) (lf 90170355744804) (lf 68727060930605) (lf 68727060930605)) (lf 3440955))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 116553870213150) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045589) (lf 6443040832) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 1107999867945271376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154370575) (lf 107213927219244) (lf 3154370575) (lf 3154370575)) (node (lf 65424633258007) (lf 139649252048960) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 1144030862041153620) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 972854491231944716) (lf 2072701) (lf 2072701))) (node (node (lf 1777801) (lf 1144046259834699888) (lf 1777801) (lf 1777801)) (node (lf 8389107741) (lf 954857685445673004) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 1107970729880502284) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 7969930289725995352120) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 6443040796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614411) (lf 9372026949020989390894) (lf 614411) (lf 614411)) (node (lf 139104396091597) (lf 936839992360697894) (lf 139104396091597) (lf 139104396091597)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 112163272884252) (lf 2617434119) (lf 2617434119)) (node (lf 1369129474381430828) (lf 116554675683358) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5973401683) (lf 1080981565829988416) (lf 5973401683) (lf 5973401683)) (node (lf 139104664461525) (lf 1071986464089030764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 819754099167117364) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1144031964371599446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620447) (lf 90170356359204) (lf 8523620447) (lf 8523620447)) (node (lf 1148555359906676926) (lf 8560117993903508357140) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 34636696838159) (lf 11274879004) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 7527082325669036064814) (lf 8523341855) (lf 8523341855)) (node (lf 843815) (lf 1062934733740933134) (lf 843815) (lf 843815)) (node (lf 3227943) (lf 8560262142076933308496) (lf 3227943) (lf 3227943))) (node (node (lf 1400875) (lf 131948912312348) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 7822338320538517733428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735087) (lf 138002668585008) (lf 8523735087) (lf 8523735087)) (lf 3424599))) (node (node (node (lf 145140366778372) (lf 95668787241006) (lf 145140366778372) (lf 145140366778372)) (node (lf 31339638579237) (lf 94569274867756) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 1135023662652096584) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7674584199774221926408) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 117660831105088) (lf 12147925125) (lf 12147925125)) (node (lf 1515689) (lf 810742495222071340) (lf 1515689) (lf 1515689)) (node (lf 843811) (lf 1130504670667014152) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 7969930278730879074340) (lf 3219847) (lf 3219847))) (node (node (lf 10773348923200854310916) (lf 95661806960668) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565910847266820) (lf 95662343979054) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257833) (lf 1071941933398343700) (lf 15638257833) (lf 15638257833)) (lf 3309873)) (node (node (lf 26941055082509) (lf 94562832187422) (lf 26941055082509) (lf 26941055082509)) (node (lf 614415) (lf 9298239976024551850036) (lf 614415) (lf 614415)) (node (lf 62129856946281) (lf 1130517868027969592) (lf 62129856946281) (lf 62129856946281)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 155653) (lf 155653)) (node (lf 90671650296583557193433100) (lf 1080958476085461022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448841) (lf 954863182198341686) (lf 5436448841) (lf 5436448841)) (node (lf 7584211025) (lf 1130533261190987832) (lf 7584211025) (lf 7584211025))) (node (node (lf 11342520453) (lf 100066833752118) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864357) (lf 1080958479844114476) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549287205854937160) (lf 131948912312392) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310323415) (lf 936823494652854280) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650327059) (lf 112155286896675) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 8855247897879028072492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 972862740790706184) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 9076734923155465437220) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 1080959575597105180) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 1080959575597252654) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080992019110461608) (lf 137998776008726) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3277175) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 1080962874132037662) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430150867) (lf 9298122883533751631926) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990160) (lf 1107993270875504708) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13758472331) (lf 139651064332414) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 1144013272673927220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 1135019264605683788) (lf 1827027) (lf 1827027)) (node (lf 135256306548920) (lf 7969930263337716285448) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1515671) (lf 1080980471888609364) (lf 1515671) (lf 1515671)) (node (lf 9224227824150015983770) (lf 963864884029227052) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 747682759690207244) (lf 7047258149) (lf 7047258149)) (node (lf 3424531) (lf 1071971067906097200) (lf 3424531) (lf 3424531))) (node (node (lf 127005338443943) (lf 1144014369366392860) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028745) (lf 8855392014166615818286) (lf 7047028745) (lf 7047028745)) (node (lf 110016824868412175078228012) (lf 972867689868099620) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 139646432968734) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 963882476215304256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549875) (lf 1130533263338471512) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171597) (lf 107214061174830) (lf 1171597) (lf 1171597)) (node (lf 93696104703966975552176150) (lf 138549740404808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369941) (lf 1135024762163822678) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 9076861010750892507148) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 237595) (lf 98959536406556) (lf 237595) (lf 237595)) (node (lf 138551150149804) (lf 8855401020266358947884) (lf 138551150149804) (lf 138551150149804)) (node (lf 15369543845) (lf 1130494775464869902) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 7969930296323065118788) (lf 3473695) (lf 3473695))) (node (node (lf 128105521160359) (lf 1080976068271767580) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921925) (lf 954862082686713908) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 1062940781927301158) (lf 130307497500845) (lf 130307497500845)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 138551552344092) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 1135024762163740702) (lf 1466419) (lf 1466419)) (node (lf 5839151127) (lf 139646433230912) (lf 5839151127) (lf 5839151127)) (node (lf 69826975031351) (lf 1108015261108060268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 1080971125033140276) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937331252) (lf 1144046258022760560) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1040479) (lf 698139315229851656) (lf 1040479) (lf 1040479)) (node (lf 8523751521) (lf 7231952421693516349462) (lf 8523751521) (lf 8523751521))) (node (node (lf 1335331) (lf 783720896249823260) (lf 1335331) (lf 1335331)) (node (lf 4362592313) (lf 9297969756748374245422) (lf 4362592313) (lf 4362592313)) (node (lf 16040911015) (lf 1130538755930636302) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 9076861048134287851600) (lf 3375405) (lf 3375405))) (node (node (lf 11745468587) (lf 1144052852273938460) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 9371864822732938641460) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 129752774836272) (lf 132507192058031) (lf 132507192058031)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 95662343831582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965257) (lf 1135007169977516086) (lf 7583965257) (lf 7583965257)) (node (lf 7584194641) (lf 936856485035114564) (lf 7584194641) (lf 7584194641))) (node (node (lf 9597722763) (lf 11275624520) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 819750800967778350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777879) (lf 1144046255204073544) (lf 1777879) (lf 1777879)) (node (lf 16577896681) (lf 1098953083654111240) (lf 16577896681) (lf 16577896681))) (node (node (lf 10256777031044682629126) (lf 6443040803) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548443) (lf 7822239236948668891180) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 1062934733338279944) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 7969876236634862157862) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 918833285130780700) (lf 125906229502117) (lf 125906229502117)) (node (lf 712777) (lf 95663954657326) (lf 712777) (lf 712777)) (node (lf 16040960235) (lf 1044920335768289302) (lf 16040960235) (lf 16040960235)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 954863182198259742) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 1144014369366736950) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 1044949473161969744) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835717) (lf 94568939323436) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 1144014372185554998) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 9372081008709192351820) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 8781623031379431981064) (lf 1040507) (lf 1040507))) (node (node (lf 14564139159) (lf 1135024766928781398) (lf 14564139159) (lf 14564139159)) (node (lf 4362575901) (lf 1144008871808401452) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 1130511268005314572) (lf 7852564549) (lf 7852564549)) (node (lf 3211543) (lf 1098997064119550000) (lf 3211543) (lf 3211543))) (node (node (lf 100617059360903) (lf 117653516058652) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 8855401021365870575662) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873069) (lf 1098968479434702884) (lf 132507057873069) (lf 132507057873069)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 3211649) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 138546787188766) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406084) (lf 1144026463994478656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 1062977065811017832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1712271) (lf 918841538044854318) (lf 1712271) (lf 1712271)) (node (lf 135802102669479) (lf 1080976072030158924) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 9372081014206750490710) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 972855590743572494) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269899) (lf 117653515780124) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 1135001672419639340) (lf 4362592287) (lf 4362592287)) (node (lf 860263) (lf 1130504671069667342) (lf 860263) (lf 860263)) (node (lf 3195173) (lf 8560262135479863541828) (lf 3195173) (lf 3195173))) (node (node (lf 128104447385737) (lf 1080980466318344220) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 1135006070465888308) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 1130538757541249062) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457359))) (node (node (node (lf 747680011046158471) (lf 95660598911006) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12148170899) (lf 139646433230878) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 954875276826345544) (lf 135804250415255) (lf 135804250415255)) (node (lf 113039213249465437307715638) (lf 1108016360619688046) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 29139004465171) (lf 954870335600754742) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 783720897457799212) (lf 12416639157) (lf 12416639157)) (node (lf 17047478486) (lf 738675560167014408) (lf 17047478486) (lf 17047478486)) (node (lf 8389533761) (lf 882795691481890852) (lf 8389533761) (lf 8389533761))) (node (node (lf 417827) (lf 954857684640038940) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 7527091332868290822190) (lf 1614019) (lf 1614019)) (node (lf 1621357445551800420) (lf 882790749048438804) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359023) (lf 9076870070726705397868) (lf 3359023) (lf 3359023))) (node (node (lf 15772016811) (lf 112161460944926) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 963869282746941492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374758) (lf 134150821412912) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1080959575597105182) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 1135007169977581622) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161841) (lf 1044942876092203076) (lf 7584161841) (lf 7584161841))) (node (node (lf 42333143932939) (lf 11275075619) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716973740197) (lf 95668786692142) (lf 101716973740197) (lf 101716973740197)) (node (lf 680011) (lf 8855392030659290234956) (lf 680011) (lf 680011)) (node (lf 16577798329) (lf 8707691939896383438856) (lf 16577798329) (lf 16577798329))) (node (node (lf 12282159239) (lf 139651063988296) (lf 12282159239) (lf 12282159239)) (node (lf 1564827) (lf 954857684640202796) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 1098963530357309448) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 882806686598234160) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 1080962874132037660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 7822338317239982850094) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023324234301610) (lf 1130534358420930582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309881))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 1135007169977434142) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610181) (lf 112155286896704) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1130534362313244752) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080497675) (lf 918841537910636588) (lf 2080497675) (lf 2080497675)) (node (lf 65424767508519) (lf 11275075648) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 9371909876321398472788) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 9076861008551869251592) (lf 2089211) (lf 2089211))) (node (node (lf 14563844233) (lf 138551552344160) (lf 14563844233) (lf 14563844233)) (node (lf 8389107765) (lf 9298077842039919706156) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 1062934733606715404) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8560172056890246201400) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 139646432968732) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874249) (lf 1135002771931267118) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091621) (lf 1130504672680280102) (lf 139104396091621) (lf 139104396091621)) (lf 3227973))) (node (node (node (lf 1543626759) (lf 107214061027356) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688749) (lf 112156629106718) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 1135023662652096576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 1099005862830047336) (lf 16443547861) (lf 16443547861))) (node (node (lf 1712265) (lf 1080959579020197934) (lf 1712265) (lf 1712265)) (node (lf 9076653869361651925158) (lf 117659019247702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 9372081028500401651824) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 9076861011850404134926) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164998020038606868) (lf 139646432690204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 9372080991117006307372) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 972862741193359374) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 9076770969544670511172) (lf 3326245) (lf 3326245))) (node (node (lf 1044928033423917192) (lf 1080981565829988380) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 98962489540660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211051) (lf 107762541953072) (lf 7584211051) (lf 7584211051)) (lf 3424597))) (node (node (node (lf 1188989884648439812) (lf 131954482479134) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16308920467) (lf 783720904437121068) (lf 16308920467) (lf 16308920467)) (node (lf 1108004270019068054) (lf 1144026463994478664) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 6124994647185017716744) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1144021519950659638) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 783720899605282860) (lf 12416622761) (lf 12416622761)) (node (lf 942181) (lf 137997836484616) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 7674728330355460833316) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 1135001672419213340) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 8855256906177794457646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551784008) (lf 972862741596012564) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3178801)) (node (node (lf 59926672416811) (lf 783720896249823262) (lf 59926672416811) (lf 59926672416811)) (node (lf 778321) (lf 1080962874132398132) (lf 778321) (lf 778321)) (node (lf 1144046262788341934) (lf 882806692436803640) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 918833285130780702) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16107839692) (lf 954863183003811894) (lf 16107839692) (lf 16107839692)) (node (lf 132507192107217) (lf 1071964473856475204) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887652997285959254020) (lf 131954482937968) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 98967321313332) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 8855401037858544992332) (lf 1810643) (lf 1810643)) (node (lf 16443449529) (lf 8707745983091911983112) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237141) (lf 1080976073842098252) (lf 1237141) (lf 1237141)) (node (lf 2056371) (lf 1135001672419377196) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 1044942872669356080) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912192639614982) (lf 954863182198259740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047094345) (lf 9298077843139431333934) (lf 7047094345) (lf 7047094345)) (node (lf 62129722466349) (lf 828752501791981604) (lf 62129722466349) (lf 62129722466349)) (lf 3473723))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169894) (lf 117653516058654) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 131948912115776) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798452) (lf 1130538760359821392) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9961448981879698046982) (lf 1080971124496269356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 112161460944968) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 9298239993616737894484) (lf 6510321741) (lf 6510321741)) (node (lf 8389566573) (lf 7969876222341210996748) (lf 8389566573) (lf 8389566573))) (node (node (lf 1777849) (lf 1144052856904466556) (lf 1777849) (lf 1777849)) (node (lf 95509714830349899516968988) (lf 8855392013067104190508) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906676933) (lf 698139315632504846) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8707836081472738623544) (lf 3522845) (lf 3522845))) (node (node (lf 101716168335525) (lf 138546787188764) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 9372080992216517935150) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 1130517866820010022) (lf 139104396091565) (lf 139104396091565)) (lf 3260743))) (node (node (node (lf 188423) (lf 116561319460892) (lf 188423) (lf 188423)) (node (lf 11216124835161333678124) (lf 1080980466318344222) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7986683991) (lf 1135024762163740736) (lf 7986683991) (lf 7986683991)) (node (lf 139104664461493) (lf 1130534364192292972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570207763) (lf 878301994975412276) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 131952670539872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 129752774959212) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 9076626827968315326484) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551816850382935736334) (lf 112161460944924) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 7822230230848925761582) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1071941932995690510) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 8707836094666878156880) (lf 3260711) (lf 3260711))) (node (node (lf 3154485291) (lf 138546787385372) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 7896125296833490157620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110621361578709332567834670) (lf 118757658394672) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3178841))) (node (node (node (lf 1122439) (lf 107214062026798) (lf 1122439) (lf 1122439)) (node (lf 31339638579221) (lf 918828893258481708) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 1144030862041055304) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 7969732104954111623176) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 13087014976) (lf 14295408773) (lf 14295408773)) (node (lf 499755) (lf 7527082324569524437036) (lf 499755) (lf 499755)) (node (lf 942187) (lf 882790748243132424) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 8560226089090658467876) (lf 3227907) (lf 3227907))) (node (node (lf 10773348927598900822020) (lf 918829986595848220) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565911115702276) (lf 918829986595995694) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16175145189) (lf 1098963531162615828) (lf 16175145189) (lf 16175145189)) (lf 3375413)) (node (node (lf 59926672416805) (lf 918828887084204062) (lf 59926672416805) (lf 59926672416805)) (node (lf 778255) (lf 9372026952319524274228) (lf 778255) (lf 778255)) (node (lf 7584211053) (lf 1130522266074546232) (lf 7584211053) (lf 7584211053)) (lf 3195235))))) (node (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 1135001672419213342) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223437) (lf 963870381587300406) (lf 6510223437) (lf 6510223437)) (node (lf 7584210993) (lf 1071957876786708536) (lf 7584210993) (lf 7584210993))) (node (node (lf 11342520453) (lf 11275624512) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864341) (lf 1135001675372658732) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346960968) (lf 138546787385416) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310323383) (lf 972852292208689160) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836371475) (lf 112163272884296) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 9297969755648862617644) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1130522262853320712) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 8707836070477622345764) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 1135002771930857500) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 1135002771931004974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 1130504671606538262) (lf 1925227) (lf 1925227)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3309943) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 1135006070465789982) (lf 26941189349391) (lf 26941189349391)) (node (lf 16309199059) (lf 9371909859828724056118) (lf 16309199059) (lf 16309199059)) (node (lf 132507124957392) (lf 1130538759554515012) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11610988677) (lf 783720904101576748) (lf 11610988677) (lf 11610988677)) (node (lf 9002839869819446395028) (lf 100066832941110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 1144026463994642508) (lf 1827019) (lf 1827019)) (node (lf 135255501242552) (lf 8560226073697495678984) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1777815) (lf 1135023667417153620) (lf 1777815) (lf 1777815)) (node (lf 1548349) (lf 94564443029548) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 85221546786828) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 1044953867785797680) (lf 3195157) (lf 3195157))) (node (node (lf 100616656707719) (lf 4832362524) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 9298113871936450363438) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824881924623227781164) (lf 1044925283906158628) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 112155286896670) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 112156629106752) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 1071975468972752984) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026924173) (lf 95662343831587) (lf 14026924173) (lf 14026924173)) (node (lf 93696104730989123407757334) (lf 139649252048968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 1144031961552781398) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 7674584203072756809742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 253979) (lf 100059182252060) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 9298122878036193493036) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 85221681004558) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8560226106682844512324) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402121) (lf 1135019264605519900) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 963869282075672628) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 1071947981182058534) (lf 139104127393965) (lf 139104127393965)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 11275624478) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 1144031961552699422) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 1135039055815114816) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086116386390102) (lf 1108015258960576620) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161207443) (lf 1135014320561684532) (lf 14161207443) (lf 14161207443)) (node (lf 171527639580724) (lf 1144052855092527228) (lf 171527639580724) (lf 171527639580724)) (node (lf 778271) (lf 1130484879457419272) (lf 778271) (lf 778271)) (node (lf 8523751489) (lf 7969876227838769135638) (lf 8523751489) (lf 8523751489))) (node (node (lf 303139) (lf 94562295316508) (lf 303139) (lf 303139)) (node (lf 4362575921) (lf 9371756733043346669614) (lf 4362575921) (lf 4362575921)) (node (lf 16577781927) (lf 738675560972320788) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 9003074076237361938520) (lf 3391789) (lf 3391789))) (node (node (lf 11611234443) (lf 94569274638366) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 954862083492184116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735727) (lf 138004547862576) (lf 140203907735727) (lf 140203907735727)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 954858784151683102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7584096337) (lf 1144014369366474806) (lf 7584096337) (lf 7584096337)) (node (lf 7584194609) (lf 1130517868833275972) (lf 7584194609) (lf 7584194609))) (node (node (lf 7453250302387237781643) (lf 13087604808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 95668786429998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777877) (lf 1144052852273938504) (lf 1777877) (lf 1777877)) (node (lf 16577896665) (lf 7231952413996934955016) (lf 16577896665) (lf 16577896665))) (node (node (lf 10256777044238822162438) (lf 13087014984) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056381) (lf 819749696624312364) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130533257969762312) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 7969930279830390702118) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855906) (lf 954862082686615580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 598023) (lf 1080959575597318190) (lf 598023) (lf 598023)) (node (lf 15906726059) (lf 1130531059885998102) (lf 15906726059) (lf 15906726059)) (lf 3178809))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 963870381587218462) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972369477) (lf 9298239977124063477814) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1130531063778312272) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891447050372) (lf 107213927022636) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 11274879040) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056403) (lf 963886874932985940) (lf 2056403) (lf 2056403)) (node (lf 1007731) (lf 9002983960264349253640) (lf 1007731) (lf 1007731))) (node (node (lf 1220745) (lf 1144031966183538774) (lf 1220745) (lf 1220745)) (node (lf 8389140541) (lf 7822338316140471222316) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 936833944040112140) (lf 7852564517) (lf 7852564517)) (node (lf 3277079) (lf 1108015258624950320) (lf 3277079) (lf 3277079))) (node (node (lf 127005875364007) (lf 6442975260) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 1107975678689460260) (lf 139104127639757) (lf 139104127639757)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 139651063988259) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 139646433034270) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117540287063797563540) (lf 963886874261880896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549861) (lf 1130533264412213352) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155209) (lf 95663954444323) (lf 1155209) (lf 1155209)) (node (lf 135801968418967) (lf 116559507619924) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832804045) (lf 1135039055815114848) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 7969876223440722624526) (lf 2089087) (lf 2089087))) (node (node (lf 33537050976269) (lf 6442696732) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 1144008871808598060) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 882790748645785614) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 8707836088069808390212) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160329) (lf 1135023662652096540) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162573) (lf 1144013269854847028) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 101165472088112) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539279))) (node (node (node (lf 1122313) (lf 4295254046) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 1135039055815114782) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568621101266) (lf 112156629106760) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 17114783987) (lf 6124958618387998687240) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190509587) (lf 107214598307894) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639145) (lf 783720897994670124) (lf 12416639145) (lf 12416639145)) (node (lf 6510288977) (lf 747682759421771784) (lf 6510288977) (lf 6510288977)) (node (lf 8389402689) (lf 936838887815643172) (lf 8389402689) (lf 8389402689))) (node (node (lf 1351843) (lf 963864884028997660) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 7822239238048180518958) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 1130511268542185492) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 9076897092324469669996) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 11275075614) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 8855401024664405458996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762366017710) (lf 138005084799024) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 1135002771930857502) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 7822338321638029361206) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 1130531062973005892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42333143932933) (lf 11275624544) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322573477) (lf 1080959579355742254) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 9298113888429124780108) (lf 1007699) (lf 1007699)) (node (lf 16577667257) (lf 7674728314962298044424) (lf 16577667257) (lf 16577667257))) (node (node (lf 14429642887) (lf 963882483530252364) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 963864884029161516) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 1130537656016338952) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 972878680487821360) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 7896125293534955274286) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 1130538756467507222) (lf 1941613) (lf 1941613)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 34637770711055) (lf 4832362526) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 116553870278720) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 1098992668690514000) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239499) (lf 963864889196724268) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508503) (lf 131952670539840) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956932425629850) (lf 1080980466318442580) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 7674584201973245181964) (lf 2056435) (lf 2056435))) (node (node (lf 14564139157) (lf 139651063988320) (lf 14564139157) (lf 14564139157)) (node (lf 4094009373) (lf 9371864818334892130348) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 1071941932861472780) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 8707746009480191049784) (lf 3440925) (lf 3440925))) (node (node (lf 8486285992611741450374) (lf 112155286896668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745161) (lf 1144009971320225838) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823949) (lf 882796796832153638) (lf 132507057823949) (lf 132507057823949)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 107214597963804) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 1080976068271767582) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834291348) (lf 1144030862041055296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547829) (lf 1108013062084804712) (lf 16443547829) (lf 16443547829))) (node (node (lf 114358739894408) (lf 1080971124630487086) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361651925142) (lf 1080981569588297814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 85221278965768) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678910) (lf 6789077440436839301140) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10478164998020038606860) (lf 95668786282524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 6715425586424339398702) (lf 4228243487) (lf 4228243487)) (node (lf 974951) (lf 1044920335231418382) (lf 974951) (lf 974951)) (node (lf 3162407) (lf 9003074065242245660740) (lf 3162407) (lf 3162407))) (node (node (lf 1044936279962468488) (lf 1135024762163740700) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827885064449117683724) (lf 1135006070465953844) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 138001863180336) (lf 8523751535) (lf 8523751535)) (lf 3490133))) (node (node (node (lf 1188989884648439812) (lf 94569275613228) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 810742502201393196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568621101206) (lf 116554675683400) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 17114783959) (lf 6789077433839769534472) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295408787) (lf 13086818368) (lf 14295408787) (lf 14295408787)) (node (lf 12416622761) (lf 8855220876281263800364) (lf 12416622761) (lf 12416622761)) (node (lf 827427) (lf 828747552714588168) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 7969876235535350530084) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 810743593928343580) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827780) (lf 9297978763947629002798) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16175145191) (lf 1044920335634071572) (lf 16175145191) (lf 16175145191)) (lf 3211569)) (node (node (lf 24741897609229) (lf 810742494416699422) (lf 24741897609229) (lf 24741897609229)) (node (lf 909393) (lf 1135006070466150452) (lf 909393) (lf 909393)) (node (lf 1144045712696983726) (lf 1130511270958104632) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3514795)))) (node (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 954862082686615582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8855392018564662329398) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1130534361507938372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887797112474035109892) (lf 138549740724348) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322458773) (lf 963869287578779700) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 9298122895628379537484) (lf 1810635) (lf 1810635)) (node (lf 15638143161) (lf 8781532959386884407304) (lf 15638143161) (lf 15638143161))) (node (node (lf 10134659209) (lf 1144026466477916236) (lf 10134659209) (lf 10134659209)) (node (lf 1400987) (lf 1144008871808335916) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 698139315498287116) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 1062957271447273520) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 963870381587218460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 9371864819434403758126) (lf 5436416009) (lf 5436416009)) (node (lf 68726792233005) (lf 882795697320525860) (lf 68726792233005) (lf 68726792233005)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 6442975262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 138546787188800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781667380) (lf 1044953871208480856) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 116559507521608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 9372026969911710318676) (lf 8389402717) (lf 8389402717)) (node (lf 8389566525) (lf 8707745985290935238668) (lf 8389566525) (lf 8389566525))) (node (node (lf 14564139145) (lf 11274534940) (lf 14564139145) (lf 14564139145)) (node (lf 12685058221) (lf 9298113870836938735660) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 698140415144149006) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 8781623057767711047736) (lf 3359007) (lf 3359007))) (node (node (lf 92919941079177) (lf 139646433034268) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 8855256909476329340980) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 1130522264866586662) (lf 132507057627309) (lf 132507057627309)) (lf 3293511))) (node (node (node (lf 319495) (lf 117660831105052) (lf 319495) (lf 319495)) (node (lf 1369155862660497452) (lf 1135023662652096542) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5973401623) (lf 1144031961552699456) (lf 5973401623) (lf 5973401623)) (node (lf 139104664330421) (lf 1099008061853302892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82814444134824463330082835) (lf 107214463893556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 138549740404832) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 130852286586990) (lf 778327) (lf 778327)) (node (lf 8523849841) (lf 7969876226739257507860) (lf 8523849841) (lf 8523849841))) (node (node (lf 10551960982613777399830) (lf 11275075612) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 7896017207143898185774) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 1130534357884059662) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 8781623070961850581072) (lf 3309863) (lf 3309863))) (node (node (lf 3154468875) (lf 139646433230876) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323589) (lf 918833286473154612) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 138003205521456) (lf 140203907735787) (lf 140203907735787)) (lf 3277145))) (node (node (node (lf 11342520455) (lf 98967321215011) (lf 11342520455) (lf 11342520455)) (node (lf 29140480991253) (lf 954857690277511212) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 117654187327560) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 8707601867903835865096) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670933) (lf 131954482479168) (lf 14295670933) (lf 14295670933)) (node (lf 516147) (lf 7822230229749414133804) (lf 516147) (lf 516147)) (node (lf 13060808272824844976162) (lf 1130511267736879112) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3260675) (lf 8707800041680603316260) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 954858784151683100) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 954858784151830574) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789388457) (lf 738675561106538518) (lf 132506789388457) (lf 132506789388457)) (lf 3391797)) (node (node (lf 33538393350157) (lf 954857684640038942) (lf 33538393350157) (lf 33538393350157)) (node (lf 909327) (lf 9372080995515052818484) (lf 909327) (lf 909327)) (node (lf 62129856946225) (lf 1044936279022436408) (lf 62129856946225) (lf 62129856946225)) (lf 3342691))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3342697) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 90673421184014633310388236) (lf 810743593928343582) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7583965261) (lf 100062001102902) (lf 7583965261) (lf 7583965261)) (node (lf 62129856716849) (lf 1130534360702631992) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1384585) (lf 13087604800) (lf 1384585) (lf 1384585)) (node (lf 64325524299797) (lf 1144008874627416108) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564384981) (lf 139646433230920) (lf 14564384981) (lf 14564384981)) (node (lf 140204310192311) (lf 1044909887320358920) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832446984211) (lf 116561319460936) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 9371756731943835041836) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1044920334828765192) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 9076861023945032040484) (lf 3482023) (lf 3482023))) (node (node (lf 125905424130181) (lf 1144009971319816220) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 1144009971319963694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 1130511268676403222) (lf 7449976939) (lf 7449976939)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3342711) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060971) (lf 100059853537310) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916691) (lf 1080963973644025910) (lf 14295916691) (lf 14295916691)) (node (lf 132506990739664) (lf 972891879123910736) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 13758472325) (lf 878297596391964716) (lf 13758472325) (lf 13758472325)) (node (lf 9002857884217955877012) (lf 100066833203254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 9298239989218691383372) (lf 2056415) (lf 2056415)) (node (lf 134155989614776) (lf 8560262102494514708488) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12416376969) (lf 117660831187030) (lf 12416376969) (lf 12416376969)) (node (lf 4362575925) (lf 1080958476085690412) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 828747552983023628) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1062968266563715120) (lf 3277077) (lf 3277077))) (node (node (lf 127005875314855) (lf 112155286831132) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 9371900848231422787630) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 1062939682415673380) (lf 139104396091627) (lf 139104396091627)) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 6443040798) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 1080976068271767616) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662517) (lf 1130534362850115672) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171593) (lf 107214061240366) (lf 1171593) (lf 1171593)) (node (lf 93696104730988573316399126) (lf 954875282463555660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369933) (lf 9298239994716249522262) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 8781388847497343172622) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221203) (lf 4295213084) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 9371909854331165917228) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 137998239137806) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 8707800059272789360708) (lf 3522847) (lf 3522847))) (node (node (lf 101716168319113) (lf 1144026463994478620) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 98962489475124) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167116) (lf 1130534359494672422) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 94568939094046) (lf 11208351879) (lf 11208351879)) (node (lf 3691405331) (lf 131948912312350) (lf 3691405331) (lf 3691405331)) (node (lf 7986667543) (lf 1144046255204073536) (lf 7986667543) (lf 7986667543)) (node (lf 13798732086116386390070) (lf 1130538762238869612) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7748434236364146507923) (lf 107214598045750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171528109367350) (lf 6641611587432091074604) (lf 171528109367350) (lf 171528109367350)) (node (lf 8523603999) (lf 698140414741495816) (lf 8523603999) (lf 8523603999)) (node (lf 8523620417) (lf 9076861016248450646038) (lf 8523620417) (lf 8523620417))) (node (node (lf 319523) (lf 94562832187420) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 819750793988456494) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 747682760227078164) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 9076861052532334362712) (lf 3457325) (lf 3457325))) (node (node (lf 15772000427) (lf 11274813470) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 8855392017465150701620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 130852286480432) (lf 140203773485231) (lf 140203773485231)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 963865983540641822) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 918834384642572342) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 972885282054144068) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1155085) (lf 116561320149076) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 95668786495534) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761931) (lf 7896161338824648720460) (lf 761931) (lf 761931)) (node (lf 16577896633) (lf 7969822176946659196936) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282159251) (lf 131954482479176) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 8855256905078282829868) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1071941932593037320) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 8781623047872106397734) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 963869282075574300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229559387750406) (lf 1135002771931070510) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16040943819) (lf 1062934734277804054) (lf 16040943819) (lf 16040943819)) (lf 3211577))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 100062001020958) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933972369429) (lf 9372026953419035902006) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 1062963871671484496) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 918828887084204067) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 116559507521600) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728667) (lf 8855401042256591503444) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 9076770936559321677832) (lf 1007723) (lf 1007723))) (node (node (lf 1515669) (lf 131952334995552) (lf 1515669) (lf 1515669)) (node (lf 4094074925) (lf 918828888426643500) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 972862741059141644) (lf 6778560549) (lf 6778560549)) (node (lf 3326231) (lf 7674728341350577111096) (lf 3326231) (lf 3326231))) (node (node (lf 127005338427527) (lf 131948912050204) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 9371909855430677545006) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127639725) (lf 91269867372582) (lf 139104127639725) (lf 139104127639725)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 11275624476) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 954875276826345502) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406036) (lf 116554675683392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549845) (lf 1071984265065775208) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026907785) (lf 107214061436974) (lf 14026907785) (lf 14026907785)) (node (lf 135801968320663) (lf 1080980470076670036) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 1144046255204073568) (lf 16980353237) (lf 16980353237)) (node (lf 8523800687) (lf 7969930266636251168782) (lf 8523800687) (lf 8523800687))) (node (node (lf 51129237020685) (lf 131948911771676) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 9298239971626505338924) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 936833944174329870) (lf 7986864231) (lf 7986864231)) (node (lf 3260709) (lf 8781623064364780814404) (lf 3260709) (lf 3260709))) (node (node (lf 828755251310133384) (lf 1144030862041055260) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551661581) (lf 918833285130944564) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 101163324604464) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244369))) (node (node (node (lf 145136138895364) (lf 13086752798) (lf 145136138895364) (lf 145136138895364)) (node (lf 12282388627) (lf 1144046255204073502) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962176150) (lf 1080976068271767624) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880279) (lf 639585917098639368) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 1080971125167358006) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 7527055302971760164908) (lf 12416639145) (lf 12416639145)) (node (lf 12986944728738600517712) (lf 1130494775062216712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7584096321) (lf 972867685371478052) (lf 7584096321) (lf 7584096321))) (node (node (lf 1368227) (lf 94564442800156) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 7896026214343152943150) (lf 1728707) (lf 1728707)) (node (lf 1621353597059760200) (lf 936833944576983060) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506479)) (node (node (lf 26941055131685) (lf 131952670539806) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 9298122882434240004148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317913796782) (lf 135250333057072) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 1144009971319816222) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716473473078755400) (lf 918834385984782390) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7583965233) (lf 1062957274601717828) (lf 7583965233) (lf 7583965233))) (node (node (lf 42334217674757) (lf 13087604832) (lf 42334217674757) (lf 42334217674757)) (node (lf 103916265447589) (lf 1135002774884286510) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608356753915930) (lf 9371900864724097204300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580633) (lf 7969876220142187741192) (lf 16443580633) (lf 16443580633))) (node (node (lf 14429905047) (lf 112161125564492) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 94564442964012) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 1107970729612066824) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 936856480001851440) (lf 3326217) (lf 3326217))) (node (node (lf 10846928735012479320070) (lf 100059853537308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899512329) (lf 918829987938271278) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930637) (lf 747687708499165220) (lf 68727060930637) (lf 68727060930637)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 112155286831134) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610133) (lf 117653516124224) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1130537660848177232) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750407) (lf 963877534184423468) (lf 25840603750407) (lf 25840603750407)) (node (lf 30239992635415) (lf 138549740404800) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1135023662652194900) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 882782497342357516) (lf 2056427) (lf 2056427))) (node (node (lf 1515657) (lf 1135039060579942512) (lf 1515657) (lf 1515657)) (node (lf 8389107757) (lf 7896161321232462676012) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 1098963530625744908) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 9002893914660080746552) (lf 3473693) (lf 3473693))) (node (node (lf 8486322021408760414342) (lf 116553870278684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 630859) (lf 9298239972726016966702) (lf 630859) (lf 630859)) (node (lf 132507057823917) (lf 1130511269750145062) (lf 132507057823917) (lf 132507057823917)) (lf 3342661))) (node (node (node (lf 122887) (lf 13086818332) (lf 122887) (lf 122887)) (node (lf 62126769446957) (lf 1135019264605519902) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 117654187327552) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 1130538761970434152) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1135024765116842070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 85221547401228) (lf 794719) (lf 794719)) (node (lf 1148555360443547838) (lf 7674584206371291693076) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85837127663780156267462668) (lf 11274813468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 810743594733699118) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 1130531059349127182) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 9076861041537218084932) (lf 3211559) (lf 3211559))) (node (node (lf 1044936279962452104) (lf 1144031961552699420) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 1144013269854912564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 114359611818032) (lf 7584210991) (lf 7584210991)) (lf 3539285))) (node (node (node (lf 145140366778374) (lf 107213927809068) (lf 145140366778374) (lf 145140366778374)) (node (lf 1482805) (lf 94569274802220) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1080980466318344264) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783927) (lf 7231862342004387381256) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283283) (lf 116561319460928) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515701) (lf 9371729710346070769708) (lf 1515701) (lf 1515701)) (node (lf 876647) (lf 828737106481709064) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 8707745998485074772004) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418740527108) (lf 819750793317302300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940561512800755716) (lf 9371765740242601426990) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404841) (lf 1062934734143586324) (lf 132506789404841) (lf 132506789404841)) (lf 3244337)) (node (node (lf 59926403964965) (lf 94562295316510) (lf 59926403964965) (lf 59926403964965)) (node (lf 663567) (lf 1144013269855109172) (lf 663567) (lf 663567)) (node (lf 1974385) (lf 936849887965347896) (lf 1974385) (lf 1974385)) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3211639) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 963869282075574302) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 963870382258569270) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 1098986071620747332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797121270128132100) (lf 138551552704636) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 98967321575476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 9371909871923351961676) (lf 2056413) (lf 2056413)) (node (lf 135256306680024) (lf 9002893888271801679880) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14563860629) (lf 963886881576763476) (lf 14563860629) (lf 14563860629)) (node (lf 2056363) (lf 918828887084433452) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 698140415009931276) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 1098986069003108400) (lf 3162383) (lf 3162383))) (node (node (lf 100617059377319) (lf 100062001020956) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159881) (lf 7896161322331974303790) (lf 7047159881) (lf 7047159881)) (node (lf 110016824881924623630630956) (lf 936838892849070116) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 131948912050206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762089264516544363790356) (lf 139646433034304) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 1130531064315183192) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745222791) (lf 95661806960675) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 11275075656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 9372081013107238862932) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 7969930265536739541004) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972878684649324680) (lf 94560953024540) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16980091061) (lf 9371900847131911159852) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 738675560569667598) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 9002983986652628320312) (lf 3408159) (lf 3408159))) (node (node (lf 128104447402149) (lf 954875276826345500) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 98960878862388) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 1044926383417786406) (lf 139104127590605) (lf 139104127590605)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 13087014940) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154990) (lf 117654187327518) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 65426915254295) (lf 131948912312384) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 1130537662727225452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10134659219) (lf 963877534721294388) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 139649252048992) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 698134917183275016) (lf 8523604055) (lf 8523604055)) (node (lf 8523849825) (lf 9076861015148939018260) (lf 8523849825) (lf 8523849825))) (node (node (lf 10551960982613777399822) (lf 131952670539804) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 810743596881182766) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 1098963530759962638) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 9002983999846767853648) (lf 3326247) (lf 3326247))) (node (node (lf 7181033515) (lf 1135039055815114780) (lf 7181033515) (lf 7181033515)) (node (lf 114912724033677) (lf 8855355988668131672116) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 127553751547952) (lf 132507192090799) (lf 132507192090799)) (lf 3342681))) (node (node (node (lf 11342520455) (lf 98967322124340) (lf 11342520455) (lf 11342520455)) (node (lf 64324987412517) (lf 963864889532268588) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 1135024762163740744) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 747672308155727880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954862087049461892) (lf 138551552344128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 7896017206044386557996) (lf 1007679) (lf 1007679)) (node (lf 1892581) (lf 936833943771676680) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 8781587017975575740452) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 963865983540641820) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 963865983540789294) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241449) (lf 1130494776001740822) (lf 15638241449) (lf 15638241449)) (lf 3424565)) (node (node (lf 59926672416781) (lf 963864884028997662) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879407054862) (lf 100060390490166) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 62129856913489) (lf 1130531062167699512) (lf 62129856913489) (lf 62129856913489)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p31691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc0dc858104423bb41b3825904be07b43028eff0b16172435c863b02320a148364fb78d9a1b3c77f86191f6d421e2fb90749ffb0dac7fe50858c3217ba841c433086e3bcc7fe8ed6a1031ccc39f500b83d60c8a3d8d00b0f6141e601384748fbf3bf477d90790fbd41fe0b38559033541f62af8fdaa0f3014483880730e2e1e8c3df870f105a20648398ee90abe41e478190491dc23f6c77886971e0218ac35d863b050a047c76b5079a0e63ba4028907100e61c543f687790f2641e415582cb1de20b9c1b38eeca0f71fc427750798abe05bc0db81b9038608847768ef120ef183483ac36704bd41ce028907100e61c543f6875d0e2e1e8c3df81670ab21a44781904903363b84159812b1de141c600f802700463b5c779844706d614d41c3506f82ce0ac4808d01100ed41b606f8ed6a0d708ac0cc47df8fbe1a4c810506984420302810cef900a23c0c81090628fbf3bf43ef8ee90ab2059c0288ef100ee1c543f6875d0ef20664776822b1d8a18341b3826103fe030c75a47df82de157c3ef906783860bc40db47df80a23be477880770e2e1e8c3df90631e061c543f687790f26157c0b787df1d8a419c77082cf037208841218eed1dfe17f4061825d03fe3ad2833cec520c63c0c0b7845d071e154477f8243204e419677682ab06ce0b9a3efc0511df201dc38b87a30f7e418c781870f105a1ec403680af0fbe3b8406a90651de6009c1bc843502363b5a832c16f06d614d401f8387070a1334051801d01be0394345844ea0c7155422d838e8fbf02bc0288ef900ee1c5c3d187df0f7e1c3c41687b100da117482484831e0610ac8318ef3004e11d43458f00a0c714d406a836b007e0e1a825d04b0ebd418600480150a7e11141c3505f8fda1d7282ec4a507c9416e28e856ea0b3158434490578a1e17d2392c22d033111d6295843306f1035e387882d0e4a046408d80d71dae10dc011828501e111ce23984a308e941562118470a0a718b429f8518a0a304b476b504f886a0de2826c53f088a3ffa7c1c36b1f05000e086800300e940f615d903ca0971e8c403856aa0931554233838ea08f40cc0289045900a410e03a82d98fda1c5216bc2d7061e0b62029c0530112001a017c165005d40f60b3903ca083059c0cc903fa01e01d281ec54d00b2066a81dc16701b20ac40cd881f821a1d6c154c8150e590a9615483070549199627e86650ff620b440f5039a0721bb43738ae4a0732b7481bc6e115bd40d624f849906ba1b5a2e7c6771fa517362e785010b991d9e40b8766a067152c2b7503183b608f2817c543032540b61ad82d08bf33d747ac85f91eb540ae3d1880682f30594015820102f140a60b790278aca06e2424c8490f3f0c0c3d6879e90870b04421878b90521e2a812c4250c69408e0b881e5003940868008076a03f0acc0cd501d8026146280dc05d071d40663a7881b902a206a80bc26906454056185831d0429404e0b785630a3140460cd900f8be61c32806c0730e971d2c805c82d0e1d4026401877790421dda803c56d033217cc3ff500590561dca801c07320031ee4415870c8fa720a43e94fff86d600e41c34ffd80860e1a7fdc82b0f713fe625084b307cd3fde0b281789feb14841d28376805f0a04291802f02f53fce29083a90add3fc6172875510561e3232ec65d0d8d3fbe1db84bb07a51a1e35984e90d0e1b5a247c14506aa02e40af43db8d6619b436b43d587aa123c1ed4fed8d62133c32786ca88d311a438287409fd73fac6318c5f0dba31827f5cfeb199e1b846664feb8dca1bac66846c989a21b227f4c6b10d8e1b2431685390a310e0e02183829fcf02cc7f2c70f0df3001c37c86f69fc71acc33686d7094618d27f0c35f0db53f7e29a83809fbb14dc0df85829fb705bc16481c3036d3f6630085470ae13f5e29181789fab0bc43524fd386ba1b527e8c48b0d493f3e2af81b69f9b15943524fcb84e20c8a7e4c4cd07d53f1e3a9878e8db71acc36d4fc5902a1e427e1c36b02da011400e4fc1884612d27dfc1e304293ef64168724902720ac4094fbb9aba356c25a47d98a8601141c247b58fda1ed23a9c82d0e951c0e3818752811b052c046473d902a1f72317c7d90e790a5614a85410c5e197a7d7cfaf0e793ee638387428db31acc36c4fb78b1617aa7dac6e914813ece2b281b69f6305bc0dc4faf907e1fba7d6c3bd01193eae07a80fb00393ea60f1824c9f4f1334226480d8f661c76410871c8f8f20fc3e34727902a1c9a3c2c82110191c2e38587849f4b1ac43644fa3905a1ec23e5c7330fe11c1e38387ca8ecb20cc3b247d9907e20ba382c7050fb13e863da87ed0ea13e7e3bf88290e691b5635986d49f3b1ec441688009f37162c2e44f9983c6092241cc70910713e5e0b8817306453e560f1821a9f271e9c399c8330e653e460be833d04293e3e3d3877d90661df27c6c36d06de12d27c5c41f08d13e261348f8783c60cf41914f858286132c0a94f838a7e0e1a3fcc7490be720ac3aa45f18be2141c2f947ab8e161eaa3b8c70b0ee11bd637a87f909f91db640b876c8ed720fc3b54f8181be00727bfc423089d20c641988309efb1e947bdc83f0e791d163fa8744907b20fc41e4f79811e086a7bbc33d042d1c2638487389eeb050c25f832b02a53dce0a284db069605727b8c3bb07c93dbe2c9831d0969) (ReplayFast.packedGroup 6 0x1c5a1c3c003074609020dbc6090ad9067638a825d0fda1de2001cefb036e01240018e7900c2018c02f8ee11dd23b140b38559070e3bc434e86930d323be47818f0108ba0aec3158669104620543ad901f03390e1e0018e79070e115477c4387836e000c73c80631dd2018477082b10ab2012477d86910d2e3c0c78084670c5619a441188150eb61caa001c1b7001200540018efb07420e5c77c8ef30a6a12341c34455836e018c77480610ebe3b82171c82d101506de0018efb036e1a7477c83a1026e39e20dbc2e31df6000c77c83a11cf23bc40db855f08a906de7788efb00063be41c98ef3074239e46cf81b708ab115477441b786d614d401c8387070a05bc0e281b5036e160c5e8863f0d46191428c85df0b52188a31fc16f099a1a2c338844f0a3212ac06685a907d50b8e7788efb0d2e209c73c8eed1df61a4478183670c7e3ba42af82e28c7f0d9c02e82b300f21d54415878d05cd0b8e77d86911e061a5c780862b02de07140db813305563b5c14282e30c7e3bcc29a848d1ffd18fe295843b0c7d0b8e77d86971e0204cc76b8285103220b43c782e2904f3c0477880031df601441cb90711de6149476b82851dda1e461b382e90f222054389806e8e3f20ac38f482583fe149c1e788268f77014406c87ba903f3edc12e481d8182088412e47dd802e03023ddc2bb08ce207c83f44558ebe11523cac1671fb51d7e2ac805d08ba40ec82845258a6a1492396c70d00dd1ca63af863f0f462072292c4471ff902ce41f87950605014e11090868007014c0248efb000602cc03080631dc23ba42ac869d0d261a6477c8f031e021174831862b05763bf2059cefb0166014a27cc16720d502ce001812301663ba400180491dc204ec73c85591df211741c787b910561c34038802309f102ce001804900d2019c7708e791d8a04ec77c845d016613e60978ed68167008c06c80b300e1000e0248ef1000601840318ee11dd2156427c8ef908ba149227ccee91dc21a443338f0280073bc40248e7909f23be40018ee90dee3b840328ec50ab2059c73c804900021c543f6875d203e066237bc45d0e59000e7788e7909f200540348ee11df2000c73c44f989f201a48398ee889f33bc40248ee10d221a5c7818f010aaa119c15a90490c563bf2085c5310b1618642e540b38e1a20ac39487170f461efc387882d0dee0e3c08584f90166001a287c50f0bdd155e19f829e80071eec2ab8f010d163c0c15a80028aaf11742ab84830fba205438980008f7714d42998ef321063c02396c5590a491cae158907e88ab048477040d78cfa0b5a029c0d71cf23bec02981cd0d3a1a4c34c8ef91e063c0422d862b08aa049c77044558aaa016c82487bd0fda209433482ab05763ba40b78fce88a3114424d845480a70484029427380ba09ca292c2b10a49014e77080531dd23bc4158855900b61cac77c845d071e1eec40a872d021a036482840539dc2157c0e2816f036e0aac0294eb58cfa11ca5e8c36b0a6a0e141c380f5003a07a405180bd1f591cae77886910d2e122c0998f031e020a9476b8467050a2f42029c05b027204b406680c71df23b5c75a8ec508ba0364014810d0e561cb441688150dee1eec02984f9071d40461b58386a00b14042f750018956129423645258a4a0e3a7edc19904be3ede80287549dff0ac40cd41b986d606e277ec7bd211619a2139d06304e601e60b38078904f161c2d047938a16143400e466785764124292d07f04e7417c3de41b9807e0f8c1c240d79df6035c27a84f10f263c0c0dc8ee904e63bc434e902084e7013c159901083731e4c0dc8ef103863f6a0dcc7931e0606e48498ef88483400400041b980a2157c0b787931e06149477e851b09e613c4838869700e63c0438b87150a563edc3d187ed1de61efc413877906d60e3c824866708ae3b8415581b7037216041108eed06ce097c3028eff0b1609042f585191fc609cc08c47938002146c2928efd0d163c042958ef306d61e4c774804f0aba423a3c9c6931de2000438a87ed0ef21e4c2ae816f20ca06dc0dc858104423bb41b3825f0c0a3bfc2c590978bd6425633685188a4b149478086970d164082849c0010e2e1e8c3df909180a2418a847ceed09ea13c438a87ed0eba0664110822d1dfe18646d04fdb8d3a3be4781816f0abe06dc7ed82ab00063b82841c04d2105000e2aa8002a11b1e8c41347fb905a1fec27e466b8aaa412423387bd0cd6422e3f68824a11305bc0db5083804e11d4836c7b100e1000e028845d071e1ee43dd882b102a1c343968002a0cf005c056501f84563bb22abc42b210501e62ab901e80ef162c2e5400180ee000403c42cb859606da08dc36705d1035e77d805102363ba42ac907320421a4c3458ef11e0241bc77080770e2e1c543d187ed0f7e1d741c7907f08ae0aac06b8ef89b43162c2f747df8c32156c2f7411b8fbe3bec0b7855f0236419c778411b8abe05bc02885311b4241b477c80770e2e1c543d187ed0f7e1e4c3bc90631e061a2c7809065036e06e42c082211dda0d9c12c825f05d207b430282851dfe3b5c2c582410b96172426886c7060e23d408d85191dc230e47f1866f08ba1b8c640506d8abe05bc028853120e21a4434b80731e063c0438787170e2a1554315882d0f461fb440c87bf104e1de4824838f1dc2115c7db86670556)) (q (ReplayFast.packedGroup 6 0xb6440290e58c2615ca871c523213943862a18045071141967698f6b20ca3da430e9070a0cb17dc8398eb30746419400050df80e6419616c9064a1bb152c1d180250a464342852d0731d660e5c8528582a1b717dc2b950d98042012c03950d7a0e6000475950d5808a4042869c0210a8e17fc868c63f00e51c9e393817aa19f0f041bb50cda0e601cc75950cb8a424302864c54320f91fae2248f670fd63db2863c53520f9430e1ce90c2a18b010c7d6507d807e1fb27b5cf6b20fa0fd4861c0cb1ec543061bc83770982107c85fc3d70f8a1e7285ecf07007a411a812d0731d660ec41d390251ecd411e0df90468e4b154c392507da0fa3b4a85dd0731d66007c01280231e0e3b7c85cc1c90a6e0a640c850b78aa61f92858c283216142d6839806f1d6542ce2978376a147154c01090a2a16314b40bd4f898a5e3e22857c6991ed942b61dd8592a15709a416a50a99eda429e295843b20da0de2172cfc705c91c9e39380f0a0a741cc7599053072e00fc7ab50a58a6a3d5a851c2372081428634e8f6697a32f447b65053a0e63acc1ce839720a5427e30a839b0ad9427601581f91fed426e018828102f542667e282e8a1270164158819aa12317cc3ff908f8c2615aa3d0c4410fa61e82846c5410321422e34b8f68a10f09a41ad82d4a01309748048572a1071264238507f867a3e5283ec3fd1ed541ce06380d31da641c61fb8f62a0d714dc0c745698ea615a2832c8050ae5417e019852f209e0a043db870302f50f7e1ef8f62a0a73d8c7ab85350fd9414630a8f62a08f157c29b903ba11206d40c88ee1031d40be2a18190a0570c4410d50278a86063a812c5251ead1c9e393874e84fb1c3c38687530be605ec7fb819903360cbc13e81db069e1bf43c482c087df013c3aa43e987d212741f74fdf80623f7a810c2430ac63ec2410c24310413b1e7638832904f016c413501f8c861462803c7670e453ffe2b281b49fdf07ac28c4569900215a2406c527011200b40ff809f101a0dda7efc43506e9201e02c88069fbb162c3f14fdb8a3e15ba419c02d10653f5e29583789f9f13c41bb4fb3838a160a2b9c57309e215c27d6c4491f05121627684849f3b1bfc3ae4f8987960dda7b7c5310c32160a774c69708a53b1e7ce883e904701544114e798a9a066241fc5210ad91e561b3879490670f2c7fa482d8d4e18b4352482b8a760e12414c57f0d221a5c31a8518904b0fdc1fa8ec69043158c0da481787320e4477a4815809e4102404c3a3208d1f6e2a687da836f14740db47fd8a9a2052335c05b0cd51bde02e86f68feb1adc7b747ed86d63ba23f5c39f0f191fa602588228fcf17f441247e5809e13e23f1c36b20a5199e02e86668e57017439547e182ca3f5a32ec6b10cb91f562028fee82a7050c0a9415b828a056a0afc14502bd1afe35486be82ef05940bb417b82ca05ea0aac14302a9055e0a1815682a3050c0a84161828a05820aec14502b9065e0b381968333059c0cc46d18d561b423d6c3a91cf11d1e3d687468e771eb439d47998fea1e623d1c7f50fa91c063d187008e2f1e8c38b46ff8fda1bfa3dec7ed0f791f1640b87c481bb20a406e477f90521dfa3cbc8330f2d1bf641986fc8f8720cc3e1479b907e1e6a3c3c83f0f0d0cee410833a83c320840f047cf90421f3a38dc82d0e351bce41586f28b1320242c444fd8ffa13f224bc7eb092d1e863f284968f3b1f9c24b479b8fc2125a3ccc7e9092d1e5e3f1849686771e8419d43038f3a0c0a3b0c79906051c8e3cd83028dfb1e5c18141e18ec2078206ec72301b9001e37e80068df71bec00346f38de6001a37fc6ff000d1c0638080069e07017483f4f018742424277fc16d205d3bf635a902482f314a40bc46c98d621b22247c4e5091d0e0e1b583829df30dac7ef4ef38abe3f72073c14901cd18d635a86348da71acc36946d78d661b5a0dac16f036906ce0b781b2832705b40c9419182da06420c6c16d0319063e0b6818e836305bc0d8438986d60e222c9c6b70b251b1e35886c68d8b1ac436246c38d621b0a13ac17304e91b2e35886ca870b0dac1c2438186d60e02778c0691de13bb6034907c8d0f0d7434347d986d61f62774c3df07091cbe18b831105a5000e00180570e5d3b16211846c8e5f3bb4762421f87521cba10cc2190612087a73cc0311cf106e629d81b89dc30d6c7c447398e720c0c3fa879c9daf018c0e082ca80070e1c09680028cd318ac23382bb0cd11f6e0b3822d0c02401a3dcc7bd0fda2014241c6130ad910de2748fe080073ba40018ef9073e3b5c2a583871dfa3b8422e838f0f7220ac3ed8483085610dc21a8f011de614fc7ff4efd82420e1a77dc58b0a311cbe0188ff31f3a39e2334c10d0cd242343974ef182de0b3c7d94eed818e0e1a774c139070d0b2e0b782ca9cf314848274d9f9f260da21c3c3871dd92f4621d83788337059c0cd480782ce153477f475f80d205bc1679026870f39e41c38003076a000400183b50e2e1e8c4038bd109e21d7c2b94bd180061d7c2b8482788ba0e3a392c1670e49208e2a684f8903314842a386010ad90e1e77c8e79070e049477048158c2615c21c3c05100060e8c1c390491e061a34780880b8a3e40cc38ac8050fda1c54000478d8a3e40ca165c56505951d7e30980028eab008c039463f8e2e40ac2b64455a056) (ReplayFast.packedGroup 6 0x37c3088ac0848b0014783852301be41cc75980051e0e00947b5801107be3c440278073018a1c3c7968ec30ea64272078c5f721b9037e8398eb307463da47b5855b20e63acc1ce9047214900167b590731d6600141d1839d1ed23d8c2ad8537001718742c1400581e23dac00883df1e2241cc75980051ed214dc06f8edf00460ee4005824505360a5c7b68293031e0fcc0ee8f5706d63f0c811808b04350fce8398eb30046013c8364293a0e63acc011804f008a429c7ab4245877241cc75980df1dbe008c0028f690a6e3dac00883df1e22013c0c880451eae1a6485440e580ea1c347fd88272141002e1dc90731d66037c76f8023000a3da429b8f6b0ab600441ef8f1101e205b40278e671cc6002c0c8829305360a5c7b680e501ce109c03a870f1f4607748088f5681cb006c00b80e50c6a14642c88323048a03021dcd0731d66037c76f80231ed600441ef8f110ab203c440a82210fba3dac00883df1e2215648398eb3009e037c76f802300ea1c347fd838f08ae17cc78182ab104203c408c41dd88763f5a06fc0051ed23dac07890731d6600441ef8f11009e010485c882101be0ee438681dd00e90ee606f8f6b00220f7c788855920e63acc02785f31ff63c0c1c782ab08ae0462002d0731d660fcc0028edf008243bc14c8f6d0322147c21c400587e63dac00883df1e2215648398eb3009e008c03a870f0e1a3fec1c7800505363db428f8808800b13748398eb300463e8c5e88f6b00220f7c788804f015e17447308e650322011401e8f571d8614841bc883310fa107c00283b887e73dac00883df1e22156407890731d66013c41083f31dbe008c03a88150e1a08842f98ffb1e060e3c15584570862005c08c4431818200421f9c0f1002241cc75990ef01be3db428f880903bb009c0108f571d86022c7e140f1802201948398eb30ec23da41d188211ed60f7c78885591dce013c4f48f631da60a6476f802300ea1c342f9819901b23c0c1a790731d660e8c02782991dbe008c03a83f30e1e3ef414d8f6d04ee03c421881dc9da741cc75987611ed200240c8851b0873150c7ab8027101107768398eb3074615640278167002202bc7b585d11cc2399413b829905363b7c7b680230a3e01d4387870d05b23ef437c85f3100a03c40cc909f087207741f8823d0ee2125a4f4d0731d6600443b08f6907463dac1ef8f110ab20194773804f1da61d7478180010e1a3fec1c7810913d10ee67d1804f02ce009c29086f906f20ddc1dc84c107fe1c1c3ce4ed3a0e63acc16c8075004e00847ab90c91d8520867b5801107be3c442ac8ee720e63acc027906f1e811d867b5801107be3c440328ee7001214dc0c882770ec23d0439582b11fe11d86004853705ee06421efc067104100460088f110ab21d848398eb31da6012c1ef8f57004e01cc38685f30022435478847e98a9a3fca3b0d0731d660f7c1cb8f5687bf3ff40088f1120e63acc769804b1cc239943b08ec31f5a3d9c29284471ed240947838025046a01cc1d983df070508d629180250a9a012c387870d0ea617cc3f0817b0fd239e40cd8265065e08c411a876381661d8c10450259ffa010c7d68f67088e150c8084fad8ec23b0c7fe90711ed2431c7b190251f5941c68398eb3076a3eb686b80111e2241cc7598ed30e1a17cc7d68f690fd23cb27d6c7611d863b4c86390708ec33ff402180111e223b4c8398eb30ec23da42a68fad1eda147c87a8f67076a436422a856ea1eb1d847b48ffd00863eb47b680111e2215348398eb31da6111c80885431e0e43dc3ab90f4a1ef41cc75980210ea642c409a8f408a1f142428750f58fca3cb23b0cffd0a4a3d9c8398eb30742004478885590a6a3b4c0448021008603a40b3804b1cc239941c283c121b21c3c386871b0df217cc7fd809f013a06647818827071e0cd4118823504ce116406e8760a1d3008c1d5904ea1ab13e479650b5850205da7fecffd1dbd41962a190d4a08f18747b14ffd9e5a3b4c0088f1120e63acc011804b00de1c342f9855909f11e46296828921e9112602090b8802343a47b490651da63cb40088f57216a3d0482385350f220a041418edf1eda11247fe50b58a6a3dac2b181c30b0500468748f6920ca41cc7598ed300963dac01380111eda14ac85a8f4121ee3c1c037870f1f461d4c0bd82891dbe04d47b383ab08e943de0e185630a6e0bc417b9089217b00240c850b5a0e63acc01390b50e1e1d4c85890479de63c1a008d0e91ed241947698f2d0d323d0485e81bf1e0e1e448398eb3004e3b4c0258f2d20ca43a47b490f700e21c3c7d18753217a06fc783852f06ee0f0434c8f41213a3b0c7fb81ed05023b7c823803b002202b285ecf6b0ac614cc2c1508b837e0642823d0e91ed2399c73190470a5e42f2823c27720e63acc0138ed3009643a47b490f700e21c3c3a98fa31cce398c1bc837708560f048458f67209e3b7c01d90471e0e3fdc0f69067a0ce03fa845d0e9211543de8398eb307561a5c7b34791a0e63acc012804b0f21439e873800090fb3e8c8398eb300422f4438d818d032207b4022809b1eae14841bc80ef01da21f437c4bd18a36150c2a08bd11ead0b2603482c9211143d60bd90f38ea243c616c806ea1df01042a0829d032143b68738072a1d701cc16c88050c2620fa874d0731d663cb41d190d721cf))) (q (q (ReplayFast.packedGroup 6 0x1b5a1e2cdc302da369c69982930e9217cc14dc14b0ab2017414d429986160c7410d90eb1b8634cc2e8814b06d6385c016855900ba0a646d381f90a5e3fdc1e287488533370c02e855906d6385c01685030296063c0c982991c96072c685839700e61c341e2c5f3053713e40cc90691ab10a666e1805d0ab20dac70b802d19b60c740a08313072a148414c829b0f6a1ef41bc837710660e3c26083c5083e13743cb87c907fe02bc115824710a60264453429b8ab21d744028823213e35640648e2e85330dac70b83950ace370c02e802d1a16075414c829b00e635dc72e870f1f460772875c149029605bc00e836b0a06446c6998e17005a447c6d3818f037a06fc6858e4b075a01442a590eaa23f07e488ed11f1c960dac70b852f03f200b443b81c51a160e5c88e511f86d6385c1ca88aca2371284259836b07da445c0fd85291166446c6948033223e34c4890c6090a960e542b487e0a23f1284259836b07da07ec459911b1a520f2488f8d2ca23707ec1b5802b079e0f34705911b1c26447e30e860d117544760288590a23707ec29486090a961f8488cc753100215aa88bc50306d6445c0ff88b3079e36740c781bd037e33ec70983a31159445e6948d210a4e063c0de81bf19be34c401383ad00a21824868c54b21a1445669a8d330a3a0c2c18e821b1a4a0524189814b1a460924116911303f634847e18d2900ba0e543ed51138292052c45388a5003944460fd8d20a087052c0a48fc31a52151c0b7910f003a140c0c78395037a15b466f8805004e0144821510f829605247e18d29006e337c1d687150ad91976267833f0cb9443614d818ca21702640aa5109833e0bb40ea45b585f2160409f804103ad16a62d485b50a31441e1b7846ea20b101425d809902aa208487d51038a7614e422551018b1e12d287fc17102de091a87ec29d21ed43ee25d8f6c8cb716cc2d3851885f7192c32d8518841b135426c8c5c840f083417d8206a1f3136426d8a429e8b3d141cb8ea480ef186c03b4f81810e3e02866c32904a2433287bc541032543d633a85810d49435e0d081cea1ab0d7c127c67509d21b5a125c24f0622092a866c1db041143162dc83e4a187107c3cd50bb833e0b5a85cc5e5214d42be33086d6a153067c3978248a14f0d7c36c50a58f0e1dea850c565036541ce31c828e847b076c05c823c9ed33da441a50718a7a063a829c0b90ee308f43b883fea0a30cd443e86390e7620ec7de504783de0a2a812cffd0479408e33b86d69ffb1d143b74fd783b6094c1044fbd8b3a131c35f4fad8bca173a7c0c2f90b02075a7b6c3b707ad3dae32886c69ed31f4c2204f67835640b27b1c5b70b5614627a0c0a51e813d5e0f1835f04993d06050801c9e5b14ec8084f11876e0f42783c0fd089d3b9e3c587409dbf158c0d94ed38bca0d7c12480670499109e21380e69d8706ac05f82468faf1cec3eb4eb389ca02e40b04e73842a14f40c84e67884611ba730c4cb1cc139961db83fe9cc7019c00e48498b763e92422c5bd0152086a3e6cfb907fd1d1e355866304ca2122383c0b909ca1aac2ec83ff0f921f3438387970e8e21140b084650da1398613283330c7203bc14787830efe1c2441a81570d7e023c2ca821a97a30c5c10b47998f32211a4f4c09913d1212642486d0841709fc10549e986e621f441083d490fb0cbc2608099105703bc0ab47718ee21f32410c7c50e6d205610a81e70b8d1fae227844b0e97010c41546f7833e091a21cc53703190ee605c8a9485cb014402e805b1ce50b8602783a10ab21c8a149c52f213909f6858828305c90916025806e81cb426c008c74b0001001600890731d660ee43f586f7000a10e41228f2c800b001476f84390a5e14b47ab90c51ed9001621c86f707720a4c00290731d66398473287eb05c23d040e18f110ab2039440a827d00e520561708f4108720a4c29690ae81cb001414982e11e82070c78885590fd61bdc1dc907301ca3aca170c7eb087205d437b8f6b00220ee400290731d660a0403a87131f8a0b841b38f2c85c30b7417082ab0862073a3f5c01120e6430c7594439802241cc75990c30526001478381c91e8241cc7598011037e3c442ac86f70772433440a870d044217cc7fd84388def0044149800520e63acc00f8025004e008c01090bb1e0e3d5c76f8ec31e8205b40df836b0a4a022c8298f111ece1bdc77380651f011f762ac819888731cac781838f08723b9a3b0c7d108851c8e801838e8b23403484e44398556115c1f943b9a0e601447594293a0e63acc028829281c3038413a429385263c1c7b490731d660ee400f802700463d5c76f85430b2210e480845919ed241cc759857187461c5221cc4470fd510c6033902087e701943ee8118877341cc7598f690746433416c88051e5a3da400890731d660e8c2a580cb1ec618542b840f18a460094387870d0ea617cc3f0817b1cf20cbc0ed80f085273da41498ec320e63acc02883a31e5a0a5e012900d21c50a4e8398eb300a23da40088f2d018a414486e40f18a9a013c73c819b04ca0d3c06fc23d0eda1c8a002c0df000a3c1c0788f691e5a0a4c2968f6d0d323d041b38aac85273dac796801107be3c448398eb3009e037c0028f07004a0916039870f0ea642740618ec281e300147838f6b00220f7c78890731d66013c1228f6301e2) (ReplayFast.packedGroup 6 0x13de00f91111b5217f412e877905b22cd21e2c3c510a61684675830b063a086c14c84f70bfa44440a58fb70e221ddc57787f4a0830e5c6ce47f5818234fa2d0c5290fea214c185831d04360a641e284f70bfa161c88881790e9a1e143bb85a115de0f348208cff20d3032c67050418fea05e43a882d905323ede00f8b3580a201ba3fac85306160c7410d8299078a13dc88884a1095212cc25787f5003e348466f85291fee1d242f98b351f6e348c02787249f6f161c2fe8d210a52007c7fb875310021d240b2800d001e0c2c18c8fb71a62157c0e18d270aa21bd431485190a6615f469b82a105062c0a7dbc547074615b259ac30b063a086c0a5911b14e5214e185831d04360a641e284f72222214c6908529007217f42c3801f1fee1d343c287770b420f240648aef1a35214e25084b3053200e41f6830b063a086c1e284f70bfa161c88888530a5205e43a687850eee1f9c2d083c915de03246a64aef845e0972429c0391b3a203e1e78553810629ea27bd1110966128469a8da909ee154c6878039101d154e69a801f02f21d343a8871d0aa5203e1f68e1b0e2b0f3c53d455385b2154c06582451ab5154e69a84b30942154a27bc5291a6a007c0bc875105b21ed427b80390e2a343a2a9c3eb1c620f342a94715896612a425084af029609142864553896612a425084af02962bbc4fd809f016214360608fba89ef34d400f8e1b079e0ddc1cb80851a1d0f1614c830b063a086c2598149094212bc0a58fc300820fb41e28e1b1a6a35e41e781ff12d229ec0c18afb01de2cb4246844c88ab157c0da43c5894212cc0a581491f860fb414c8037003e0c2c18e821b0bfa115427b8d2919be149c1e28d23036a15142af910f1a6113de0a581ff09ee0f3c577850d018243fa286caef09520c4c0da85650db6176459a44f783fe33ec27b8db5036a157c70983a314f113de1168a7288ab17f40208037029605247e1801f030611540ff84f719f614346da822d0aa6013c12e8fb7033114360a581491f8606fc709854707461c540db44f783fe0f3c29387e715de25a457d880f045a1ed41bb837b01de359c67181bf075a35d222ac5fd006e052c0a48fc3003e34a466f8527078a348c0df8d310a8e443a1e2c14b045a154c02781990eba0b6406082451a350a66185831d043612cc0a483130942052c14c83c502da05d47e1829b208200741f684f708aa07fc88b8d351a52348c88a8249045a34c40e58cdf072e231a22ac4a109660fb418e83131a66396470b84550492370c11688cb0132214a22ac551005a06f40df8d0b1c960e5c02880730c02115441f44f786160c7410d83c50296052425084b31f860fb482082990626143427b8d331cb2385c1e58e2f20d2444c88ec0cb049941a611788698196356227bc30b063a086c25084b3029605241e28fc307da05b400e904102ea0a641899117049213da1e2c29906160c7410d81490626052c83483c52222143488f824d049205bc00e836b10d24444699911d1b4d447e88881490296444c88f84f71cb2369c1168dc302de447400e44f7a226052c0608149029643fc0b7801d06d613da88fd113029634d488dc22f0182346a888d11b222234ca1e2d06905320c2c18e821b0966052418984a102960fb41b5801d02de092487590ff2226446c1e28d32a23707e40ff8da6a1ff43fc117822b1b8943fe25984a9094212bc6a0822d1f7543ae0a580c0a0d30a64185831d043612cc0a483130942052c6f18d251bce3664834820107da0dac00e816f049236bc889823710cf03046a2429986160c7410d84b3029212840a582991bc634948208d99040241a41f6836b003a05bc4338daf02f21d242ac805d0be6066411080c101723512834cd99040205240a5850d079e374c1b5801d0a0a0e12820cd251bc60c2c18e821b09660524250814b02da3f0c14d801d07da374c1e7890511630e541cb8ddf039633c21e2cd231a36348411581fb22250a6e0a4814b07890a6614c830b063a086c87584b3029212840a5829b03f607fc690816d1f8600741f68d2911620f2469688b587222412458c1ff029605240fd8d211f8634a425084b307da348c18e8313116a091c68d88b10456167446548b580ba15640648cdf004e0e5c45348b19a460c7418583130942091c68d822b1f4a235a453c14b0182088482043c5831e05b4281801c85370c2c18e821b21d60a6414d84a109660fb41e2850d10d3032c1e4450d8292052c45888b300390f2628683cd079234a2286cd2d079e382a1e2c31d02920c4c0a58247222613dc00e8867078a22c227bc8b310d20f1605c8d4d079e346a14dc30b063a086c0a5814906d600742828fc3053243ac259831309420e1480888ab07d613dc43a829b1a460e2c45a850d03a6032487f83c51a351436289850d095212bc30e85eb0cea121c23644f7829605247e18d970196052c0a4836b003a3f0c18990ff1a7e0f1611591128537052c0a4836b003a21d428283850782219c289850d1f860c4c29481790e9a1d4c3c288010536074c06490ff0bde444c2fb80b90b42355427b856a8537144c286831d062618742f780cb048d0a66185831d043643ac259814909520c4c250814b1a66370c14c801d02da141428685131b4e07e41e28e17070a22ac1f5838b053622d43ab875321c6392c30e85eb0cea)) (q (ReplayFast.packedGroup 6 0x1bac6438de7190a36842f38fe90dad091614c82451bc634941d68dd30906011401c801f09ee377c6cc81790ea20b646788051074601ca27bc0451a4a010c185831d043636646f182011ad20c2c25083190d2e1b2c6f582a705121aec5824483807233c46ed83a1007233c40228d99002205e21d6c2451a4a378c14c8527079e0eb41008d99006e33c400f839706ee1edc38b85a4878b000467843ad894212cc1b883ed048a34946f183cf05320c2c18e821b075a00dc6788397163d0eb625084b306e20fb41228d251bc60f3c14c801f06160c7410d83ad19e236641e7852702f21d443da839706ed0eb66cc80351ad20eb414081371b990eb6185831909ed091614c830b063a086c25984a1048a34cc1e283ed1c2e0eb468580372222120c6ac80c91c5e154e1e585528907034c1fb8e2e8843034c71743ad848a0c2c18e821b05320f1470b8d33003e10846d380410ef2392c24183ad029601442a5807305b2030445388051b8620641218e5889070914185831d04360a641e28e17003e34cc2108da700821de472583ad0a42356486c82d9100a152c24147799c2e0e5c70b8d770b4a1c3c7d181dd1cba1a5c6bb8e17094212bc720844d1fbe10d45908099136d1696028807288430a4c3a882d900a20e5c03943c5803e011401c80432222369c6858d77078a3eda1e4c04d00dd0f16699870f0ea63fdc87190b50a5a392c70086991cb9091614c830b063a086c1e282450792108227bcafb026e0a7a210c42106160c7410d8299078a091427b81ff1a06169445783cf0ef233ec294804302f21d4c40088531a0e18242a5839f0ad9214e1e084a1095e3be4429844e915f09141e2829906160c7410d84f70842169468181ff003e22bc3bc81790e9a1c7483489fb8112027a457c4b309420dc41c983ed163d169668181ff06160c7410d84b309420fac67f83cd09da2cba210c30b063a086c14c83c5048a13dc0ff84b309420f2421083eb19fe183c1e688af0ef233ec2948b1f02f21d341cd87851a0e169477c84450d76344a457c1ff079a154e1c88b1e88430914185831d04360a641e283c919aa11e427b81ff003e12cc0a084a10802154c1b88527079e0fb4457896913f6032c5978ce109b612fc27780890fde027c38c871d0f660dec59686f308420fe43cd455386160c7410d8299078a09141e484f7003e1de467d8165008605e459680cb19c202242a94b2d80ae41a22a9cce30e921bcc06c812519cd0f2627b84b3094200e41f680d3007207fc1e4855289ef007c25984a119be00e401b803507da34a48888d21201234c427b8c7707921a5c68e8d29094212bc697844d086a2cb263bcd1d1a521284257861d0d2e34bc226860d072610d463b44f79a3a3484694830b09420c642578d37054e114c27b50098a4e4482599c54b0ad9091612283c50532007c185831d043612846bd8d3120120e5c1ce83a11a5234b469780450c3a444434b86cb166634da804c01f1af634c402880730e1e3e8c3a990431a4214a48045043803e05240a58fc3008234a468e852721d2077469786971a6d40268888ff71a413fb6028814b0182090c691863f8ab2229a122c3c50532007c12280510c7e35ec6aa90eb0442090c6df85590332229c3ab83970ea6384c0bc80451b4935ee02886090a3a0e8c868463f80a2007c31f8d7b1c2601146d290f302f135ee1cb87748c7f182428e83a30a9618fc86c4b4f9c262d3c6da4d73a01e43625a7c04f0a9a229a59ac6271661091612282990a5242743a882d91f6d2cce30686bb169d2a161ce83a11c4d214e1e08ef9061612a4189861d0d163fb436b860d169e2c643708b508e2b0d9c58c4245878a07fc14c801f06160c7410d84b3029212840a582450e2a214c7e18041030607241f68a8516660f3c6f98db5009e01bc38685f300f21a2c7114b3392d22bec25084af166603bc596869708992cce6b58697163e0eac6b94a85894212cc1f6830b095e1b2c2298a8515f625a45998b2d15df18e40778d7a950b0f3c1e48df31c3e35ac30e82851606165c582485380da0be40e7480fa0da0dda38ac1ff078a0c2c18e821b0966128438a860d150618741f58003079a29ea38ac1ff078a0c2c18e821b09660524250814b1f8614dc1f6880f0e2a44343658a7b150a0f242cb861d15051c560ff87151be5203e0ff880d86ce29da122c1ff00da0f14185831d043609141ef80d50c3a18345414245878a06fc12287f582961f9e12180c0848b0f140ff806d0532007c69f80d501121874122870f0e361f9c04f4245803e09123f3c3c108351dd61e7880c8bfb191c15145a1818e093227bc43b05122bf21e2c31d078a088414c830b043613dc00f85a10bfa1f9c66f8039006e34a48888d210a4e09747fb87530ee91f9e2fe81ff04ba1dd417187530fce05e43bcc779008a00e4675477999f600dc6ce45a18966128469a8d0f03fe00e41f6880f1c3513de1e282210532007c2d0911109ee14a47fb874d0eee183412e45a1863a0c4c1e2824905320c2c10d84b3029212840a58fc307da01040a581491f86088400f80510b4217f43fa885303fe0974878877890a70e5c69447f58bfa052c0a48fc300e61c3c3888fa30eee09740ff8d291a3a149c87481dd1a5e34dc82186971a6116861108d351c3607fc1e78a7b037e393c30483ad2011) (ReplayFast.packedGroup 6 0x1ed46cc801d0a4605bc2b7854d1b5d0ea613e8ddf09fa058c12283a9075e05b40b781d111150ebe13e8ddf09fa058c6e6824507520ebc0a4814b003a0dac6e9827d1bbe13f412283a91a4a12cc25080d31bae0f161f384f6875f00e401b80351ba6366482f8d6887530ea446483ae82c71eb413e8ddf048a13f41e283af024636040a4814b026e04bc6788d69009a03640b1801d08ba24220b1cd2519e2008418e830b02da058c0b782151b5e074c1f7884f0eaa21d23d6cd2504fa377c12284fd078a0ebc0918d8108f20c740a4830b0952052c883801d02da058c0b782151b3236bc0158059026e04bc67881d31ad20004427887501b21d5638780910df10f1627e827d1bbe1eb46d787551bde0e7c45a83c50a911d5600f8ed719e20ed44588dd30eaa048c6c043af87520ebc46ccdd30c22375a3d6c7ad076a0ea467888c98072374a3d6c54d116a15bc1e2c801100a3e8c16c87ad078922c6000870f1f4611d43478dea8eab01341da88b5003e01140218d991ad21d5438782d90ea620140bd82891bd615243478dee90cf162c36c47ad807200d46e987ad1ad113f613e8ddf09fa219c45883a319e122c601c8dd3074a034c6eb486784fa377c27e8ddb1a4a219c01c8037006a034c6e98d991ad2375c41987b70e0600bc09e8dcc90cf09f46ef84fd116a007c6ed8cf100a201cc43388b11b9922d629085231ba601146cc48b191621a546f748b185b220142a4c5490add22be0c4821490cf0b64402870f0ea61ed46e988538a4240ca3dac045008636640178d6889fb376c27e827d048a377c3088dd30a42349401680d3101233c2308c53b0a0b0f741c244fd84fa377c6928245063a0524185814b1bae13f400e816d02de141428982151b3236bc01585230a9a1ed4308839b0ada20043a9817b1e5a111c2228d69051237aa308c27d1bbe18446eb47b59bae349425984a11ba60f9c1d28ec70bee172a27ecdd704fa377c69284b309420dac6e983e7074a13de1e5890484fb349425981490942052c13e84f7003a0dac6e984fd1bae0f9c1e588b48e2f1e4c2e344fd9a4a052c0a4827d09ee00741b58dd3005a144420b82450a620c74185861f09fa376c1c987b5042a36642e5852f07820ddc3db871701a6169467847b586d6374c6ed802d0f691f3e6ed836b1ba612a425084af0d321a4c6f5844b1bde11b4219845b123d1ed61c985831de6072c6d78cf100ba0dee1bd807489fb187c1b58dd30a2214c418e830b0626128418c85830d2e1a4434e86c71bde37342e482151de622c46d782d3056623a227bc2450a620c7418584a102da144c10a84fd1bb613dc30f85c90f271a5c36344f789fa376c185831d02da0854289816f04fa09142988d25096612a418984a11bae13dc6e983e70796172c30c8de704921b6446485d9123913de0b68d9900560c2c18c85251ad240442228deb054e0a2443f816f1b5e13dc0438cf089fb09f412284fd02de36bc0b68d9906160c7410a85130a62052418984a106321e4c30f85c90d8e1a64345864f0ca237341698def01fe0acc6b4828111b11e4e0b6830b063a08542898531094216042e585c91ff24044301c64f0d8d13f613e8417048a14c444583990b06187c6eb44178292052c3c9437b87561c3c3868fa31ff641e47808deb0d1637ba14cc249018109f613e8dd3003e0914298831d06160a646ed84170c32162c2ad84fd19e200dc01a82151b3235a42e5852f086a0f041bd87b70b061c0c0e6909b1b9913f620b855b048a14c4006800f0b16146414c8ddb04fa374c1d5800100a20eac387870d1f463fec83c90631bd618b46f7441784fa374c14c8ddb09fa33c41d58de7003e34942548313082e01046cc852f00021c3c7d1875320f20ddc7fb8deb01321b643458def0d9e26f220bc27d1ba60a646ed84fd19e20eac6f38d25063a0c4c25084af1ad2011c2268435157a06fc6d78249082d13f614c8ddb04fa374c1228531094212bc01a8d69089a10d427e861f0c06157c7d946039bce0c741898daf049203246a2823701062a4227ec27d1ba60a646ed80351ad210d425784a1089a34946eb8ff90796020c563429984fa374c692831d06260a642ad855f1bce36bc124841719e2034c6eb8ff907960e440418aba882f01740a583972146219a14cc27d1ba6007c006800f048a14c418c84af053201046cc81650a5e1ed46f383f51bae187c34b85830d221a744148deb1bde37342c2862b0a9e42c438184fc853309143da827d1bce35a46e9830b09520c4c2508319095e1a5c348869d1bd6114c36c8def1b9a0a8c21d86cf050a2fa213ec01f048a349418e830b008a00e402182151b3233c414c84170906375c27b8daf0f6a180c34b85810d3a37ac8448dcd055609f2301cde71ad2366418584a906260c6434b8deb054e1a4414486d91bde180c3678bfa8f6b00340078531063212bc3bcc6190b1620a42c144f7809e15641ce83f7114e3512241c30b0942187c1ee86970d8e173220bc31d0626052c2ad855f1bce09241fe8866876305241898319023204ac1694299807233c400f8ddb0532157c2ae8daf1bde116c1704299807233c402184a1095e0a6430f83dd1df217341d6c64f089d0a666ed8dd70762000438887cf1bae376c006800f061612a418984a109da26e459280991872105c37285f70c06)))) (q (q (q (ReplayFast.packedGroup 6 0x4c44688aeb11862e0445f8a0912f2230400e84bf09b613bc19a801f008e1fc45468ef303061ccc1728b5702aa054c037809101d63f92468c14906260c640a5891d04ae284c4c188d511a22ec446984e50696007425f84ef003e011c3f78ef31ef60b441728f7302be2dcc03781031fcd247657a86ef15e522ee0a4814b21fe05bc779895904a2095445d891d164d256687f816f12b2094c4fb85d70172356a4acc149029623f461d891d803a203c098804691d32bb45c6825716f120a673483fd1abd1d2e38887770e9634d430290748e971c443bb870f0ea607e4149825d0c0a386a241cd271be6366c028845f8a5e164221dcd391c460a4c6d6404b80961f943ae82d9101e01ca1d6c61f0a62128425783dd0e960e042e6848307590b2612c8d0f063a0c4c164824921d60ff467042c982c6096412285310c3e337c16485c90a0e343c2c181c319be058c0df8ceb03f2117a164ccfb1a1e14c418e8313094212bc164843919da09241168829039244342248d1319c6114c21d8a909053187c21c8ced0e2b08b423accf50c0a0d9c5c1443986160c642af81bf08720a6c844865100820bac15142c99a1e187c414861f19d611d40fc82c908bf33d43028714859312a425781c305960b2434e8d1719ce11c4681845f14fd20a667581f91a1e0c741898ced049208b43028af488eb33ac2a2855f19da08b402e82930ff206621d8c6990d8d0966122858b0c36096423a83b0901f0e841cb8e0e8f270c2c25087928feb00940108d208a8f408c2f544758a6217242ad830b09520c4c25085eb0d8e1a2c36b43b1848a09641da801102c634c46838e1300420ec46d282930a5e1d4416c83970b2243640278d550fea36fa1d8cd070c36162c29e854708ea15142b180511b7e01cc38688a7076111d623a880f00961fd46aa480f8a7a01dc1e0858b0c360ed470984a9062601cc3878fa306ee14ac72985491aea3f7c71e85eb101e1b5a2a4c04121f911d66df804f00e61c340658559076317cc3f28d5485f70bec3634259848a00440b1831d0616085441485491a6207b42c5861b0a7a151c1d88e3d029605247e18e13004205b418e831311d21584028888b04b201cc38780cb1f46091c23a8e530c5a146444681bb06ce37f2474ce3d1caa1eee02890031e010ec6010805111d2151420b85610ac6010472a8dbf1aea1eec0398d8b0e1a0ec47fd8457075123a6474825980a20084039888b0e2208843bb825891d30d9c464c13b1bf9222e30d8da0901f0c2c250868d1ca61b1c29585c70782203a2a4c5490d22222a2a4c2450952156c30d858b06261522445c55b02c60044122858b0c360c2c18e82150a7a151c0a581491f8605b425084af0d16112c363888b003a23247c885829193052407f89071222237457788569117156c0b6800f212d20a60b18011048a162c30d830b063a085429e85471a0e156c0b6831d02920c4c0a585831de605fc67680cb003a3384123822b118d151e0a581491f8605b41898319095e222c67d8d070726156c2c18ef31a060724348882919da33d416985471a2d222e1cb816d06260c642578e130742156c2c18ef31c1e072434888291b6a37cc1698e230a8f0acc1b388e68023091418e81490616052c00885471192222c7e182150769232600888c9073633fa464c3a300210f261e48d888a8f00441d1854691630a2453a45479162058c66f8d0f19d618042a385232232438a458c0110292052c7e1888b87461c8e1ca8cfa87df1c3c037421f903201361fe8d4c80230fbc0b18011009a087c010805121d9087e0a581491f8609142ca8d29004e222c69a821f0a960144391488b82c61804458421f804e100410f47e79a520ed629d83b4843f014466b814100e613743878fed1f46346c1fc90ca809b058c309801107de087c12287b50042152c02887ad00e6368c16c88050ada20fc28d851f1b3a36ac1ee8445070100460b183ef002234b430a88b08023058c1f780110c261f9a008c16307de00441f7830b063a085410f8567009a368a444c7ad1b391f9e01085670292052c7e188891c160fd41fb8e1b1a9a1f9c5a748898042152c028888a809b00840988125027600046b28d7d03ae1c3402680d9111229e44ac80910de5004600890e2916305240a587b50a9601447e18d29004e222e822883e8f6b34843d6c05121b90fbe1f78d0f07fa33840658d0f07ea33fa3aac0cb19fd13f602e87da87df09142c58cdf07de33ec0168521043e340c0b1830b0942184c27e8cff0c36152c41f88010ffe3e8c3a985f306ee438c1e08ceb0a7a171c363868d0a9612a418986d70bd617c42b1822119da01740cc45498dae17aa27ec61309ef14844198fa310022cca1f7ccdf02c605240a584f6843f058c0a4814b043e0fbc66f8cfb09ef3f0c67590e30ea620040a581491f8633ac291903287df439c0b143b587ba01da10fc21f02c50ebe1d785630ac237221d7ce6b0aca37121d4c051071d087e29081490a9615bc10f8801100a3e8c3a982d90002337c671802d05260de423a8ceb0856344c020829d01fd09f62c5901282c70914692827d1bbe13f40b18dcd075233c401083b500021c3c16c8fa30ea620141d7836b1ba6152c7f943af875e374c29084750fd23fcc2a48deb1b5e15142a38def0a7218b40b78efb1bcd0ebe0a4814b1f86) (ReplayFast.packedGroup 6 0x31c1234011863a0c4c0a5804701da0a64023809119fe014446881631a5a0044038831d02920c2c0a5816f033a085400181f908ea070c6fb863f008600741b58e0b072e117a021c0510486010c1cb8e0a8c7f37dc6b790f3216911d600181f902de052425484af029621dc00e84751dda0b2c23b8d891c72119c53f4475800607e4028830b063237dc1218a850d2e38d4150828314e9090e0fc80730b221c3c29787531c1642d423a419d82c6011c0088071012233fc468855f01da38c42a880510292052c7e181bf1c1642241cb80730e1a3fec0ce82431de2362441386911c4d090e18983191c720b543dd81251c4d067677682cb1b12412471c40ed81da09142c581630022011c03886190ab617bc0488cff00a2234418e8313033a091c31f8db8833b09142c581630022011c03886190ab617bc12180d481db011c0488cff02c600440388245063a0524185814b150a0e5c1ba8e0b1f860852048c0ed11a202440b18011008e01c41228403033a23a41e587b091d301441fa83f71c3635342c586190ab617bc121863f1b69067604880ed11a2101c2018163008e0f040088071048a0c740a4830b02963f0c10a810b114e12cc25484a1095e052c02883f507ee36a47dd81f9018201cc110819c91a305240a587f51f860b22076c0910782058c008804700e2091418e81490616052c66f83cb19f63f0c10a810b11a1024612281630022011c03884b3029212840a5809101da33ac7e183e711a2042c30c816d0292052c30b891b003a05fc56540ed86160c740ba82150122058c1228011008e01c429880ed11a1234e17981ce91a30fd4687429985320352076c58b0c32156c08585c91ff203b41d8c30b0942160c1d881ce86eb14c41ba4091873a02421bac58b0c321e4c2e4409182c6011c008807101220dd2453c3f51a690dd60a4814b06ea34847e182c90f630fd469a83f71fda346a1bac051048a14c418e830b02ea009410a80730e1e3e8c8598d2907ea34d42c586190b9203b469183f70ab2229c68d409182c600440238071048a12cc18e830b094200841ba817504b2085404883e7021605de1fa8e1a812302441ba830b063a05d410a8a79163e0dac185831d02ea08540a4814b02ee22ac00e417786160c740ba821502c6011c021837f12ce2c8406a8021029601441fa859100e613c4387875302ee030445380ef1ace35e40cf902086eb058c023801100e2091418e830b06ea0854010853107ea36a42c58619021617247fc80ed0f61207670d881d1a990dd602884b3008e12840a581491f860f9c048802102c60044038824500e60fd4387871b13f60dd40df816d0292052c286810b02fe241400e43758966011c2508374903b0f7c6da450d89660c742548313094212bc0a582490a191ec602887b081230004387816303f207b40108047048a0044038853100a20fd40488da90b16186408585c91ff203b43d8cd9707ee15644538d3e81db0dac18584a1086a404a048c3f51f4607b401084b3029212a425084af02963f0c1f3810b1c360ddc27884f50a5639a41fb85491f7635e44538dc5037e256c04880ec86eb0f9c55d407189660524250814b1a62341c7158021073a014440e807103f236940b68fc307ce384c4da8903120a024400e80411aea03b4387807281db3e8c37c80ed06e901c66988d071c562074028839d004212cc0a484a1029623446d2816d1f860f9c70989b5163e241400e8041031235d45e780ef00e21ec41ba48d1903a01441ce802102960fd403985911c9e1c3c278871b13f6355445380c1048636fa40ec051073a00840a4814b0796384c7e18da503f201cc388877707ee101c40e8d5484b30e9c12c8292919f190c31a48bf82de1c562988319095e162c28c86990d2618d236dc073201e1c9223ac0431add10d632186c684b33e847c4404b83f22c7a023c011008e096472783fd01963552023c25902c6091418e830b062614c430f8047042a012c68784350b0606fc0e48ced04921c5221acd0f029605247e1831d0626157c2ae841719da0924020822d086a1a7423a443599c6345c67d84a9094212bc681846d089a10d422d8b9e80970c2c18e8047042a091430f825902c60c4c065824d119e012c45f8ef321fe2a3a025c16301960c7412c8313049a052c0a4830b008e08547e182c9048a187c25984a9094212bc46985450abe157487f88d711a21b6c0258a99152a17547dd48d3919e058c065831d04b20c4c126814b02920c2c02382151f860b240b684a1095e23440da90ff11a600740c48041089a235c0278955151201cc548870d01de17cc6bc90b71a75235e6e288d587fa3502469d0ff10f5234612c80cb119e058c18e8313049a052c0a4830b008e08540b6817f037e007487f88c6919f052c0a4830b063a011c10a8fc3101e09640b180cb06160c740238215048a187c77990ff062609340a581491f8614c418c869d117e160c2ae841705a606244608a8d15120b7c54548c1872e37ca45fc2450c3e0c2c18e8047042a09640b180cb1de643fc189824d02da05240a5817f003a1e4c46b88c30dda233a45dc24921d51c5e298830b0942160c2838716875b34a4697907920c634dc3458d38859300840138d28808f096418e8313223a43ac12c8245075a0b2430f840102c605240a588bb11d2203c23c81250276)) (q (ReplayFast.packedGroup 6 0x33c40038cdf063a0c2c016821519d607e404dc0b913c900b605780d502c633c4003822f1a1e088476f802d1a0e0aac2b1801100d2339c0608d0319be00540a78cfb0e4604343ba8d0b0b1614f42f690130d9a18a4340866b1a2d00b600880690012005418e830b20d604bc10d40078136001c0088163034203046818cdf029e33ec016809c829f337c678801100120c7418583190c2204c4830821b1a16338c68981ff204e33ac15388b0813b33c466f8007063a02bc189824d0136027420d810d99f6186c30e8d0b1a0e1c8c3ba409d99f600446788cdf0182340c0b1806919ce001c0d0809b009204340448009096612841e0841907da053c0ac89fb0e321bcc27a816506ee0274675415983da06720a7c7af0f661bcc38e8165013e33ac0f69070821b03640988ce2813b3bcc3918d06813702bc06a4007815e0354200801102c601a467380c11a06337c0448cd519e201240a0813b026233d467180d90052053c37980070df21bec38c877305521c8405d83fb07f20ff40ac8d0f02d2026c08684bf09760272086c4ef021a1fba04dc02903fa053404d416999e20d9c5c0410d8ac61e6c231810d055e02cc0f8825d03c217dc2c285ee829f05040b4816b10a22334435814d029e136c277815901661fba0b1c0c11a0602bc008812500d503b63f784ee818302bc06a801101da33b40348ce708ba11e425484af08de337c678831d06160304110822f1a1e058c10d8d0b03fe02e44ff41638ac6222a097c58b0ac60c4c18c8531117e404c33882d4818300440768ced00d2339c23c84a9095e11bc06081a1025e117466f8cf1063a0c2c10d8d0b03fe29fa097c31d015e0c4c1268011034201a466f8cf1001204bc0b1819d83f241c46754163876a33ec1c98ce708ba11e425484af08de2c8a097c31d015e0c4c126861b0b1600440d781a100d2339c22e8cdf0092004c0048015061612840f682150a7a064409782fb0b8d04be1e083dd19f600b41c989fb0e321c747fd87b31f9e0e3a060c0c107fa343a060c01100d2339c22e8479095212bc23780c1171103b60578011032a0c4c18e824719e208ac2ac804909f21d742f983f707fa1ef43ff8cff1a1e03048318d1701da1ff468340ed8ac218746d08b8d0c1a342a060c47919be33c418e830b095212bc1cf838b1a0e18742ad85f11b42086c68581ff15e2020e33a846c80e336843ba8d0a809711741704047804604bc68e403986ce23d201ac53b00721412008c02f01a60042017c011048a011c0768563005e00d471581c5033a422201ac011008e05bc025802f1c1605240a58083006a00dc00e8395111900d60178d2d02c6011c07680830ac606d4110801102de012c70582450b1612cc25083e7063a0c2c257821508be000c87180c114f61d3401a877714f201c41b985cb14fa14e422940838022011c0b7804b005e382c2908d2d048a03b42c584b309420f9c0b1831d02920c2c0a581bd042a000c84e87531002020c00e85030b960e542a585f7107d00be008804702de012c0b1802f053607140de83791c2636941e5802d03f214bc7fb83911f420dda1bcc615073613dc6ce854b21c6148c2b4429b85360e6c02380ed0ba200440b7804b032a0de41fb881c86f3052c0a4804702de0de400e802f09661284008804b07890de60b1829b008e00440b7804b01da0f7c017831d061600dc10a837910661edc38190e30f610de601b829914f10a6e122804701da158c844819d07be07061fb8d54833b158c2c584a9062618642a3402f808e03b401783df033900be008804702de012c6948163038a07040de8d311a4e348404180330a420e940a4854b213e20047d1875306f205ec017842b04ee03fc68e40ed8966004402384a102de012c1f3863f01da0c2c18e81bd042a091404187de81db0a6c718801107fa03b214dc011008e0c74189829b006e105c2d0429b82c60044023829b02de012c18e830b042a12cc25083e7114e154c0bb47df8292052c00e85030a2218942e5429b83da0a6c3ef845e853700dc14d47df914e07e41fa8da88c7f0044023831d062607142af85a18b4206d222fcd2d03f2000a14cc2991a51097e17881170cfa0b52048c58b0fbd012e0a4814b06d600e400e4047808e02440ce8313063a024412384b304be0c2c22f8215008e00440b18245094218fc41283e704860f2c02587b0904b0c4c18e82470c7e05240a58039003a22ac0fc87b187ee34fa31fc14902960e441218039082e0074289863f210a43fc45281f9104918fe185831907360e647968da51c7a111422381f91ca635d41538289115111d618e83131175097e048825e853307e46ce425f8a220c2c18e845f042a091428184b309420dac1f385cb0bee011c0b18313048e067412f90ff02160a6222fc0470022058c12284b3063a052418984a1029605b47e1803707ce105c00e8091048e067412f90ff1b4217dc30c829985320fdc6a042998ab208ac6a683911d8e355212fc8cb0796090e1fb8d4c833b0fdc68d4091818e0042023cdb90022011c04840ed818e353a048cd2d0022058c0488244818305240a5887510ee0072048c55900ba052c0608d4f045613e43ab875907fa1d4c3bb8e310b1601c42f7855b082e38ac01b90e3000501c62fb825d04be07b40fc8367000637dc01b81c70535011e18e83130087) (ReplayFast.packedGroup 6 0x9166df8dc5103236d210ec51f0c5a357a0f0c61b01a9065e01e819683930c4c25481e10db2379c7768d8102ca157c0b78531063212bc6f786990a9e1b3c23b8deb0c6a119c315852d039107862af816f0e2a1a743e741c98cca24b42c28518835f410467541978a7a084c0c74107861612842e685cb0a721b1a081c14902961444289801c805f034c066802e80fb17c436b80618ac217ba016c051004e01cc387870d07f60fe47d18ffb21820ea2015c02d1c5e041c00482451c2e040c0158d5900be01946858d8f07460e847258e41218e14d429290611a6640446bb8e5d00fa008421580d91b4e14b41448726805707846e18103048a385c0838009005a38bc18e830b06260c64057802b1b1e018468583a30742392c72090c70a4a41846bb8e5d00fa369c10e82a70512378c123822b22222b9a03ec525218e0c74185807d0436409a03ec31d06160c640e4821b05463bfa015c2451c2e041c004802d1c5e065c0158d0b004a00846d38d330a861fb2015c197048a385c0838009005a38bc18e830b00fa033c699821b005606ba0cbc25903c2370c1228e17020e0124004802d1c5e01f468582871a6602246f1822b032e1cb2143d0c70fda150c0e94259815e07846e182451c2e041c004802d1c5e0c7418583131bc6091c11580d10436409c8888a7283c3040c1228e17020e0124004802d1c5e018c68583a30742392c72090c70a6a157c29290611a660e146bb8e5d0042078420c858283c306fc3c88da68207091470b8107001200b4717831d06160784685825900ce01a46ac8d8f01a2378c10d8d3300424364044870f050e06840818a0b13f2094451a428794f2409c8884103809206940d081030df202e44624103820602e45b44259805a38bc4348dc303c2342c2ac802d1c5e03446f18d331ae61f92122c10704b2018c68580271bc6019c6ac8245009200240168e2f063a0c2c0a580730e1e3e8c3a983fd1cb20a1c278854b06ee392c1e0861d1de6369c10b8ff7015a4442143c10704b2019c6ac824500c6342c013804900e60ff472c82d9100a0dc40168e2f09661284143841b01a20fb2143c02d1c5e17dc30e883f1c9509666f18245020e01246e181e11a16009c2ac8259005a38bc08080cb00d509666c780651ab240fc3f2424583c20e5c68541e1805a1082083c02d1c5e034400840f18a5e00cc8068ff6805b00b41fb8d58805b00b40618d32805b023c1fb8d5905360a1c07881e11a160fdc6ac8401011e096472582450042013c039870d1ff617cc387819502ce12cc250808f07d601946c7802d0ab23c0c1c781c90212041c4f5893d01261be212cc1e11a16008402780730e1e3e8c07884010966128404783eb10661f6470b40f183c2342c01083f719b605046d382591c960ecc29182a91b86013c8698073052e03c2154c3f71ab2023c0338244850f370c033801084b3369c12c82871c2d0a6e0f08d0b011e0a6a143c535080212cc250808f07d60a1a12cc1e11a16008412c8de283c30fdc6ac808f03c10a6e20084b309420fac1d983a71c96385c29a8287870a0024122419782ce1c7c2f981970176040c3794229817e00420fec4e702bd078602f8244835f409c6d3419d9bae38c43928db882d736446e2804b1c8905a625483130db1058e1fa8dd682b30e8c6ef414f87ee04ba09ac7a706d104be25984a9094212bc6a783f51f7502763da8d30805b370c6c78e011c5e15641ce906e800f00b40978581000e3384678809d06160c7410d80cb19be342c0ff84b3094233fc1f5860f079a2cc2097c011001233c40038ce100ce00b4185831d013a086c6858cdf03fe33b40328ce7095212bc4f2906b19d605e43a485f30e563c0c67a810914fe04ec237409d99e204bc04e86051a1d02760168011000e0274670412f805a00440038ce100ce33b42ac806519ce337c6788049001212a41898319095e04d40fc815919d6072467a82d10562053c30c812f1a0611bc22e8c20829f33b46788d0f029b08b43ca4135805a00440038ce100ce33b46788049021a343c04ec55b013904be01680c100210436116881f0e4903062988013002a0c64257855b0ef1027630c858b017e17ba016c011000e33840338ced0ab2059c0328ce719aa337c6788013002a0504683802d045208b41118d0f013a33fc30a839b0cce3b1c68b8cfb0ac203042ca858b0a761f8c28c8d130c52147c84f88010ffe200c3fd85f31ff61cac781882719ea0adc68183f1026a1624671879f03fa053414383650d7a0cea060cd07013a33fc678861519be12cc18e830b0942086c68583eb03fe0f3459a409d800e41a2016cce100ce33b46788d070ab20194024801303321d5c3ac85f31f461ddc3ff802d1a1602fc04e87550ab2427c1fa88330a3e343c67d8d130b1615843f1409d99ce33b42548313063212bc68b82db08ee119c15d8b6e80e3184c12e402d83fe182412e4007815e0354016816319e2001c1178d0f0ac608840608d0319be02240088009063a0c2c18c809d037606fc68380710a86184480890610436111c151819280e333ec086872300e10276008806919ce337c678804909660c7418584a10632085467581f9013a338c09a8cf503ae149467d869706ea344c1508d0b07da0a0c1e78afa813b00ac0fc816501b21bcc3a490e3216a341c0e18cf4805b))) (q (q (ReplayFast.packedGroup 6 0xec01f808f013a1c3c000409d80561d4c04e8d6b111236742fb852302f6172c14485391c3d02767d180778a420504028854b00e61c3416c8ffb100a0e3c08286ad0d5e33640b286f480e300ac0a580510a96012c039870f05b23e8c3a9880500e201dc05688b50ada17dc083407787820f841f18dd71fea374a038c02b03da084c3f08d988097052c03b4047805a011c025809d011e00ac0a0814b00a2152c039870f0e1a0b647d187531ff620141c780bb19ba04ac0828e1b00e20f8c3f081ed0159041626e854b0a42427c08283768257337426e854b011e050401f803d1c3636a429090b3213e04161db90c0817700ac30083fd07ea20643d680bb007e00f444440bb813e052c04d80ad018a084c001409f87c20f8c705409d82de00ac0a4814b003e009c01280710c020ff404d8067003a0dac4448213015a0f841fa8e0a80e3052c70d80711b51026e0a58d4d00e234fa025c04b005901de00f8076808f00b4023804b9bce0ff40258d4480ef009c0128dd31b3201c61f18061842602b2025c0c502c5011e023804f005a023c0a0804b19ba0184004801f007a01cc6d482350a1901860258cdd009e023c0158141029601841f080ad018a084c6ad8da9004a08d40394061809612cc25484a1095e38c41fb80c31f75012e027802b0296180439287db021a1d7429081ed05b201cc00f80ad07c20f8c0bb8e0a808f00b4015814b1b5e371430087ad1b2e084c01e80ad07c20fd46dc402d805600440048049005a019c023809d009636bc6918dc500420fd40398db905b220143088244809700440168067008e00ac04e806100ca01242a680710042349468f804b1a6a13f4837851f1a4e1a3c69b40718a9a00440248009005601cc38682d90be6201473c8071045a058c2eb8611107e374a038c0110092153403380651b2205ac333906f1cd61a547024061802201246ef8d311b7e393c01086da808f00b406580470056162c008802d00ca019c03b822900e236fc6c5866700c23952038c02d008e01dc114802b0b160184008802d00ca019c0248009009601c401080730e1a3fec03e86151b7236243338e3880fb36048248dee80ef0e741d18e2a80e300ac025802100e2026c6df8d8b0cce3952025cd311a3e348c69c83a30ccd011e008802d00ca019c024804b004234c468f8d230746152c83780471a4d012e0088049005a019c032802b001201dc04d8dbf1b16012c2ac906f119238f203bc5f700220124038c3a321bd01ae7f484a906261b5a016c02b005a0044024800900ee0e8c035807d004201cc386871105b23fec3bb880500e2351404f812f1ab6184410f409f809201a469e90491ac235142a5802b0a7a00542e8858b013e404c10e909e80e30044034802b0a7a00241fb83fd013e36046c48d910b16158c30d85ef044206840c781ed00e1027e024802b0a7a004c8248853013e06541d7802b1c1638c471c858b0fc61e3471a409f832a0ebc00480150056184470d8e230b16186c2f5866d202501f62a583a30056050466b8d1b00021c3c3868fa31ff60e3c1fc83fb07ee34b430882c9219634a2035c011001200ac03582c90042346c1fb86111a5901ae189831d048e01b4008806b0746012401584b30952128425780730e1a0b642f9880500fa35146a087251f76162c04f8d6121b6018204fc0730e1a17cc3dd80791aa604ac6a4407d8746004402480730e1a17cc189831d048e01b4035802b07fa0fdc03e8de71b5e375c2c5861b00c237bc3dd80791bb604ac6e6407d87ee00ac25483131046235c6dc858b0c3601f2044c52106ed01de0088049001200ac6ef8d311aaa008404d80730e1a17cc03b8d8b00d236fc2ac87e480ef00ac6ef8d551a6200441fe8e4f005a01b4080806b0ac601dc11081e11b4101de015800901360ff472785630b16012429e8013002a01dc1fb81ed1c56063c30d81a10bdd01de015858b0112008418584a100e61c3c38687110e363fec3bb809f209209741e08e550bee3fa42e3402d80220124015831d062640543fa809d00e61c3c3868ffb00ee088412381ab049a01a40d0802d1bbe36946988d551b1605942c881f901121be427889e5020a0e3a016c01100921fd4039870d0e3e3fec80a854b071e00b469f8d211afa022405d810502122204379402d80220124039870d1ff6152c1c7871f0e1e05940168d451a4a360404486f9020a02ea016c5230f5a152c0158141052e185466b8d1b005a1f9c6964077802201dc03681d303520124015809d050e0a6c12c87ad02b20a5c3008d34853701b4015858b0bde17dc30d87ad05331ec41c34287802201b40e981a900d201243fa802b013a01cc3868ffb0e1e1d4c0098ddf1b4a34c46aa8d8b052616441fe90491c2614b47278e551fba394a04ec01100120e8c04dc09b073a38aa03bc011001201b401580d500ee026e1d183970c22384a03bc077151e096400880490fea01cc387875302b2026c2eb82530fc2393a04dd0150022012404e829703f2026c6aa42599a7e0ff46d441599a8a0ff46f3407780da03543fa901500220124015858b0c360ed412c81591bbe374c03985210e1e3e8c1bb85ef078213fc03b425980da03540159015076a186c12c8a7305320e5c5474259a02a00440248259013a2a0c4f781f9077234fa12cc2530c263694709839701e1) (ReplayFast.packedGroup 6 0x3e62097c4c9221504ae2648d9f2215046e3ec81b90429041e0cf902c820b19c433d85a8820711a40ae40f188f63e2a072c35b0ded03161db84c1092d030624c84a30177195c78340ad8ca21b12045c249049a022c731409f867a2f44150409d8996055204dc5bd0435022633a86a280fb1714364407786be179436a407389ca1b5c36983450ba21f340af40718ce64252036c34704a2076c1b4830300d70ab411c4061807a084c0c9404f8a7209f2026c0270a422022025c2c505fa0b0a016c03b20cd00ae0a4814b00e100361ee85c6800f00ac0068007005600b2017c02f1c1e0e64705402f87260e44713402b80f600ba003ccff001a001c1fb802a805b003406880068057030c6704013806614bc7fb400d805605240a5806d005a0034030804d02de004c30f808906d606e400e806701a9004e015800d00c200b4039804d0abe004c035804b0a6201b477985830f261a5c0e1804f0092019c03b87f501aa18440d788c100de1c3c3a58753045e42c46af4077837202241f080ba809f0044081804e802714c42c5861900261e4c008804f8b8e06e41f08088809b00ac016800d00c201cc298806d009a18642ad801306ea160c0278010809b00ac0068061009a01ce4078611150901360158061005a01b4026808903721494008804901aa019403b875d05b201cc01080231a3901de1ce819c80e70e741e4404d80c200ac006861100d60e5c065804c80d70e5c1ce8e1b0c2238c2030c04b001a00b40a4806b0042008c03987f51a3a112469380010e263f1403080ff04ee046a030c02d00e601ac01080231a3a0b242928d2f00021c4c39e802b001a0184696842b090901ce015800d00d60184012802700e6026c00140738056003403580270296084c05683e3013a027a030c025004e052c30882c91b3a0f84030406b80a20034015814b00ee01ac039861107c2031405681ed04260964078814080e701ac03b80c3025e053c1fe8e3080d701dc015802d0a62162c30c806b0b8e02a42e4406b805a156c01586190b1601dc028800d0a6201b418e8313029601ac03e80730e1e3e8c2f782210186091c80980e5015a10e41e083e1018242cc14c40c186d600ac298858b0ab601f406040e580a200ac03b80730e221ddc02581ed04260974068836b009600b403680e50c2e0e1a072c051005603c4060c8e91c1501f600a901c80d7156c30c858b0a2a145c035407780a201cc38685f3002200b4036802b002601dc06a806700ca06741fa85f31b8a05ac6c88559212604ec7024077805600b4008801300a201cc38685f300960034298861f0c22032c03b855f00a201cc3868ffb1de6096438787531f46160c0e18483216220a434b868b075a10ec14987bb1c1d01de46b90ff0fb9004e00980150a62162c30c855b0a3217ac254831307b5012e006802d005601dc0828dd70096041c6f380e50022030403e40e5805600b40838de70ab618642c5800d00ee12a418981b91ba603946ed85eb0d221b5a083c10502c503062ae8013002a375c298830b0942162c30c80c10a32376c7f4866d09da3faa025c0210096349203ec05100e61c341fb8ffb1a8a019403e4105805600b400686111ba601dc08283e1002203946ed80c11bce0ff40658d44820b00ac05d802c81cb009c028837a8177187c20d4077872e0e7446c404f8d3a084c0e7400d8012004401f800d1ba60e5c0048011007600346b4803d1b3200fc6e9801f005600b4298805101ca373402781071bce11d41fe8d44809f070c16581c8801b0024008803d007e007c016802b063a0c4c027855f001a01dc05d824d036a070c02881050256050407282588283013470d412b8012004401d8d7907fa34ea082ce0507fa3522072d00d008d02ee00480ab8186004203bc009002200fc40780890c3e0f843c980a50b990036016804f0abe0024008802b0a62162c30c800c809f013c0048011005600b429881070012371423a88d4809f0024008803f005a00ac0ca804f0156203c03b80bb08ea43fc072870d0be61f72072c01f00e502ee30f8009002214c42c5810480ef0024008803f0156203c0ca803d005600b4298806d01ca162c30c855b076201da055c19500120044015802d0a6201b405d80ab01ca041e2c58619020b156c006c0770b160034007806b8616128403585ea81cb065400f800908ea04bc027819500e61c342f983f7033902ae0048011007a02aa05dc009002200f401f806d011202ae30f83e10e2e1a740e74089872e0e7470540778b8e02ac2e440478a5e426a016c0470746011c016802b0372384c1d380d11c5501c60b6803d0039011e023802d0056052c0388da5042600f405683e11c56030c0e0407180a204147098071007635d42978051004e01cc072870f1bfa3e8c0ee904f1ca61a6c71e4071820a384c2978027029601cc078870f03da3e8c86780ac808f00b401580470b1601c403b801f004e009404d8088813b030c121408980da00ac0a5809f015a084c083838680ef02ec04e802b00a201cc3878fa300ee0f04044809e80ef0144039870f0ea63e8c015808f029602b40f682130fc201dc00181078c22367205dc09d01761c3c2d240bb8c2a023c015814b1f46041405d8ff5078202b41098076820b06e401540bb805622240ba809b81860fdc04d409d8056162c05280a7007a)) (q (ReplayFast.packedGroup 6 0x69c0ea472f85de067c39780e491171bac5a548898dd629a2440caa7153e0b7c55947dd8fba2fd20c2c2f503090b360ed80de81c70b3407142599f1a096425a486b8b8209d632686c481c7038c319827490d30994160c351058120ae19884c51055219e0a1814512991e56267844a84f3043c3ca4203828609e410181568d2b0d4c34a47178c6e1c5a429c2650e2d2146193828e84ff09fc16b483f96be0b7c5b848339d0a0e7c74348298cde19e47b1422384460af2413c3731e5d1bd60ed832f0df9178e19986be8b8b13fc29e85e28a13142482b427f824a1a92102c7650dfa09fc10242398e7e1d0c37e876d04c6171411c42db85b6328c5a5859b19990b6e37a859705b51bd637a8b48904b0874569481f984e0874660481d8e4e32da21ac3410869097616f825c90330d0419142bb85762aca407c6eb176513de2be84f690130be42c081d48ffb08542c5853d0b8d1c5e19887170e4d1fee2d785c104851ef633a87bc876b0ed44ed47f585be0da2396c3310e4e3e7c39647ed8b761f9e31e86c48fcb09c4169428d84ca0a323f0c6e114d11a5626f86948e37099416f871a8fbf1ccc39347dd85be30a203ec34100f91f6e7c987268f9f122c33e86a48d7b1af44994603899e180a38bc0ef0e2d1ef624390548f770d1c1a68c2a8f6f123409f45bf8dca3292180c4d10b7d07460e8830103a91ed62708cc48e43193c39045bf8b7e1ece32686c28d93134436486c70b5a16fc80f47b1860e0b523c9c64f0f250e1e32786c284f71b945fb4203850209ec803820284f30cbc13c412f9fae0e1c09747af80ba3e740bb47ad891a112a083c0e5062e041a3cfc2df18551e5613781068f27123435347918dca27723c6c7310e6a02cc3bf904684f31cc439b80b30ece09e2180c03721ed09e61808279040507be0f783028ef318dc35047758356091a3aec26f064500f601e87598a6e06423aac6451df91d2e33e81170a191cf635f86370d451cb607790728ca7194c32282448e4f0cc426280ef02a508761a8821c8e4702cc0ec821a8e431234351471f808a40ba38ec7350efe0a2a160c10909c20b04773815c8e370da47c7828c8e331dfc3a047179f3e0a3a320c6530a3113f6265833909fa027231ec21b042e00f4846403b807a00ec14f44f38c8213cc31e471586520812122c5e704891c4e1948208840f1654103470f89261b12386c4e706b205720fec35903f91bee49a85d512611bde68a86bb1a191bd62ce8ca08de70d1c1b446db8a6e14cc15245478aea151a35ec8fb0dc224d2357c17102de0922356cee70579172629e85c88d2b198c36841ad84d2195432381ac8d0b1adc8054681867e3daa33dc4cd1f8119ae48b8919003918fe1ae90228c630a7c2a082a28c5f2d2c3708b4c8c53076c2c4460f898e165c35f45ed8e8a0c0a249c2a10a7a0bea21ec43d09260f422f1c1d103ae018c7d845c5832a0b4a2d2c1db040516862438f7e8b2319dc16a45898bae0aba2c2c5810c4d15b61c3820280d71cfc3a186fd0eda01aa27ec73b09f915a60a187388aa7178436a454f893211322a3c5650d4114be20f810389c2040a291c1131ecd00fe1c490e1007e085228bc50b0a2217aa289c3391f090bf6214866f0c8e0bf2286c48b08e5141613482d089fb20ec35f44f99d161aec74444f78aee146227ac317043513c618b821480d3122c03444ed84d219dc169404b832a012a259c18b013d12be76f90a10da9121677382c68907075c0e8845f80c640a2158c35f056101a685081b100d211ca1dcc26907723b8435a845e88ef04040ae4475867e0f8a234c32b065225ba231c5bb0159117e1348ee106b61adc0d644538cae03f4152443b8ac21a2221cc17d04310ac62f485e7056110de33b90350d8d10862e885ce882f0a94151853d061e219c2e541858caa061415243fb8b7a08621fcc2990aca09221f1c5b90d910f8624d84ab07d90f7e2c0862087bb05cc16143db83c60d7c2f28077053215947cc43c982020b521e2c6b703ce0c8a1dcc33d0316195415043b58dd627621d9c12d05490ec609882a4875f062c32a82a4875b18bc35f426b829209ac7c343a7a19a0e1e3b3873686f701a40da4379883e03121bbc58b042d0dd67bd848e86cb13fc802433b811e0272154c31706120c74154431989861afa17ec26d0c690bee15082a30082063a170c92f1262146216dc599165d0b2e13686471fc50b2626384cb13810b1633a8436858709ac00e42bb8dd62b6a15bc6550d410ac619e8f871f2e09b428c42af891e0d5481242ad8bca1892121c68504850a66124829904990aa67cb8fef06450a6e1a58347145d0a5e1a482968533019c844404b9dce012a14bc34716e10a4e084815a85130c8c7cb81e70a310a1e0c5821884bb3df41b442598c621462122c5e90a31090e3408518846b079c856422989c2057a10fc5e50c41087608481e189c205720eec0fd08a1074e0c281d6839306bc31041ad8a32070c0d682d2838719c433d8518838305f40eb41b983c6085a0d7c5df0bc614620d4c335220903c626a80f0828f101487d405580aa13e206ec14701b9067619a812e8183123406040ad867e02b204ec339013905de02e87dc806300c40ee416b866e3ef20b2c5372115058e02d904880c314f40304159808a409a0a7c0451dfd05061af85e90346) (ReplayFast.packedGroup 6 0x37c42b7868d1bb915be2a68fdb1bda1adc3f48dd50ae6416c3f18de50ac200d46f485ff1bb109ce2a68fdb1bda15bc2908dd5209a09cc6ee46678ffe071c0de81cb21ca37fc6e0877304e6199c71f81291b191dce0e581bd038e1ffc872816d1cae1e143fc85610ee61e3a3fcce5107fa0fd46ab80c91c591e3e35b86b50a3237fc18f831506ce010c46147738396071c3ff90e50f0a37fc3b9853d20ee39323c2c1cb1cae06f46e086b70d6608841168e510c7715842fa46298d6e1ad40b6836b0a861462306c1b71fb6397a305ce03006a37e22d1ce43006a38a229ac5f310460ff46e3451b9c2a0e5c68444fb8a42147c71040138ab201543fc801289e707ec7fb415b86960c9c132836902b61e921e2c0b90c510ac635982b087670cf47c383c50bdd0eae7f88f0285d3220c44282df10fd0a0e2ac901a82f30e4c797402d8756146c29b85310a6a00b41d984f305061e3c3a982e90c1618341c981791e2d0ba61c98f1d1dee0e6484e8f47019e3af2141c4f307560ecc29a853105060e4c1cc80d31e8d0a0e27983ab076600b42bf85350a6214dc349868b0d22182c3068aa107263c5c7758f1f0d760a0c0bc82e90e9d05e6775817912bd13ce348868b0d26146c29b85310a6a15fc01683b307562a74541874d0f0a1d3c40d839114ee2c8427d84f3158113ee3068aa089e70e44141860d1e421aec279863b06e613ec2d18201019e3ae253bcf051e763d947ad8f2705060d9c54d809f14ee07e40678ec095071a4434586930a6e14c429a802d153a0ecc5418f051e763d9401990b095072a0c560c60d1ddd2a0e019801303f62a848588f2a875700b429a85310d220eac5418a9d9e9a183478c4a838d2214c41d983ab15060e5c7544a838d2200b41d58a830c1a3a12541c39707650eae1d983930d161a4c28d85370a6a00b41d9853107562a0c1d0860d1d010ba640d84f308fa0ba454e86e50cea2a8c0568ae4953b2a740568ad695070e847498eb11cfa3a6c2198283006613cc80c817a87572b041d583931d350eae1d58acb1dee3d54375802515060ba47e3817a95830e8435d83931d3d2aa61b9843e95433c4c1c98f14904f1044413495f819e3ada1d9c57f155a00b42bf86ef157d00b62bf857b1582257c348868b0a6e15ec29885350afe00b45a783b3163e2ad45678ad508fa2a821d9caa90d161a442bd85310a6a15fc0168b4f156a2c8c1d9839715f50ece34586930a6e0ecc4af4b2388fa2b54567c67516452aa629b857b0afe257c550c453159d257e2bd857f154215ec2bf8ac112be2fea541ca8305061aec77b495f8d221a2c29a84510d2615ec298857f005a2d3c55a8bd117122aa416f895f0d763cd41d5812d1d252e262bf857b156a1a442988535005a2e245a74bd18afe15ec55a86910a6a14c40168b4f17a20b7c5c48aa897a314d4349868b17a12fee348868b0d2615ec29885350afe00b45a78ab5159e18e45c48aa905be2f4679b86910d161a4c298857b0a6a15fc0168b4f0726257a5c4c67716471b845714acb9e6e2a0e35d8f3492bf2c8c79d402d815a0e1c35783011582257c5508acf15062b2c56d848101de02641b98edd005a3aea5b4c6e717f51f6e3ed8368969f15ec2bf8ae0966b0e4c7404b3387263a32596c3931ced2c9e1cb8ef4889713342254b238d763cfa590c60d1e552c7e7a886bb1e992bee75486bb1d591f2e3e584ee95df144c840815c95db16e41c34ac786be1b5255ec5ad21592aee05c87cc8b1302e42c444558662054a033c06708a927ee1d189fa936f06cc0d884ff217913b617584ec90d70cac4db46af868221aa149c351052509e61768278859312f4164431d863a001c2ca830b043501b63b7806c81171abc045474786a61d1a383c3590e0d19a602e866882570cd409545b5810a16d254ac35316cd12ce29984b28cfb19f423643a592ce234474b83a51d4d23164628ec91da208b476548c5845623147844a91866a0552547c1171d692a2e18282d4936f0cd44db4a89950a31fc23d8c78950b11fc2408cb094ff29f4484847b120d114e17b845294fb11fc240891e94f706745844a6589b2136c26a8a6494f33c5c1cb8e8294eb314c23d8c5a94e73bc42364a0b872a3a324fdc3971e3527e61cb8f3293df259c4f5ce97072a3a9a4f2ce87072a3a024e6cc3f090231524adc16d12b526ee25e84bf137526fe18b8269053126de19c8b1a936b0cac0aa496787460e5c7a5495b82e2085a4acc3a3072a3a5a4aac4bb09722e4a49ed06507d10e0e3ec8381070614fc152492f8a6614dc150491d897e12ec25c89be922f13441f243898b6616e41c448d382da234a481c0a7003923a625e84bf0976271246cc30f1df90a2619e828891af12f425f84b913992356605821d18b5234e0b781ce91a33d641d18ea28a7714ec1c048cd86560ca419689728a0b3ebc0ae406580ca019c28248cb96fe08745b348c9897a12ec62442c39f2e0b0c191422b845e08ac78748c5846e3ca2460c17d11a522fe7938eb904023bba15fc347057d22ee17880870af2223245ac7271163420410e415b86aa05140ad46418c8a19021c3c4cf070d22ae1a6834b14d504be04c859b025d1e360a180ef0f1a1c9a118c0ef0e3a1c9a0adcf7b0f0e02cc0ad8231057922a613286f4914f044c0d582d6914b14c429c86a0911b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ac87d9063e017c031830d108a009e18a831f048e1acc2f880271aa20fd46ae40278d6617c41fe83f71c65003601b8001004e140c0068190806b187c2c1400d86d6034c186831b006a01640068697006338541c88e2c804f000418f84b1061a0c6c018805100a600e4013871e80a712c418f803100a204e401a4051819e03240464031806e0c6c256816d003a00c40698038809b059c3d740398002127c25680350e3e02ec8324035806a0e4c1c88e28806b38341cc8e10806304a409980e6804f413400640239a020086000819902b10036099813d0545000601c800d037e06ec00085410d4d000601a8001007206fc00681bb004205b467c8cf30d6e1ad41b388f51f9a1462006c021007206fc01a80011a12152c679800d19fa14843dc80350002008c0928ce88047008c0108039037e00d40008d090a9633cc0dd8cf90d6e1ad4359816d00b6058c1c78d1908ae15943448519033e0d9c0e38901118617646884023807206fc01a80011a12003467e80210a9633cc0dd8cf90d6a1ac435984ff0a7a15046868d150c1a18244008fa300623394011838f08ae009c67481631a321a240cf83670dee071c3108c64804f3e8c018811f19c9008e02d811f19d1003601c803500021adc35a836b0a86404c688800d07ea3402006c03903760c3418d800c804300e40df8035000234240dd830d06360e541cd839f19fa3404682800d80424192000c039037606fc01a830d0636000400683a1073a146c8328e3f1c5a008622284470546066a006c241000200e40df800d0c52159472b86b70d6a0dac2a190131ca2069c0d1854507520ff40b184571aae0fcc6c6400d807206fc0008de1037637fc0288e15004e01bc3888777001a39441fe8d5707ea032c716400d8d6e1acc2b185f500a617aa000c0390d6e1ad42a583a300020dac2a190130ae21adc358905b0ae617dc01080231fb238cc0068e5a80471adc3588de5001a3762010c6150bfe37a2000c04d0746152c12083a908ae084c7108541007237541d1854b00a209846c382731c4a3c0470880011a56008440282d900ea008c08f8d6c80431adc35881b70ae638642fb81bc80030e8c35a86b3004200046bd82d91c3220142b98fd90bee387428b827c84e71ad43598565059e1a22130c45d02c638443468e2484270e8c40541c78d6e1acc2fa41bd842617220cdc14f0333011418f830d2192184410d403985f200e208ec605021900e601a81d50af205b429b811d033200d435b86b50c52146401c83970d621acc2c0890f12221b744894039833638946ea8691008600e20cdc19b1b6d047608e8199006a05b468485370af218a435b86b50a3206f468c81c70d22010a0e3c03919e506f6677819b862a0c6c33082b305a61acc47986b111e2160436e88ee833306646fa8629023a15e46ff4199806a075401a8cf9072e36cc18f83150d6605b429b8dd1033215dc2ad82491c0e08b45c885d5171906666e88db30d6e0c7c35a83150a3206641248e07045a231a0ccc5810d66145a08ec0350ace075203ccd19072e389202accef072e36da021c0431a0a0e5c708404387260e8467e4035837a071c0218055006a01e408e831b062a0b4435a84a70d6612b42a5846f04e61a242b0819b073e0e6c6de8ddd1c8e168c0cc86010a3a412a0cdc39f1bf5047608e848d20c9066602e872b1b061c946c9411d8a960e546c38db71bea375440385f30ffe1a3427d908e80f3015402181c7037a04e403c40d981b219a201ac0550086071c0de8261023a066c832846b088e00d208ec199023a01e401a819b81a601661cd83951c1900d62a58037063e0c3418d854320ca0e14826842b0546064c054821b0b2a00d41cd8e3b00b2182c3b98dbb1ae238dc159862b03360a1439440798a9609cc1cf839b1b7a37746fd8e490b46017403c851d0c12412a0ccc19904c109ce1ca839f1c2109861cf839b01a638a20ccc54b0d6a1acc1ca839b033218a43448dd51b6e0aac3468f0300b242420ccc56109fe00dc18f830d0636047434682a3032607b402c81991baa376401a907d043506662a586130ad6200c3bb826106ce36cc703878f0219016628e851f09f638dc01a8e5e80ab072c0698e2d018e0fdc6ab40438086072c13985f3037a37046f08ffb0d6601742ac81771e060a0c392805504420aac3f4845720b23942021c2731ff617cc0e381bd062a0c6c2b7804305a214d402c8d850332199c6ca41998d6601740bb82830e4a088422b90591b2501662a686b70d660164849903d03321c947038e09044218ea29ac1bd06360c540e3804305a209cc2b78ffb0d6a1acc6bf854b00b6058c1c78dcb08ae1a242b085348087152c0de81c704e615bc2f987e30086208c3f48ffb0be61c940cd82ab104612c435a84a7093e1acc25687f90d1215840638fba8ff3115c1c747e9838e1fa40638d4a8fd309cc2f98079018e358a021c7e3037a071c139856f0a6a1fe435b831f062a1acc2b080430be914d629a87e88ff306f41398ffb1b96418c0948dbc8fd3031c6a147e3837a031c02e80571a851e3e02e8db28f0b320c2028c6e8ee701746dd456f8be636c46e8856f1be2199e1598f028adf17cc7fd86b302ee3c0c14182210556115c82c8de907fa031c6a34273838e06f40e5816d0ffe199c6f08db11ba215347ed8ded04e6) (ReplayFast.packedGroup 6 0x12443b809b03f2033475f83911d75026e1b58817000501262dd804880df00841b5806e80a700841b5805300df034c02a405380a60084281800b01360e44001806f1eb5026e010836b1dea3d34037c1fb10ee033410c4059879e22ca02ac0551e860e547ac405587360e447a540538042142c281836b00a6160c44d80d30072181c2fc4053804a188a01ccf5d07223d3a012c0150042142c064838b1122014454788a32112092c43d822b0bb23b42010c50b0a060dac0298021008e015402c8583001600d42fb806f0266026c0128897072e3d347a7852903f615442c380391fee1d243a688130eee176c373825a8267014c1b58021008e140c2858059006a003c0c880ad0093012444f405986d60084023858100b1026e02a802106d62c9a037c05500420dac02fc3971e31016617c805900a604cc37786e90136017c47f805102c6047400d8015023221bc084806e82c714442858503001e19dc7e99035083617bc340807d033e064c0e7413380b2142c02a80530802144447e86e70dda24e449b805100ea24a449184d5097213bc3f78f7b026623bc33b8fd30bde032c3974133843a21ca04dc6ef0135047647386ef11dd01be02a802106d60e5c77240598a06142c288851505c2016403782ef05ea23ec47688e10dca1bac49a893300a201d4493892110be22d4438406f80aa00841b583971e610166010839706d6015478c836711f501561d08020808f0e844b3402180b21ae401085f700a6140c007836b00aa3a5c023861f0c3a16040568ea91d0a3aac0c885270b0e39ec01981fb0b3e204438184f280ab016403a836b0042014c281800f06de01bc08e861f0b02015405681910d321a2c5968b3308da12647d2834107263a6c74081fb101904761b580e787260e7c74c405580b201d4037802100a60dac1b7861f0b0202b4361849908da01543498b331102120444740758c9e036202cc05900ea24d4028838b124d01d602c893306d60084029807507260e7c74c861f0c3a3a6c74e86bb0d9e3a7c3458ea080eb0164499802100a6011c30f861d15f63aac34586cf1d5d016602c86df0dda24040288067871623e202cc89f06d6008402c847f0902160417c86a716661a9403389251256195c54788e511e20b7c47f40678dda1b7c033405980421604023405380a60162033c9010cea23e2023c36b13d500861b5802100ea2564753868b008e019c073893701ef1bb447e40e7871603da033c38b01cd011e03a805906d6019c4ac8ea700421a64747864f0ca2047420d8503001e01f40c98e7b026639c4140804711c61d3c37790988267006c00780fe823b0084281807506d6256475386510c9e1a6474780670036003c49088e106e6246403e81931cf60a0407f8e7081ef1b8c374893b00a224aa073c5110a16140c28a836f05c2249c499846d0dba13a449a40d986d60dbc3ca409b8dc62402010c38b004101e600d800f01fe1a04268841a80430084493892900b71bbc47c40218a1601d475680670a220dbc02d8eaf08da13a42f58eab0df618ac2aa852b00421b8c42685d30cc9016e03a85030a16144428a867500f20b8449a85eb00b501e603c89390dce017a03cc6ef00bd01d61c9806680df29f4493847d1241019e1b58e810a06142c74b80530a22145403382e111f61bac12b8933117201f420d406786d63a04281850b1d2e0e7c74c858308fe017c1b382f91665017e47e88f90dc62404028c4e900a1016e2ea8eaa80b30dac02c8e9707223a8a02cc39d06d60e5c7a1405586de19f2029c3a106d60e4c1cc8e9480a30dbc0414049910e1bb444b40438c3e086201ec4ff0a0e172a01cc221045e08b476680671e1500c6211854f1ccd009e4fd89e4801b19e42364001801a000435886b315862b143708aac804740e455c8ab30dbe2ada010c6cf12710036000800d004214dc01187d900861a4403c8039001600c40138d110092343401e86971a29012635b86b10c3e171a01ec6cf0079009e00680230fb2008402180390062000429b800b0d2201e435b86b1072e387436780271c4201242e38e19007b17ec01e40498bee187c01e8e18804f003401187d90042010c01c80010a6e002c34880790d36009a01ec6b10d661aec2ba8cd2807300e41ce83971c1900e6680839119f900c600680230fb2010c01080010a6e1a7434b816d0d6a1adc28c869100f21ac40058035004e33cc67c86f706ce23fa013c6b3072e38746ea8df50d9e0d9c55c400b8ab6002a011c021001a009c8328043000214dc34886970d3a01e435b86b5061a0c6c0b6812502620a8c3ac818d007a003c0f680230a323bcc2a2855b00aa0b9401c8ce519d2036468a4027800212c424f8031004e0f9c0cb83e4804f009c0108001008214dc0c780a9001a00c40138021000201043ac80f70a6e063c0f6831f096205b401185831de6142c2ad80550196023400e80490072344408e8cf280730e5c70e811d1ba900c601380210002112487786290a4a15743514023800212c424f802302b20f9c30f83ec804f00840068001093e12b4013871f1dd2010a013c30d093e0c6c2568657089e1a741514023863e0c3404d40218046003428d8d09073a00847164023801a0e6c1d18395004633f2006c00d01a600e402c806300be005435b86b502da00c429b85190aea009a01cc0d3001a)) (q (ReplayFast.packedGroup 6 0x19c37389130016122c019405b86ba1b6202cc13d024e11ca019c38b125900be19a81ff02a9008619a812e8027004c019802f004101463e58726806700bc3778032805f03f4246847900a204ec092817700b6004c0a6816308f2135407e802f00a2123400980f7027604940bb841509de1fbc7bd81390a22142c10e807510b623ac1ae86770daa01642f7407588f200bc20a84ef0fe21ccc009811d06ba19dc06382d5060e05e421b8697083601d20bcc8630e4e23920bbc02f002624a4491890f10e6218448d84d5081e13bc3f787f11ef61ccc10e872711de031c4714167821214ba0a6c90f0dde23d207bc0130dd203da07ec0fd081a004c204890e81fb12340a6847900a2135c27787f10e6603f448f885d0e4e237c47c86ed019a24aa07ec479091a053426b84ef0fde3dec00985110a16058c10e81670bde173c07e416788f212340a684d709de1fbc7bd87f10e66058c10e816700b20e2c42b405985e219dc23c84ef0fe21ccc3f78f7b091a016444781252175016639380590716237202cc2f1018e04047b9805882cf123442a88eb0e4e236c47386ed019a23c20b1c01310e61bbc437414d897e12e442d407586d601267a2839507463a52009c14d0026123403a401380a2004c42b838b10b9004e028814d0026019c195804914fe00bc26b840909de1fc4399838b122a247c0ce8727116e118c46f404994fe00bc4848907120a135420284ef0fe21ccc0aa87270092118c46e414d80a20534495838b12210536376806680a3122c02840ff8f8a1fca067c35f019d019e47a800b11ea122c03340fd891e22f206cc7ef1ef6087203cc055091d01661c588f480ab3ebc2774039891e0edc05c84050f9900be25f84bb10b1006e32b848d03b900661a085bb0d8900561a0884880271064268802e801f00e403c801b002a003c00c805511c20cfc231865d10be0f8c45c8921098a19ac47d819d0fae004a02ac0590072036432789210916249c20f84790c6e09dc02a885f01fa03fc09bc7270fae110206cc039026e248424680d8826f00e442f833100aa09dc07e80ff02a61cd43e988fb002700e403c805506da0dac486801308f2122c493841f087e0dcc48c85b90832245a01cc039112d017602e89f91d2100e603c81370b0223ec499836b007204e4013890c826f24cc47d807900aa0dac2c08367010e0be401c8131121a017476c413384a204b60ed811981720aba03cc07910bd04362038f6c81ff0dac1b784c9098a2464490848d1f4d01e6086893111f61b9449a86eb1266046407e8651067e01e421b88ec81fb006c007836b06de03fc32784cf0f5901e647d89310dd624cc08c807900360054007836b00321974340892109a219ac20d8827121901e6498801b002a003c1b5801906ce0b7c44b88e1010e03f434084d1121a01e4335841114f1046649888fb0dca24d43758933023204b4476889705be2384328833f015a1a04152849909a205f420b412d91f624c437589330dca24d408c83630a22142c33b8fd3206a18fc43887210d02134c2f7892111c21c9c39888971ef611dc85d411991f60154438834b023223b433b8687206a18fc76d8721124e1a04269892108ce2384090c15d21021c9a08cc87100aa006c00a82ab02423b5408c812500a104860808109124e19d4286410d85f2225a067c5e504990336268868080ab0164074836b024a04e409d885f10e2122c2468927121a248407788e100aa033447681091dc60e5c73a40cd84d2031c35e80c98ca2026e19f82a280ab23ec288850b0a06145402a89330dd60d9c170809b112d031e134835d0b21026e1b5806f8b02009a02ac651067e0a94151826911da225c10e817d0e7e22e4399819d00aa1a0202ec3a314150166005890c80ab134448c405385ea05f4152404990ae241404c88ac8073002c376890c806b0d742764033801623d2018c73b018900be1b6836b218900960e581908043243c005c0210026002c1b58121025a23ec23f848111f200c447b4013804a002c1c9836b0016004c09b80208027004c1b383991e2d004e1b5839902f1002e1b5802500aa002c2c0836b004a004c7a18053005e185c47e402f86d60084005802500aa073401a836700a5004e1b580250016008402a81cd006a072c04d8053072200bc1b381c51e1a00cc47e801304a605dc3ab875b0ea63f148588f5f0d163d8415982e68027004c024402f872200940178f5b0042002c1b58055038a3c342ac805d039a00d402985f70c32053401c402f804a0084005836b00aa07141c88f0d0396026c029802f0093031c76740359e620e4479c402f83f6004a012c0d30041002e0078015006a012403785030322142c17b8059072200041b580c9001600bc81d8f0c8017140c037804900160092064c00f006a012403785030322142c17b80590722160c2fb818f03da017408680c91e72002c79e40c980920d9c44340598a06003c0c8818f0a16160c23185f703da09dc000801506d6383c798903b1e160174086889f07563d3c15986191ea61a2c58f404980420dac0698052806b0dac02480351e4a0e5478c403580920dac06480530a06142c2c1802106d6033c01a841904323ae478c80591e4d0326281850b0092008406480cf006a22fa064c36b00a73c841c88f1880930084285850306d6014c0378583006a) (ReplayFast.packedGroup 6 0x3f2a299c34b0a6514861a58349141d04163138595020a14822a5c4c30c72178a29bc6e90dda316229ac1d10aca067c3444533868e28b2295c6df0dda3172293cc5b0dce332a292c595074d088e39f87410dfa1e2c111451f89ca147a290c7790d7d147e2eb80b9091e3ee4144451d89b2101428dc3b70a33123c05c85d90f990ebe17b83ae8a2f10a407b451582fa3e0206ac08701a914462748423099e1ac43618fa50cb20c1418582d922021b62285c087027d0e061a0807d070214ec29f86c48a0b013c16b4503881213ba27dc4790d4905ce350857b02e603da27bc6770c7e128c27990350b9e17842ee81290f6603da279c271119d13b624582fd015a194417b8129096719e435142358d621a04056833f0ca2126c24c85b30b4e08ac038830f0c6a1b4c2f0812882b3123417b801b08a6195c2a186a30d4e01c414185810bba08d40ac44b1870e121c0b685b30b4e12b633c866f01ed129e2ca8386874b09441d2449f868e0e9224ec5dd055d08f62eb83550479125e2f0803688930ad4147409b85d6026a20bc1db0ee104be097801d06fe11321eec6230c86058a1c2c33f0ca210da0c0c1810afa075a09ac34d0d56076c1948134813709a404d436d83c6058c1ef863c86c70d6c854430d95ee1b9c575409f8af205f47bb83dd013e079c32380f685d316ec311416d82da1122159c16d056500ae0b6802a829305b40a442d982da0db2154c16d082d09660b682a8839305b40e441cd82da0732122c16d048907e60b681f8807705b401d403382da00ca120c16d04b106fe0b681be837b05b40de41bb82da06ea0dbc16d036d06b60b681ac835f05b40d741a782da069a0cbc16d032d06360b6818c80e305b4038410582da04120bbc16d02ed058e0b68162829b05b40a6413982da04e2097c16d025d04a60b68128824f05b4093411d82da047207bc16d01ed00760b6801c831f09040c741718bb204b20b6c2d902d905be1b1836882db22144278895070a1bbc44c816d06ba05ba0b6c2e9061a21d40b8887904a20cac432834b092e1cfc7bd87330f4a3dd41b480e905ba05b224bc171091e21e2174c885113a1bb444a416d82da0ba20ffc2f703fd05be33b816e87570c9c1d54385870a22521d3c099074e0672235c0e9089d06e60c081b888cf3b7c85086d2838b18942c58626831306240e2445d8ce209c416a4441898a03bc2204449899e193c1c385b30b4e1b1c34f83070aea3bf407b4447898e0edc24b44458a6614c436141498292047418e41ab8e3e0fa20abc0e902ad00ae1ad81e3048e06ac3588341005604740a4875c80570d04358835b03c60c747e5802a88570bdc0644417891a173c17886770bba17840df86a285670acc0e6c64f03990ff619383fc835b0bac0d6424180020902007c405001d039e1d080e6878b094c1e240d785e2035a161c4cf0585031e17580c683330c440cc40258a6e009211ac5b10469104619a878c840b0cbc1024203866a080a035c34f00d501b63d4806c87fb0d1c38d41ad86b606b21fdc4df0e8d0fde0a2870687e70c3c4df43e58a6217120cbc2eb032d02ee24680ba87bb14c4259431f85e21f3a0ccc31f03310db627482450dad05ce138863482df05cc0b7836c861b0d0418643d981520fea1e7c6b110310ee61af832287570d2c12e821c87530b7c1328850861b16ec4ad417182de05c418643a585be04aa0b6c17302da155a1c2c6e711410dd630d824a86df0cac2648152861b0d7c186436d85e20b4a1b5c41f026d04662e8811886c7050c3d287a701661ccc0fa8a90863709441b443158e620672186c5e504910b9e39f848e85cb1ce443e42e184ca076c2b442d985f2021c46942d18cc60b02167c2650e59045e080870c81af045c06b42c38c9e168209ac6fd02690aee27487bc856719cc3368129070d0ac616f8868855f169c15786d9093212947d283090b250abe18283111f4a12742c942a9831a3f4a152c2df10a50a262038e64810b02140bf81ce850b09340bc8246808f011c07383a48507006c3ec845285031aa4261879684fb30243768c2684e70dd4398426183d62af212dc4c106e60f62122c6830cfe03da015c1e31f52091c7ca802b0429090e55d848e826f131407781368483083c108832284571b1c24c84a10dae3e5c0384213842608ac55a86e9156d08ae37786ed15c1084e15d8adc83ff0cfc328870e83f30d0421a86af1f4a16bc07b41dd8ab63dba0e6c603070e0c1c1828fe30daa178409441cb8cee3f520e4c10f022600ca0e3c4db0a0a13ba005c00b0511071600583dc8387002c16141bf801619020dec00b0ff506ee0058828836f002c36441ad801606b20d7c00b0489069e00586528337002c158419980160aa20cbc00b0771063600582428117002c0454071801601c2082c00b020905e6005827c809f002c027417780163d8a0b1c00b035d053600581c88273002c0e1412f80163eaa094c00b0cb5049e00585a8823b002c7a040fd8016404a07bc00b0a310076005801c806f13a433a86d2804b00dc012406380c604a40438fff05aa06c203ac00b11a613da032c6f50f4d00ee005835b03c609a4770826b02960c7401d801d00ca1dd2033c31706120a7a019c00b0146240a015c00b0a7a09f2008c00b00560042009c62d0fc9003e204840d18dd002e0078013001e))) (q (q (ReplayFast.packedGroup 6 0x137486143d389820edc20183d28dff179403b8673053100c60a1887d083e00c2296c40709ca1d1a105c1db04150fde1ad819f05de04e43f242d18c7204da133c403048505ee018872682d7099416840b7876e02c620183f6812f1aa40a280650b3a09440ed832d06921cfc3a2876510621bf403687130e2a05ac13380b70162025c29686ff0ea205ea2b6c0990ada0672032c34905be0994032831a8407132404c8203025504d612882df04ca04d23f3c48f05be1e3a3dfc2730339166e264859b0f7d1f8e12883aa8f9f09440b847cd899226d21e7c1e306b60f3a073c0e713dd1efe04c819d0e6e1f14086452f88fa14ba153c33d02fa3e4421c8629062e0a9a3dec57b01ed1ee64d386ef13851a2662186ef193516a62d486888f6710245e747af89fe178412c47ad8dce196a3d4c46309251e565b983a7161d1d6e24e801500321abc1ea84990eb51c2e38583a88f1f3df418dc32906920c6a3c6c9af0dd226c23bccfb5147d14de29b8c5a8e0f173c01a8707018d1116588819d134901e62028078831b12742f290b9031a12642d984450c41153e2c082ef0c4a189c0e285b302721a84321804f03a1124e19f8651015a0bac13485b30b4e124c09c854e8eef04e435047758a56316a3b9ca19128e0dac51c47719426095c4f9475d84aa25c23adc6430da60f6e2f080f6828317940a085cf07b51d6610e8b08830f061c0d7422b867a1acc32880ad0d5e16bc115464b8d660d7c13581e3067a033c76980bd0292047445781c286f707a4325409b8ca2026a190c5b30b4e04e20cbc6a505aa0b4c2c0857506f500ee0cb832100751d4e1a3834b14511a263448c488a23133c88185108e9f1d3c58e86ed16a51d3e37386df163510a621488ce8d971b2c58e86ef16a11b2e37386e3163119fe0c586ed13c5192e1ad90168b831b8c60645b1817a02fc00e457d8afa1b9c3778a6e8afb28fc3718a42837315f437386ed14e1062e4d886df136500ee175803a81170d7c27490a70bce0b6436b867f0bd21ac40f18341011615740dc87e681170d041af81e304d616c42508007063a16540528f770d96022c0c5864b035d16c61af81e30b8241fc7bb80a5031616c2349c6931365051e2cd81468e9b101483d4749823a18523a3c25303b60d541db85d720a51cb60ce840f0f95082e19b859d0d52067404c87310e6e13f4059876704151cae20287ca8073136c01c4729881231c238dc7310e4d1c46207860c871f1efc1c7470f86ae1aac45442ff9ef605141db846d08e61074080879b05fe0572143c5b7050d1c1e2b1837a8e07032c46246fb881e104c64546418c8211b2338ca03033a253a2d4c6ef0b510df6243837c813f0bd404f44478d52111a0c7c53d031d15ce1ad85728c2317fc7f544f3864e18421b6c46306d9056e33884f281cb078c072413d85be056a036c32900d9018e09e806280770cf401d46f798e6105465446cf86920d2c50946c9880a102461946bd881a26ba35dc40d080a311a34ec5ef05ea1a8234dc3a713c11a6660686df18151a4e0ce8b1c8d232dd40638b628d1b29ec4cb468b8d162e1233cc83d0cf11a2e36f8b868d131ba46234683987a1b7c61f467d98aa1b7c629467986ae1764368866108d919ae5c386e3170519a64d786e31365199e3718c548ccb04747c842e5866a050c13282e48cb7311c3718c4a8bdf0bf432a80f68a7321ac0aa427184e203da034c74b00d10dde1bb85ee82371f6408d8216836706cc76f855f0c410a9e29c82a686ef079c1bb4659820211e40e34653893241722e1cda10b8510c621881d480cf019c7c845c38b8617ba320c75f08dd18ee10d86150b8d18ae25686a288971b1422586a2801b126c24c800c8c331a9430c86a68c53205410c46198a8212b230ac21b0a7a0852309c2730e4d184619983311361183625f848100a1182e62486df189518265e686df1795181e24b849d01ed18162408c8c80e70edc05c80728bff17fc37786e70dda334a300c19b214d17fe2ff86df0dc631922ffcc670dd231a22fdc57501ed17e631286230aea05da2e0c4e90b5e17040cd82451fc117d632a857b0d4d17ce0f380f68be31574056402d805a1a9a2f5ca3914321c9c4a345e3897a12fc4d84083890e108c27480828bb712fc25c89a88ba731545e687271365172e61a89a50e4e2efa2e4c5bb070d0b3e16f82ce8b8b2f5c4de80ef18f5170e0f3821a87731acc0f183b88247048c35245b18336022a2d4c6ed194d168e24d90828b43170c2d880f68b270d341ab8a94889719bc2ae437d884606fc256837d08951646179817d00fe435a2bbc1150aed0f3e13783ce8b0f12f425d8caa8b07108c26680ba8afb290c36f8a40858b17941624577822200720c6c18d00ed15ce0cf82ed0fc915c61c387210b5a04e22b7c3410c0515ae28f8a3a86db0d042dd80190d5e190c1b642af8bca0abc85c849900ee19cc336856902521eca1eac6af00e103fe25d848106e613bc07f83d48ad301c4563456786560c9c4c744358d5e07e421a81af0ce62b1a2aec5c10b5e03da144c2890dde1b9c664428998b21b8c62e421f8bae0a220a0c1410bca0d7c2c0821f0daa19b40bb45358b020be441686a70a6a1a922acc5650d11155e0bb86208aab0cc40aa425d84ba123a1e9c37307a5154631b84428a9f1604350454d8d6a) (ReplayFast.packedGroup 6 0x66e244860705b2091432488d8830b021c404411783b6094408b823502ff05e44c8411783b6094413b8179022e25320bcc329025615b40ba8084822f1f9c4cf41078f1e123a07cc065133d02167c08880802f005c0158c4519421bac651402b802e294c00b8c45194216fc00b802b085627045cb856f07aa32443098bdc8057005c6508c45165e095c19489c100562e5c1af815b21aa305c64c83ab043a2f7439f868105961ccc24c84b7214e054c0d780e9030a2b22015c3c5165d005e01586cd002e1842029c6ab083e1e6434a40178056014c51e8107156626b462f8179010a301c17c8017178e175407c40f39082211c3998745022e03ca0bcc9ad18be166c58b410780a628f462f851f170103e62b78c4f09ce0d64132872701de22d419887310e6a315c7bd883d0efe03e438686d10c6e1122079c72708aa313c07487b680a700ac02980f281f30d0407c40f38dca2b6a029c02b02fe041c04286e514ce276461382f9002e05e45f940178ca216440798053002e00ea083c087069a219c355846905f21b945a48a6713b2026427384c915221cc47bd870d02be04040578107184e0424660848b027e03a40c38bf30d02126c24c846e830f132404c8a910e6a1dfc38482df04ca0a2c0f7812a82ff00ac3728a67176213942ec83b70486100c3c241798ade32d41a088b5054a330431b80f8813f0bdc043809e81cb0b7c1464085833e09e407282ed0109027e04f81c082330bc433b88a7010e1cbc0cf8279039e15cc1b180bd030e007207cc48b01f1021605f80bd010a007207cc4b3089503ce0f1854c81d702e410f40ab8b9e0464533408b8df20fba01dc0f301f20072015c867005600ec6308a3d18be318c4d686a90592165c19c83b70a3e101c2728b810116301c1a890d518ae0874084873f15de1f0c418879701d23c44307841f06e218dc6278095891a1142045cc5f18c2165c003859b162e1acc7708bc70ff2313c026c5cf0cee0bc424681a70d4500ee0158867076a1324045804d199e299c666834b0d520edc2728095176200ec61390d519820874084873f15de1ccc3cb80e90f9a107c0478cb5063a02ac5f983af01821802055c461056100ee533834b199a173c33b82f1007617a42f388a717e602ac080812515de1a8c07781bf1969025627283b7199a1aa41a5832b0992123c39f87330f2e1f3420e8095184e0a9c66084e9018719d4245846c812b123c39f883109ca0edc1ae824f0b9e19dc1788cc10ba2107c1218cb5079a123439e404d91120ed428f880f0c22078c28f86b306be030c375824f1852330c10e873f0e661f341b7808f012a024c074831d009a2fd47c8907f075e3e1c0cd85c70a0e0fca026c21d0e821e2c084834b05be0994075804d0579030e01d80c30dd62fd2061c4e505e219dc453834b0dd6173c2f485e701560404092815d0d461cfc0df8733103902ae33b835f03c6117416a81af060e09bc3a4408b8992173416d87f30be20d7c0458b4914ce33340ce834b0d520edc27287311ef61e6c127815d19820874232827d0cee0012045c59b111500ae0158a3d18be318c4d6851f0b362e0458b81bd0682301c30183d521aa313c5e388b518ad00ae0458179199e29ac45584e50a3e166c5da8b4d005630ac0558bf70ca20bdc357856f015a32e42d78635198a122c31540ab86821abc2b78cb90c6a1c9c1528cc50e6218dc2458f7b0d8e1b140ae849b093216bc08084ad08e100ae1a081e30056030c05f80bd015608541e7801d02fe2b7a0bcc51102f2299c2b783d5196a2fcc39387311ef6123c5d881bd21aa309c45a8cc082f31444195827f0ade29641ea8a210e4e1ccc3d3842b07aa28845088179069209543fa8a2e87ab0d04056822b0ca20bdc2d7830f05460f5409886a284ff144413f842b86be10d424c90a70dae179c1ea427f8ade13240bc827f09d2093c33a848b061e147c2728ba105fe1cc41b7872701d210ac5af427f8ade147c5d48b711742087445a873f16be1ccc11582f706de0c3c07480c882f31abc1a0863f0cee173c17884990a1e07e47d281790ab609fa2a6c5910cc914462a68b4914ce06743988f7b091e2ec486a815b103d122624484230a21200656d87ff85da041a2a6c8010a9a43543ff48018b3628023ffc59b0c9b19345a047fb835e429a326c38b164915362cd851f15e5022e4a689d913ba147c4c0835f0c9a022c4e881bd133e08ac21a8991093242bc15841bd83c60d041af802b018602fc05586151f2a15340d781bd1fa519364a689d90a3e26044b782570c9a43544e8464d82b6267c1af894d0756264434080ad05ee0b2c24c90a712ba042c0d7808703a5056e31f86770b9e0bc425184990bd2179c0ad80f70c9a229436147f9867218e439388390c1d1e7e3cf8bf6854f3334354832b09c20874084873f15de1ccc07487cd011e2b6c1538bf30756099416f82228fe733443758cce8be317c45a483a7176117c63758b4b00422eca179c48b05fa194417b84b30be1019e0be82f300cd1fa612a8a928fcb042c34f46c189123b1231ac21d116a1cfc5fb87330ca20dbc074805315bd157624d85af0aba1b041ea86348faf0cac1d582df0fb629623ceca6b18562d343a8c8b103391d1e58b80991359110641587d708811c561b98f4884b71e743e2825a882f176405c84168e27)) (q (ReplayFast.packedGroup 6 0xeac615420583361e420ffc19b078a07fa100c2f1060215c20e6c4d10b5a3dc436183710aa1066e0e690d5039a0d2c00b84d104ae11a410382670d02066c1278209060a0da430187a70fbe08920fac77d0e66054c0a8828b051e124410081f50409097e05c85d705263ff481841cd802e134423482070d02005c0e6825b0411073612b834b002e0da43d2825b0399081e1c2801704b60d2c00b825f05ba081c08086770c7e066c39084d3044a057439f87330e4e099e1e28980840f0b741ae84d10cee081a12fc35d0696005c268825708d20da43d28f7b0cee18fc26982f102ba0404103c7b1040d096e1af830104b606dc183825f035e098407b425f8c863f8a12dc5070bd215a2104c3c5107d07367bd8209043a0732112c3c5174108261e28ba8840f0d7433b843708ba173c2828fa483ff1b945da41cd878a2dc20cdc3c516bd061e1e0801681931b945a640b78dca29aa042c25504a22d22029c0310682005c2dd856f0eb6005400c849b093212dc31b8085016e061c14b819b14b20a5c0a180ef1422138c2ec8053091628bc1d486790ef5014e27183b70d560c9c06482650752014c3bd878118fa02cc3e281d91ef20f4a064c3b71822307c1b980c88337050c1938c2b1972321c13282df01de0dcc147877b0f021e0c3e287a307a6110c04784950e45061e0a1874b14d629645238a5f0d5603bc1b983b70193107c3898760816f139406480b70e96061c5d08c75031b17641db8266830f0a94393827316e102de3558143016e1c9c3988f7b076e123c3898ba8816f2e8463a80b7195903265da8613197102163ad89811372277420183b7129a138c28c406f98560a9465c4031802e01bc018808501922c04276864c8193061c0c680870b020be440481a31442194405686a70d4204a431981310191063651082f70ca202b40ff85b3061e0c5c136812902c6151c1244187830e0abc0ce87311ef606340fe80af0336073444080ad03fe16cc101c30f03df0c5c1368284839b066c16e8187033a1cc47bd82af031a1c340808f810b0205d43c981cd09da07ba0e6c4e70d56067439b87670e623dec39d80990286073410e8beb06ce081c05641cd98360de460f419b830e06743988f7b055e0634386819b153e2a9c27688248337021c7c0858105f207340c18793015a13b41c4819a831b2fdc3ce84ed1989061e4c884ed02ff27440abc38b13710216018806f002e06340428a01161a0b7c1578b4d04ee05ac5a084b116721c9c3988f7b0e1a07345404085802e00c4042815705be28ba0abc9ed010e09dc7c0814f05f2160402e8a46810b005c037803102fe1aac13b82af031a132404c8a910e621cd47bd87d30e1a04040c382dd05be021444085810f26306c07781ef0a6a307c23c841f1552055a0c3c4c901322a443988f7b055e1eec0a2832704ee04ac0e68aa704ca061c10e841101d22b4c1618acc839b04040438f810b020be40a781cd03df122c30c85b50a02064a0e6c2f90337160402e8156831b00c400b818d05be267a0c6c27712ba021c7c0858105f2053c0cd417f864e0abc5a68c2b04ca0b7c4ee879d15be06746628f810e6a12c40ba877f197203bc14541579822042463e4031802e01bc1228493022e25740188be5160202643e687370f8a0f4c5e94031848a045c4ae84c910ce06340188b4d16721aac3938731076e1c4c3a58b4080630bc4122811712ba0634455835b15be1aac0ab89ed159a067427383670e62080c7bd81d90e1a07f408080af08ba091c12680310bbe03f4569857b063d055e08b895d13da063408b8adf0d560914455835b09ce04ac566841104c6097c0188ad2822f021c2c0910880df005c08b806f176a2bcc35581571302050c264809902fe2d7c05684ed0cba16545d48ba11716137c20f83b704b505fe5b88af313020ca413282df02fe12c45d0887d01de1cd43bf828b02ea3e04549417f96e20b7c1328bb51752198c1608a1082af03e42498b5e81f32bcc1228ba11302026443e87370f8a0f4c5c5406f802e073407c806f16020cfc17b84ed0c062d0459c8b25070611f41b981571502021c2c08367004d055e5868f31024a28040848ee280df005c0e680f900de0cac2648143022e07bc355834904a2076c04c817f05ee02b42ca82090ec61da4131870902ae03220bfc1db04a20d240bf406f92de09444c8833f05ee180c4dc838312ba021c03741ef969a2fdc4ee8525015905e61db871281f3073400b811701f22d34586896f02860b7c13286ab064e0d24500816b168212c459c87270e621ccc7bd80b30f4e07f4112836881f309dc0e68349002e045c12881db02f22774355886701f104d60a28135133d073600b811703de073413c8493160109e63df84931441073613c81cd140109fe1db86ab0992050c077841f0e261e5c39887d110821f2441586d107fe0f2c22d843e839b09140e64279869209440ed832b0ada080c0ba86ab1f022b7a0f7c94d002e045c0f7896e848b0bc41c383210e4107be3e789dc833701744dc411789ee045c579819b046a2d7a0cdc98116e2284416f826506520674398873515263dec3bf821d1752066c5d080ef051606f60ba8f80822f13dc08b8b0d12de28040de8235160106f60de8b41033607363098b38833712740cd41bd856222d433081cd1671045e27b8297022d) (ReplayFast.packedGroup 6 0x2720b0c3551d6504be266812e826b368427f8f9a81f30424356829281c3087408486ac816f0ccc31c84c3016e107c23e8f68816f18e418c40a781c20d0c19140759d4a0e7c46840538a1e0d9432f40418db21b5425184990d1e113a018c56101ed00ae55987e915b5005e00b807d002e00ac2318017005617dc01886ab03da1ae42e4836d0032005431b84b700ea164c0298b81178e26b46038c45189e30e40a1833104ca03bc27183b70bb2100c1b9804101720ffc37887c910961df43e186fd05c60a441e881df0a52167a03ac01700560db42e480310e960104271835900a62e045e389ad188a313c62b80b9016d014e00b802b0062138c1b6804100a62f745af818d17a5014e00b802b06da172402989c1172e184c6484041947a0104529406f81ee01d4446404180a62882018c01700621d6c01540318062318a015c01700fa00aa018c01700fa005c015846306da1d6c5fb80531949005e00b8041067e0f8c03780170082124c053835309da0cfc301803114a6324464c80f918d900c600b804100de124c053835309da0cfc3018031147a315c6278c3901f30424331852e814f301c0188c1680df010400b8235033d010600b804100de16e420c8585150101be0208b1700622cba020c01700822f1c03785b9083203cc0fa858516be2fdc0648171144101be5e3803117b901060378017091a05b433083870b2a2bb4159819f0c060c2418282450962219c07c8a3d188a315c603826500822e0429a8881014e17441fc404184ca0d64355832f03b61c3c1fd80410e7e08bc14940f98062294c64c82b1182d02de2ec827e80df005c03780f909a216e420c80f30d8618dc05b858515661aac09a816116e20a945d0416190ce01945534135929a04d44c040b781f2005c079841900de153c05b8ab281f30cbc00b80f902c2313c6228c0704ca26b443e80ef0e6a1dfc3e98ab30982160417c8f8102ea0a4431b86a7187211e42458373087e107c62b416181f201bc355832f00621d4c60b8c9105be09944e084c5046210440b740f981f2313c62289ad0e8e21f439b87c507a630e207cc01700623244529816101f2045c56441618062184c4e0406f802e058426885b90d8618dc0e781f513ba01bc63141f589a216e4361864307c60c14180849d00e2154c07b41cf802e058420c84f70a9e2b7a0b0c017033e0abc27b81cf189e28f46228b81180e0d5427280b9135a21f43988f7b0526058462b8101091619d412784970b460c3c18281511f49073e19780310ea6305c6488a53172e0b7c132814504a22704077848f03ea1cfa0cfcc63006232920c9c26f01ea109a0c3c7a7063503e600b80f9172d05462d385b3025212b421440f389a216e420c830107ba1b0a064c251152502de54987cf13d90216273851a806700cc0ff4017802e021462f40ab953e099455340a786b2042433188430d29010658b89ad0e8e050c3b14017810a2c5c02080cd002d01060428a3d015602145598085002e26b412d8c63178e0be404380a7180e02dc182830901e6053c18080c90326313c020848d0c9e1142079c309060a099404382f904b6318c1ac89ad03ae073c2bc81950192313c39083870cc216b41be8c570212121410e40c984ca139c1ac8727098a22d439880f318ae3dec245815d03fa02bc12685d10da2198415a87170d4502de00b82f909a206dc36381a3016d029e04382f909a2067c88488bb039e15fc0a78193014e0324130858b0b1e0fb2064c3f701ed02ae04280aa816f15e40e840ab878a2e02042c0b714ce02dc0428c270156333c0c38ca109a22d244ec80c9028a0d34355832905be09940b58cc109160c040a8836908222b6c65a82f90c9e0e1c35185ad095905463d287a701661ccc3938cb5058603a40a881f103e9021605b81871942134434080b714ce061c65080850156333c5f989d9040232d439387311ef607f438680af02022002055c0b7030e328412d8085816e061c6508b49176202146138a6709a2041c16f80c8810b02dc53380b716922ec404280ab02e2333a064c68117e502ae05b8bb1010a2d240ed80aa816f02dc06480b70412061c12d8b2e841302dc1048b0d15e602140c38b2f08d228040668b0106920972104c0b7030e2cbc064838514022bcc104820716710826580861312dd081603886a08337024435040b7840a066c05b4205802e096c00b84d10d02066c102894d04120a5c0a1819b04ae11a45108a2f04ca0b7c1b487a70e6607d439380e905862962104c687040b005c26886810336005c12b894d040a0a5c1038a5f14421f5c51742078602180c246864f070e0c1c1828fe30b5a01c407b86d50ab61a7a102c19b129a005c268825706ba284452f8a210692076c33b85cf05e208042e88a590e4e107c398876b047606541698307086e3e9431b809109f604da0ffc3e907d60dfc1de801c8337005c268868109ca1b9410281ff03360d2c00b846913ba2fdc1048c2b040e02bc0af873f0e661c9c11242098696051412b826505be0da43d3873303ea1c9c07482c31971081e5fb820913b908160cd801709a2081c3408204840f139c3da4205840a07fc0cd834b002e095c13d8267015e057c39f87330e4e1b94112820684cf1b9413d8257040e08261048225840232e2104c34b0e4e1cc456f8f7b08ee1ffa103ccc517ee)))) (q (q (q (ReplayFast.packedGroup 6 0x10144bd4225844a0a9a18ac40d06290dee62d810918150cfe589847b1629026e52d847b14c100ee17b833f0d6200ec04d410b835e042c29e83b10d4d0de63ac8b1483a715fc0e943718bca188a1b2c0cf00ee0c5c18481eb0c6201c2162cc4308f63102115c6e918a107be1b89088807709a4291803b02960dea05fc4a30932113a051c35f04550076359835f04d60cf4054801d063a0ee200ec33d03c602a405183610436185405f801c83d319f43768364817b30c41628c22814707a405e83bd0146023205fc0bf03dd0dc62b2847286df1a0c37686e71919062e33f86e703150d963738cbe83ab068c2bc81d485f724bc17d4363866a12fc0a9436183c60cf44574097812e0872194c3290dde1de2190c605197d015626d848f0812015218fc4ef050310342048c8884ff160435342098c4618942ba812682ab018c0aa827f04120a0418f832106c214543768ad686c30c8446683610dda2d121b0c1db0dda09444ea856d02ea3e0456b4321867e194423182350d8a165419086e7168d0c861d386e713ad0c7e031815504fe0824140831f0dda327218fc2350dce327a140ca3b188612ec26d80ff18b614ac0ac8c4d080a123c7bd87ef06c230da07fc33f0ca2118c32e86c5162a26ac626859501fe30da104c27f02aa018c24584ed04120c8414086e7037219fc3df874f0a2a008a140c3210916082427682fd21f206e40a28283031619f418f851500d200e41db851d091e1744634873f0bf21ccc1408703085e144a190c48b041213b419086ed0dce32aa190c48b041213b4305431f8a3a123c840869284ff0554031831f09b609fc06683630dda1b9c665848f1ef61fbc0ac832118fe2a242814363819a316c2958159189a033462d84bd09b6123c7bd87ef186e10241b0c48109dd0c8625e84b9196109fe0aa847505fa0c8420c82f70916008c2c0827f0d4d0d26218862486430bf424b8037024e177407b857b0832189a18fc15508ea0c7c51d86ed14c50c7e23a81b905fa19d424b80370bba03dc2bd869d13ce1bb44f842e386220c14422420985fa19d424b80370bba17bc07b857b0d3d0556031831f02aa0a2462c86ed198e033405686890b2a274c1d383d51685055610482e302aa17fc189c5a9006e174401c415584120b8c1aa848b05ee0bf4358833f0ca21a0405682f30e96022435384a1096e165401e83610d9614c407b81db0b1a0c8c13181550dce1a6c6544155828a311c63389af01321aac19a873902a90b8e17b857d06420ca2104c24d019a1acc33a84e9049e00dc187830506260824171832906921bb44ef82f70916022435286550ab63684247873f0e6626d47ba808f01d2084c14f818320220f842364349849a0334194824f06261acc33a84e9006e082417185d1060a31944d7833905ee122c04486a50c6e156c247873f0e6620c404e86bf011e00bc2e18b18805f123c39f8733005e04b2197c40918750ca63bc86ed14d90c7e377831f0a6e28ec066851f0d110c7e377831f06520cbc28f85a8865f0bdc37186ef0ca20bcc0448b1d0cb600844d9432985ee1de42be83218ca2022218fc6e90dde09340668675049e00dc3bc830505ee122c352855b078a2c6c05485c2862b10144e142e3897a12e465d42db897e12e44e542d9888a30ca160c2c104aa094450142c1947e094c4fb41cf881a28fa031c06316ae018c50384db06961bb437386ef16c62d945b082b303ea13dc5ad895516b22d5420282c116ba11ec0e742c18eb62b9c0fa8b59091619d427482ff062a25d211dc66302cd07b61a881cf8212071a031c1cf097a1aa417b86ed0dd21b7c5048b83170e056418c8b7d16fe07b411d834506a20b2c5b382690cee00d42e78707032e018c2ee858103a603f211dc41f08f6136c0a2815d038e1cfc1f8879683db040408480c716cd073e16081ed142a2e144c2834b097e073c11d81590a2a0b6c18c8707175a0c845ba41ed85ee118c16c81ed0cd50b663288681045602b43578499061e16bc2ae80710d42156c36942c1858219745c281cf02b208ea160c2c105b20b8c5c2834b039e08ec16d8319175a0c843488101063d0c86084831f838e10245c7431985ee125c0448037061b17742f742ed891643d2171c4db067e194436380ad09a216541768235061a0c6437382e3130d0c665be897916f603fc5bc42ed815a165419f86510d8e134417b82ed0dde07b457a898317320e14044819d0f2a22c45d542ed867e194436384d105ee2bac5c1897916f61b8c0ce8b870e620e140448f7b11950b8e57b8ba7173a2e4407fc099081e03fa044c48b01110b6e5d28481171d073e0e78b8485b3282450a86e7142e08d43778a12858312fc25c897c856b1b8c5c3426188320982153c96304ae260a14bcb850dd22e0a147cbc90dc62f32146c6e918150a2e20489a4849b17fc268824c84ff06142c2804f0c4909ee0ca8185154909e623d847f186909be3778b6884cf263c23d898c84c302a42de893d07b1073e37781ce849b1a042ff423b8dce1bb45dd422f84a240c2112c2510eb9082633d8487200107fe19482510b4907f623d87ca83db1bbc0f641f18e5606720f6c6e71771077e23d84ee839f1bb45db41ab8dce1bb45fe419f8dda2fe20c6c4190b7a16120b8c419015216f40d583d882df05141a886a9043a1cfc39986fd03e2) (ReplayFast.packedGroup 6 0x1b0c32181c90c6e085c20484bf09aa13bc3f88733136a023c1f583bb01ee15d4313421798f60dac5eb41698026044c02a86e7035605a40e4c47f08f631ea0b4c16909aa06d4204840518e506d625f84ef0fe21ccc7ba85c5036a2f8c0bc8b06836b18341d88b3e83570e2c4de41878b2a06a20bcc4bf0e59015602a8113091a05b4301830b06120c141c385a70b661654122864f15da133c00a86b10026115c0bc87eb094612ac21282410ab210ec2ba8185030e11fc1e881a91621061e31282490e062a320bcc24515da133c00a84d5134e269425d847f081e13bc14a894680ab044c0bc84d10b721b0c20c80f30b0a255c31b85db04f22abc20f8137177e018c02a877282f3176c26a82790d9213bc3f887330716172a0b9c38b134905a61b682e8829706ac304411380260e2c1b740ed843a04240a2832707560b7c1328222809f1ccc0c3402f883e0b42009c013046a0abc3ad81f5056613dc017804f01da044c23d814b00c62bf43df8bd88297052c22c8b0a8297052c60a87bf16d9052e10e83ab0e7e094439983bc822711ec22b8267133625ac3f1897c81db0d2c05d8405081203b45e78c6b116a303a076c2a7131626643f189688177247426a84ef038e1fbc3f881091ef61ccc2478b6b00c625dc5b6887d15d1013e48e8457009e11ec162833f13521efc5be404f8d920c5a017c01303ea0acc48e84f70eb60abc11a84d5005e013c05d814b09dd02ee22b847b07e2293c51589fd143a1244506404f8fe21fdc39987ab009e3dd41e780ef076a293a027c93f128225144a182df063500be00982b303ea08d448e84d50d9209e427787f10e6617aa009c04f08320f8c053802f0dda02ec178835d0552173c31f867707f217742518499094a05cc076811303920f9c1f581270596004c1f081b481db42ac22e865f024e14fc32940bb82f2029c1f180bb071626ea05dc0bb09aa0d2c16a8f7b0fde1d0c3b684ef069610245c78b29017209441fa90308177115c23f8a8902b211c2017c04f093a029c1f184d501760bc415485cf0c7e19dc1fc82790ba2177425181730c6e178c07184ef051610244358c3d16f22c44247802f0759038e3f787f11ef61ccc24782168177029c1f18419028a178c05d828b081221ac61e8b7916222ffc354835503b6123c39f87330dfa14e4132808f177e2ab417b80d9810e16041a480d48177178c06c8c3d0d5202ea06cc4d508fe015427780d916cd02ee0a285e3134a2de45888bff10d60d540ed848f0e7e07b437e827904ca05645df40a7883202ec130404f91d212540278fad008203b4376842f08a101062f2816900ee19b47d6814106be1acc246815907ba0d0c0f58685014e1bfc07180410a1503b60278fad01da1252027c49511d2013c154815907121bb41a584a108fe304c5ea845988b60ac21c4c14511d2135422b86c9062e11fc1e88c3d16f20edc354848f0e7e11643cb431789aa13bc3f78f7b043a300403c8b6685ab08740af80b916e90a563f787f11ef61ccc10e8388809f1254474845708ca0a54376834b085e2a240e384a102020bc41ae85cf0c7e19dc1fc804f08d10a56232849511d2135413c86c909de1fbc3f88f7b0e6603b4178835d0b9e18fc33b83f90bba128c0b9804f020205741aa8217832625e2027c2d708ba0b540278307062e0a5410b4465893e1bb447484d508ae2a2421784ef0fde3dec23244a189aa10bc27781c70fde04247bd848f16e9127e47484d504f21b2427787f10e660e2c16c40ed8d9203b224ac495093b0e2c51a44958dda05e2249ca190dda2892248c251093d122623d807887530ea438c821c890f1aa431c87a0890b30ec3748c3c88ef11dc6348b850e1e302a23bc6a90dbe2e1c4548c0c88e3304c5948bd50fc62e3a237c6730aa501e625d807888d31774251817288cb05e4247838b171d05e61c58a4a81db232426a827902f203b2228c45715120d2c0e381090716304a225c44b0dd20e2c61d444b871630f2224cbcb0dd22f220bccf7b08ae051446a821d0d5230040bc8c02888b199c6284443849a0a3a21bc5c1181105c620c85bd0b0a05c221acc510c1a2f22197c40d065d10c6628847b18b102ee2de8585017510be202872885d30d0423185bb05d2006435785850c4e142431e85750be502ee26680a90b7a05c47e484ab017510b620287b2885310b43ea44278b262e1c1a78c0c87a330cc23f8c42829710141e8412f891a1acc27484230576044408a814b025d0a0e2c1828281f30d4407c4033899a00ca118c33104610cd619a856c88231b343d6424389ca090a1ffc6fb0ded039619380e486c302941b043f98a0e1eba1fbc66f0851055613b815484470d3c11143f386821fb2090c4db02410fc64a5847b12910fbe26a84db14750fb62028a56845708ac629419380c61c9c5be410f821e064a1f1c4190bca01dc336820887c3053c7c043dd8bca123485c84a3093215a42bd91030c410f462048a44879f27d40ce8a1a879b123c5c1414b82960dfa1e5c48f16fd00864a389f7147e28dc0108a0886e3179415683710a6215a2160c2c10ee10d8e1b18b130e4e2be21b1c19d06c631040778bc0877b06745c943b5833a27f21d8c733033a1b9c64b439f928e1c9c51c43898d1a30021bfc4cd096a0ef409740fb81f60dfc04a437d96f62e0c04c8146854f)) (q (ReplayFast.packedGroup 6 0x115c04d825b0856056c0e6803d0d0202b432882cb05ee126408590a681370144007835f002603c423d816d0136173c33b82f10bce05cc01a9087059606b407e86a10d46047c36d4173833e2f220b6c0130652059c25f83510212071c0b9828082cf0144007835f0026264c08989af0d0219741c284991396268436b847b068e19840b3894e81c712fc0f8409b98121bb46164051801e026c25f801309aa038c377805104b6056c21586bb01f20a54277847f02da30042cd8b0882db087439f873305b103e651b859b13ed014607186e90dde003c04d84bf09aa115c20680f9009a314c53a805081f3038c3778013081a026c19486e9097e115c0b4837b06a2071c23f848481c7003c04d84bf04ee004c26a845701c6096c0ad842b02da07f407c847b0e4e22d4399874d183105b6215815b04b6193c1c3848d0b2a05b40e7866104362c3c0d48c188437135422b821d0562086a0e7c42b04b61f94563416d940606a452a40f9897e135422b8c1d03fa2cec3a88c9281e308ac3768cba81c7004c22586ed0716322204dc00f01361bbc00981130d7a251c12d815b134e265c25d83510212071c23f89a4813709dc0078013129e044c4d7825b02b603c41a587b9062a268425d810908b6071a007c16d0026038c37786e7001e2ee407c809a833711ec25f86e7116a042413781c7049a0ffa07cc6e700261bbc4f0865d0ade0e1c13786cb0b2a09441d38ca9040230bc1d5857c8137003c00980e30dce1bbc4f08bb909aa32f423d857d091e01e439f8ca90e660934393826e807b2f7c5de87511605003e07186ef02da004c01e85cf05e218fc33b83850d9e174424c872103360b6c31b80bb0136003c0e7806301f22e8a007c63f093219dc17885cf00fa07e400785630ab60b5c32c81ca839f073c07c821782662c0a0e7c133167503e623d836a8137115c52d809b06d6288a05dc6ef1306253c01c87b900fa08940968970807b05b400980bb099e081c2b7864f070e180c246803d060a368436c84a30fd503c64d0894f0562264a05dc0e30dde05b400984d508ae0b6c07881cf01760f5403e81fd01f22f7c2448be681f3135407c847b116a01e460c40f9983a324c1d582df04ca02e401c822d01f107f652d809b14aa288c2028050839f284c5b98063116a2e8a05dc6cf05b602ec06681cf091e1cfc39981fd177a2c0c5f3810904a204b423d83f5038d07f63938c1d0fc62cea0e7c32b0d9e28c452d82c114460b7c3ed40bb8d9e135422b81cd09aa073c23d807901762cc412883f50259073e59d87bf1925073616d809b14aa10143e5867081e31bbc26a89a11306272c4a7847b00f21ee403e80cd044a0eac4c940e381e21b8c071801302da2e1c2be81538a3e0f1432d807d0d9504964d984bf09aa11140fe85d281c703c40b6801309aa054c17886770e42176c0e780e300fa085c11a40e385e219dc39080e30bb618fc24c83850b9e1aec0e681f90ac6156c16b81250395073626a82170f960d8a071c5db09aa1af44d480e303bd054e078816d0026073425f8457046e133c103856f0c9e0e1c301848d004200f418283251b421b64251844f01d2054c39887371ef61f141bc83c506f908de25f8457039e08dc23d821716fa147c03e82c4846f12fc26a8235881a038c277421788ae11ec19f83c516f9073e26a81cf147211ec27787f10e6617ac06683d5004107364bc80f102da004c4a3851f078a1ee403e89648273319c35584bf0286135422b84450862107c393812106d603bc39887350e66040431b879b0fa61fc421f84ef08020f0c20884d1060207343638139060e2a2a078c013046a319c0788c09170626bc0b68a3f0a3a123c208873f0402085c221423580262e0c4d7816d09aa115c51f821b091d03c600989af02862e0c0b684d508ae0d3c51f821d02121cfc3a087050436319c355866301e2314432e856f179222a458c421b9ef61fbc39f8733097e086c35d8c4709de0674218856f1631086e10380cd18a21c9c5e442178e661c9c222419b83361b0a0e4c263079205820d5c52d128d03ae0758fb902c1064611b82c682db004c0b681910dde06ac23f8c88835706440098113065205b43778bb7091e3dec3f784bf09aa0c7a0c8c013089505b600983290dd21bb45c1848f1ef61fbc0c8847f02d9064600981130dda12fc26a832f09dd05ce00986ed089505b637486ed187505a60b486ef051905a613e8c2c82271e3437786ed13bd020609386230c4e01562ee87bc8027004c0898055010205a437384630f5211d41c582d917fe1cc47bd821d146905a6056859508c611d41c58b2b035231ca040c0810dce05ca040c11300aa1ea432e8475123a004c26a89cf138e268c23d89bd081e13bc3f78f7b043a254a02ac1130102180c1848305070e193c57684cf00aa1b9c0098457091a09140b681690c36187c3f58793084a0be42ac8249032211fc56241918e062a620b4c0130102044c2678aed070e193c2d98603048a12340b6830b0b4e1ac422b87eb094612ac2128241087615d4312408180aa1b9c00981c902d2106420080130226015437381ab097e13540da84ef0d5e0d0400c85bb07021fc431b86430e66085c4da808f0432086c0f380f70aea188407e818503220204073802702760d9c02e41698026044c02a86e7035605a426885b90602) (ReplayFast.packedGroup 6 0x58c2fc80d9060a03447df40d981960a1203cc57503ba03dc14c830f0ea9013e202801304320dbc04785550e6e1ccc3e287f10faa0e4c2774003884600540f1874b080a122c001871f012a11342a086450c7a423424c8163060a00247cc8a7303dd010638e8454800708640688002804b18341b740198026008a00ac04100261d2c01286e70dda013c00a806317762ddc4c384b10032099416f8717174d005600980250dce003c0aa8041009e05c4245801505f23e042c080870d4a06ec3ec862101ce174463980391499005600781550082013c00980230916005435783f30936126407c404f804a1b9c00980410e96122c007815500f22a8c00980250dce01043a5800f02aa122c03c8a9900260104245874b004a003c0aa80790dce2a1c00980250dce01043a5800f02aa122c03c802309622aac4b0804f15a10096020848b001e055401280d9002a1abc24d84990c8206141f980f983ce12b423640d980821d2c245800f02aa01e454d800f02aa004c020874b004a122c03c84b1084e2a340098ab913ce1aac2ec80f8816712040bc4079830a0be47c085810d4a1a9c814800921ed0096020874b001e0554009814b016613cc0c590f90372050c007815502e22324009860b02961a64132868b084e101401c8079091e14742e8873f0e8a31a439987c30d520dbc2aa83030726023c1d0822704663c442ca86210432160401289b71cfd02ce00980410e961a2c00781550296109c3a7818b028606e423b82e68083003c02084190026006c2dc8585014e1b9c56c40a7801e2ac2020c00f0026006c0aa80410dce2ebc5f88c9f14ca275c0598b470ade0ba40538cb2816709440ed8335037a2b62053c4010c1a3202020c013001e31745bf8c430a3a28ea00dc52b0a4d004e009800f21aa0abc1f184d70282006c3768b45193a31fc0208a8502f22752020c2af0081006e0078c5b18862c542ce81a91355004e00781550026018c053875b03ea006c57f8bdb131e1efc50f40a7801e05540098063092602cc1aa80370ba2036437680b9091e00e43a18be10eda029c1178b0481b300dc04188d70ba21a1c33a84e90916018c26d8bcb131200ec2478bc10e7e1064399809d011e2a6c17c80d881672f143768bee8027003c0aa80130eb607d415984f7123a006c05985670a42135c081810b023e1cc439b8f7b0f8a123c5ca8af116de2e7c0718099054a10cc3ea411f8e4e155459b8099191d042e4bf896d133a094412e41038a4228b45288a0f13fe0e944a540b382aa28ec4d583cb013742041b1401b892e093c187830507ee054413a86068027004c376801b09d219d434380370ba2020c04d80a70166040c5ba8985174a099416f823102ea3e0454b41038206123c39f87330e4e04cc59e4103826625ca059ca3314ba281450a8951009f0b7c027872681371bb446b848b0166136c04d898517362e9417f871a816729741f6895109ae1834525409b891e00e439f89c50fbe325200dc0130dda13cc0078a63175a148400d8c9d014e2d14128848f025a3dec2e887a50b9e0c6c16f8c228037136c0a286ed001e123c03c80390e7e3dec2e887a50b9e308c63f83a104ca0b7c1b48ad7044e0be40438cf70df9004e279800f00261a1c01b824f0ba20d14041801b014e026c05989b1170a184c62940b3828a1aa407c897916ce2df40c98aeb04ca03bc31c87310e6a1cec059877f10760a440fb854a81f3051405c848f0e7e1d0c399876d01f2076c37a823f04ca09ea07cc9650e4e2c4a04dc4f3141229044fb8a27128e0e7c35482e08037003c00980370106174426b867509d2122c2f1801b0076269c5bd8613188100ee01c82ff12f21cc40c9401b89ae28e44a38a37080a183451a40138bc628ec62d89ab07de2dfc0a283550d52004c62180a7162a0f2c39f87330dea1c9c1328c4d05523012009cb7f0796101403c80390e7e17443e18c3707263c442ca86210b022ac2007c01b001e004c26a85ff01361bbc37189b3097e03e42218bcd0cb6197401d8413088a10dc23d84ef0fde3dec10e8a4281f3006c00985ff01f215bc04d86ef0dc626cc25f857d0206080461f843708fe10540f6410380361bbc37180130d9626cc2cd865a81f3006c04d86ef0dc6004c13b840d0249026e00d80130bfe003c04d80f900761974009801b007a15f408186e7069632f40cd8c2e8207115c6338431088a10dc1ac823a81f309bc5e4409b8026006c01e85ff0136193c246857d01f2080408186e7185e0ac43308ae305f21c82081c5ff099e12fc6338c3b086e0d6423f821d0212198c39f81030e661074235845481f3004c00d809b0bfe15bc1c385950d9600f407c86e7035232a207cc0130036026c2ff856f070e1654365803d0352196a04dc013003600f400784d50afa026c373834b197a04840cd8727020230bc3988f7b02be02bc3ff8ae2813717fc633844506b222d421b82f10271014621a8c3a807b278437389ae8037026c01e86ef00a2003c009801b0892262412d842b1782166c57c409b807a1bbc2ed800f0026135422b809b04b610ac0ad86bb021603e414a84ef067e166c162410b8bb613544a389a9052a077a04dc6ef089500f6028800f0026059c04d804d003605cc511825b085600f200dc35f0036114c16580c10a861fea04dc16700a2003c1af801309aa))) (q (q (ReplayFast.packedGroup 6 0xc5594057800627b2028c0030fb9013e3f08a6a80830be413f403d828a0ccc35482650bda0a4a01cc07f007100ee00184c3083e11e42438c39078e02da01cc1a51011009633b8024804f191c2fd402586ba173c3838035059617742c082b701f900861778776803f1a9c35281d10906117c3af8549027d006e35286a70a8201c200cc6751fa1005601b85dd092e13a42bd85170185004e2e785dd07f20bc433b835d1f5a072c0cb857b04e1003e19386f28007000c009801500321bbc373800f003609bc12680ad05e600f4654859503521b2a00dc0130036003c00c86e70dde0054001803d0afa007c65e82c300a203a45dc82731ee9007e26d80251915006e00a848b0026006c267864f070e108c3f5401b80321bbc3738003001e32a426b803d080a32f43068c8a801f006437780150026000c00790d5006e05542e8801b00c6288c01c8bdf00fa085a00dc013002a006c01b824f060a06dc2ad86750916048c286401b8026005412783050c060064377800321aa1b3c01b85d10916009c08080bb0036048464980391745006e3018a5514b6101426b860d14910066001801b0026006414786690286005422182f30d96196c26b801e8037006400a80130006003c86a81551792093c1828603178612e450c84db006e174486a80630cea13a4245803b078a2f0403e8af88033000c00c8013004219a425f8277002a135c2be804100a2111402787270e661fc4206801a80a30c0432783870c060b0c07d8307060a0c2407a85b107ee0a12027c003003219a426b8277065e0142020c14300fa1b2c0208c6717060f3439f87330e1e1c9c21b8201088901060a982b4804300640018013004215bc22286690cb612ec13b840509ae1c9c39987f10037006c277402180060064334865b00261b2c2be90f9028a007e0ce87330fe21cdc3e2873b013212ec20284ef028e007c0d484a70889007e63386ab0189006e02886e31399006600a824f060a19d400980370916009c00c81b70ab6048a00cc0150026122c01381150222040412783050c060d1486a82770006003c00c811d0d76006c0108041003e31040908a36808328240908b7c803f122c013824f060a180c188867509d201cc26b8101091619d4274868704ee21b42f58a2714721cc439a826501de18343e3821f015e015c05a900108da023420e849b0aee03740fc801f0e0215141c74021947e0484628401b89ae1ee400d89788033122c0138101049e0c14301834521aa135c010801901360572013c67508e500663dc89790032259200dc94701d626ba00cc1ab135d00560098003001e0a2400c80150dde2fb40aa80ad019a028c4e985950d1206a45a14019801e000c1448013002a1bbc00c868904b62eac103801b13a500664e98019175610ac0ad8b430a6630840d4826505be1654095838703f608c4657401993a600645a1856f003729843098cae80331efc5304015801e000c1448013002a01f458a825b16fe316412985d7025a28ea00ac003001e316414480130d1226ac2b58b7f0856166c58a40138006003c308801321aa00540aa81730dde112200ac01500061844007801300321bbc3438169025e03c408982a50c6e022417c8212802b000c308800f0026435400c86ef0dda00545db40198032000c308800f0026435414b8329025e08ac30981128033000c308800f0026435414b801586260ca2009c5370dde1bb466340038026005401386e7000603cc1b68019003612c4276899517d210b45eb848109ae06d200dc0190026005400180f306da009c373800f17e2327c5a380ad030e275a00cc01500060db407980270dce004c00c84b10916038c4b080410036135c59f87111655010664b8c7309ae0096204860c803702640ce873715a22b143e283d2803309dc009801500060db401386e7001e2b6417c8f810b02045c043814f184a0b7c02e8c808007003c009801b004e1bb4373801509161d2c05e834709ae000c5fe82fd05ee0a0c0c581b90bea235c0b1836f064210240e384ef02021fbc3f88f7b0e66057c7ba80af01d2092c09f808700f607ba001c013001e006c2458019004e1b9c376800f002a004c00d874b017a0b7c1b78003001b0be47c08581010e1f6402e400380260054013800f00361d2c37686e71956062c053874f004a07a42118587017a0b7c132832704ee122c02781750e3e01040748003012a11342d5800d037d013e0098015004e003c00d874b0dda1b9c655818b014e1d3c0f1802503d2161c26b848b009d029e24581a92072165417c8f810b020f7c2ef8618804b009c009818b0dda1b9c655840509ae0092013c0150026003c01380d906da03cc05384b109da2f0c5e6898917822be426c80b3177d029e1068bc501fe310a013c01501b203cc01384b10916029c071c18505f23e042c081a3105a186409485010299029e4ab84d70d922abc3068aac804f005406c836d01e609dc009800f18ba08346218b1513561aac0718c05014e0d4c17c8f810b02021c202814f0f26313461b82e513d207cc01340e39356050c0798c4306da2c5404c86ab048a313443e87370e761f1407180c58852031206cc013001e1dd424580d90033106400c82f91f0216040e2861881b3004c0078775091600647c08581010e0dbc03cc7d901cd013e02785ab0b6e06ec03c869f0c8a) (ReplayFast.packedGroup 6 0x59a0cdc2cf04f905ae0cd810704aa05aa0cfc07704aa05a20cdc25304ae031202fc05f166a3a1202fc3a100bd065e41983a107463c920c8c017021500ee246803b029d062600b8212814b0cf419181c3031202940c8402d875e1954098802d0d45064e09686eb0255064618384f0831709b417b85fc830f059437080b282ff1bac28980c282f7123c0664129843a04a207ac0f90dc203d20bcc1790bc208220b9c66d02e505e620c808082e7191c165826d0d420c142c082fa815702a42de841907d1000e00180aa8057000c01540c98006032200bc003002d05be001886682db000c14d416b80062bca0b4c0031765059e0018ccc82cb000c65141638006276a0afc0031959056e001899e82af000c60841558006301a0a9c003185105460018c2a829f000c627414d800632da0a5c0031971051e0018b40827f000c63e41398006274209bc003193104be0018c56825b000c660412b8006330a094c0031989049e0018a46824b000c51e41238006299a090c0031889047e0018c38823b000c62f411580062f1a089c00317e504460018bf4821f000c5fb410b80062d2a083c003162d04160018b488207000c44940ff80062a4a07ec003150103ee0018adc81f3000c4d640f580062772079c003137103c6001899081df000c4e440ed80062b32075c0031591038e0018ada81c3000c55f40dd8006260206cc003175103360018bb0818b000c5c040c38006276205fc003196902f60018c268177000c53440b78006321205ac00318c502ce0018ca48163000c66840ad8006320a053c003190d026e001890a812b000c636407f80062e2a03ec003164901ee17a81c080f3078c3fe8f9480ef000c63040618d6a1adc07b404d860a40aa022c00319a227746158bf7059e32e201ec01f0073000c62b8003071630e2019c003003e005c6308c630dba000c00f89ad18ae317c0198003002e318426580388077107c31c80ef028611e401d84408073000c6318b81147a05c462283b7016230e2019c003003e318c51e8b8106aa005c6308bc7135a0cc40a18c57162e076c0198c0704ca0424331870f007a0fec3c481908067000c00f8c5f135a000c5e38017147a2e041aa82f1162e318426583310286123c105873f188a2acc41884190b02041200fc003002e00446618003002e0e2c64240118dd600360018017000200345fa8cc313b63334534801100060d2c00b8bf500a230a41328109043a1d043c582bd032a061456e401180060aa47d68cb70c262eca006c0030002219c00689d91982299c0018bf30066309c008801e8067000c270834b0d52042416780ed05622bbc65a8bb10cc203a4246835f158e1b5c0d380be802300440268003091a0d7433b82f11762123c39f87330c7e173c81a81cb013a144c25180910ab6023c074844d0b860864022830702ca0b4a00fc00317e60cb45a4801f184e09940b783aa803f000c5a4832d0d520bc433b835d003e2ec408c8ada803f0d2c05c848f04a2076c11c401180062fcc65a8639083e04dc23e8c82801b00340018beb07162f4a006c003001a05fa007c00302ad0036001800100220aa414d848d10ce0cb4354800d14be307c16f8265003e32641db8033168205045d48c7d091e100c39f8f7b04861bf43d28227001d00ce001859d013213f40198ad2803f000c1f18171175201945a0400d8006000400882a9091a1aa400f800d0072050403080ed07162e2a030c0030716304201cc003065a1aa401c826501da0eac158816f0cc201dc579403980062c342ce809909fa00cc553400d80060f041548a2f05be291c00689ec806718dc020401f80060aa42468867065a1aa401c801f182e099407683ab02de2e5c0a08b2e803f000c19686a907c605c400f803304ca03b41d5816f15e500ce0018032803f000c16e88810b02007a01cc00314a628bc1f18171142201945004011800600e40088cad00060e2c63a40118006219c00190510022297c5a0814100c1004631c80ef083e004403c84e50e4e1cec2234079800628bc26e870b088d004631c80108073000c01c8a5f193232b41f180618e4e09cc5d4403980061aa401c8a5919220f8c0b88ba1167203b40998421183500e600180ef0c72107c01c8a53075204dc60b8479002500e631c83e3083205c40088039010e0be47c085810b0a0d2403080d48073000c44082cf145e00ce5b88107161900460098479026d000600180170002004401c8bf51986276c6688ccd194632dc1a6841914d21c9c39880331ef63e0411480af01aa01842c24039800600043708bf713ba331465c841f0c7204dc23e8c868023000c00080170022276c6688003002e2fd40018017198632dc20f86ab0286137c0bd40118002000c26386a910ce1b845fb89dd198a32e41db807a8003000c00b807d0022330c6688ccd194629a404a803309d60002019c003002e2b72008c003002e1844001807d206e000c27588ab091a021c7c081850b02065403c80010dc21e7c6158bf7198a29ac13280e0800310647c08001091a043c45d803900660044093842506fd01e6001807918d901f6001848d002e01f403f8ccc812b000c5fa805102d630a203fc003002e0f0456e8003002e021c7c0858100f2321203ec0030dc233141c58c8680f71c4c38d404f8006013a039c0030c5d018e85282be80bb)) (q (ReplayFast.packedGroup 6 0x2c187804d0546165431b86bf106a20dc3e987c501da01f421e400b850e0c7419e846f001605dc27a4083850e0cf4188804d042a16ac30f829d040901ae30e80d3010100d62fb8013008100be74680071e6500960358154803f3a3c02c8f30803b053c03e81208027005c00e8077000604bc00280111f5a004c154802508f2053c0178114803b000c0088fad004a007a007c2e300690016047801702c603e400e800502b6003c06e80170105003e008800502b6003c0788221004b0bac012400f800a056c07c8277011e1a1c00f40058556001400786b9000603d2007c00f02710016002804081073eb407a405f89920674410805e806b02ac1ec846f0832063401a871e80f31b54237866d0aad01ae370815080cb3efc1828fa8808b1b84022406384d20cf418e81e306c241fc1ad818f042900c635386a500621892030c14b0dc2053a02fc0990b3a0f5a02ec04d1f5100c6316803080b70c44182807880b30e5c035404b872a01aa023c38d00d500de2728036807f429c02d403786ae105a015c35f0dfd002e030800a802b01ac02f8ef9032d000e86a80030106005400840198986132c07740158916011c33a81710096005401b824f00321a7c182831100b218f42db861b007e00aa029c40300d5000e001801100970be4176400381fe01743a5816d008e001401b804b0ba2000c02b80fd028a02e405f404785ee011a028c0c901f901268328048808f093c182830f006e0bf433a80470d42004424b830c808f156c49780f70bba004600280108057011c03540058bee062417c8004800f0e8c03540058bee005c3088005000e1bac02840058bee001c375812500a605541a8802b020e005c308816b018a001401b825f025d00162e880070dd600ac08380c503b605ac2fb812500a605541a8859900c6051435480170c2204d405c823d04be037c3b7812f0e8a19d40b082b90009014e02980070056018c37581070bee04940a286a9002e18441ae85cf023219dc2e8816b018a0d540ed80b901be08e40e440538bee0622015c5f7002e184400386eb00560314028d0d5007100ae11085f7000e1bac00b86110bae014c02886170056021c460809f02fa07042af81a508a602442d0814f00d6106c29d87150241014e00b803d006e19d427480890d82014a028c5f70bae08840c480871182027c0be81c10abe069404885a100d6106c2058f22800f17dc00b861100a20254003819f00ca03ea04ac09b0322005c04a80ba813717dc00b861100ee435404b819280cb005c0b480bb0bee02842c480a903b23e42028c5f7002e044405d81450c2201dc00f90d50d0e00dc1278089003205a40cf815300a2156c18286371b9e01941fe819102ea0dda04bc38b00d502561e28168811f005c07a407580ea01aa046c01700450126024806a8103039c035407f9e2601f61b9806b80d6047a036c5ab0bba188a035c06b002e007405b406b802e023417b806d02ae02dc03e8221004a01aa03ec07f0dc23eb4053406d811a005c05b806d027e0c64035406d824e05140468017016e1aa404d80810e7e1d143998765014601fc07085151f0201f40ba809700da07fc04a80af011e106406a40a3802e02dc03583e30282025403e819d01e502360708017016e01ac17c85810032007a040c21d024d01e6739804c805b0bdc016401d8dd60042003c3610d660d7c13585b103c6091c051801d067a192c0468081035206847d48079011e065400880fb000e1bac092400782de004416480070dd60482003c6a909ca00442cb8407076e001c08690bf0dd60ee43e090d502aa098c3c3812f06a2042423082c681030524052406b834e047a031c32d066e041a020c0170022012c07d80871f02060c2c080b700c6010407386571f05018e245838b0255012e00b8011009604ac0a9811100ee0144245806301f5019e0f180cb01a20dd4026824680c7099417c81851f021604020819502ea1a9431b866100c60392025c01700ee115c00f403585960202008c01105f2038a008c01103564354096838b0159004608e80c30096038c09180110226031c0da8035017a03340a18167065a1aa4289809d01d2023c033810503b605ec05c806a818f04740b3804b02460cb401a80bd068e0da40d687a48097038c0d5810106be031c0918011022600d405e811d068e021c0ea81d3059643540d78199025a2b1c124810903c2198402541018246030c008811302ce005c08e80cd00560944043810503a6027c19e817d038205ec0d285790e7e1684399833b0c51031e1b3811c8023004406140bf865a1aa412882cc8023047401a80bd05be099413b8167065a1aa40d581430022048c0cd80bf0576040486a80cd027a088c0bd4035802e18443438035023a00440b34035834609a400b8167023a18442e7863f0d660d7406380350cee048c2e885630952134c1d982cb02020d2c082815d02661cfc0668733035e0adc36d80e902fd06d639881ad9ef605ea0d5c0170c21068e17780e280eb01d41ce81a283530d6c761407380e6041a07ac0f502c5069e37080a6834b0cf413686470541068e0d1839b1d4d016e02d846683470e6403ac07507422342050c017017602840b3404983460e6c02441a380920e441ce8e9882db05b40628355024902860b2851f02d102360f280a1011a0efc31d4167802e) (q (ReplayFast.packedGroup 5 0x8a004c0cb019e07ac1ee80068003034406580090002002c2f2805c80170004004800d0016004c0d9400981960344006800b002e186c2db85ab0046001c7ab8259007e12bc0d880090182016a006c0d30019000e0ac800300790036005806701fe106407583b7002e03ec35484c702061004065800502de015c24784e50172090c39f87330f2e144c04e802901b6024c02386f901161d5c73687251cdd000600580170832100400c80d100020a1c19e800d000a034c065800b002e10642fb806300ba080c020859505920ce400d813102760a8c31b86bf105e3dec2458039009e009437081288003003406980cb01a210642fb800100360074005801708321004019801500d217dc06b80450081007600580170832100400e80670031007600680d3019603440058419091a006c034803280370174032861f0fb20202006c4010832005c00580d10c36003483f8019a0720052006c41901a2186c10c87d90bee01ac000c005002e122c000812100ee02d408a812f09c600ea005c00b0c36034421c801b0016034430d841904321f64035400b81a6160420c800b000e01e4182831102361234040400b8b0218842d585b70032005c20c801d00160bbc010806f005e1914006400b8b020204002807b0bee0104012800b1f021234108820f1cc2018200ec4190fb23e0200cc58108320b7400c81c10102006e245803c803306043ec907d0086075a00ac0c5016a04840428124801b0074006807d030d0036006814c801f042c1288168801b1b840a5400b821e1b8408a40078016003400c8419001e0e0c00384790bea004c0138015003e160400d401f80a200ac2f281eb0ad1005623c8014800f000c01a800b00321064006800f0706007c0188039005a0344002804b06ce3a0475b80071e36160407e809901d5012e02c804b06ce3a1c30f869709f100c60018039003e000c0058019083200340078383019604c41b28097028e057c06c813704a201fa00fc00d001e006420c8383004e007c1b3801581a6005200fc0d3003d00b606980188037021c0404019801a002c00c800f02e6188c31385e100a90066009800f001a002c0b9801b003205e429d800b004e014407580ed00fa014c78b4027800600e200dc581055a18940e283e507b50066015858d06e1003e17b800d800a000c2fb8013001a0554092814f025e22d408a400b800600f417b802d001e0064068801b0596002a00dc33d061e0134041829f0b56187c00d401980da01c401880270d45003e001803d005a0cf4098800f031601b41ed85f8801f0344001803d001e0bdc2008479006a001419c851501d60cf400c81310316) (ReplayFast.packedGroup 2 0x110006023400080870b023e0403a848d009100060028009002e10640008401000601cc00586e10019000e00180068017002c059400d8242002e1db805e8013005c03b8001002e042c2fb8041001205a405d841902ca0edc200800f006e02c43438097025500260048017022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31691 : (runProg 6 (evenMask 217) (s31691,get4 s31691 0) p31691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h35 h39 h64 h72 h76 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s31691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R (R Z5217 u79 79) u112 112),Z1114,Z1114⟩,⟨Z2030,(R Z5654 u96 96),Z2030,Z2030⟩,⟨Z2847,Z6514,Z2847,Z2847⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4265 u20 20),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1321,(R (R Z5322 u20 20) u112 112),Z1321,Z1321⟩,⟨Z2253,(R Z5778 u100 100),Z2253,Z2253⟩,⟨Z3038,(R Z6819 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z512,(R Z4552 u96 96),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z5438 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z6000,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z7543,Z3327,Z3327⟩⟩,⟨⟨Z922,(R (R Z5110 u78 78) u112 112),Z922,Z922⟩,⟨(R Z1759 u100 100),(R (R Z5537 u96 96) u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u124 Z2672 124),(R Z6246 u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R (R Z5242 u79 79) u112 112),Z1148,Z1148⟩,⟨(R u45 Z2090 45),Z5694,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6560,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4310 u20 20),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1355,(R Z5348 u20 20),Z1355,Z1355⟩,⟨(R u109 Z2317 109),(R Z5807 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6846,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4656 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1498 93),(R Z5466 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),Z6046,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,(R Z7660 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z968,(R Z5134 u78 78),Z968,Z968⟩,⟨(R u35 Z1827 35),(R Z5567 u112 112),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2757,Z6372,Z2757,Z2757⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,(R (R Z5266 u79 79) u96 96),Z1192,Z1192⟩,⟨Z2159,(R Z5718 u96 96),Z2159,Z2159⟩,⟨(R Z2972 u60 60),Z6634,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4378 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1383,(R (R Z5378 u20 20) u100 100),Z1383,Z1383⟩,⟨(R u45 Z2334 45),(R Z5853 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3201,Z7017,Z3201,Z3201⟩⟩,⟨⟨Z618,(R (R Z5059 u78 78) u79 79),Z618,Z618⟩,⟨(R u93 Z1535 93),(R Z5494 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z7725,Z3463,Z3463⟩⟩,⟨⟨Z1023,(R (R Z5160 u78 78) u112 112),Z1023,Z1023⟩,⟨Z1924,(R Z5599 u96 96),Z1924,Z1924⟩,⟨Z2778,Z6428,Z2778,Z2778⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4176 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5299 u79 79),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u35 Z2203 35),(R (R Z5745 u96 96) u112 112),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z2999,Z6681,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R Z4452 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5413 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2395 45),Z5958,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3268 64),Z7312,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z750,(R (R Z5087 u20 20) u78 78),Z750,Z750⟩,⟨(R (R Z1604 u79 79) u96 96),Z5517,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2612 113),Z6162,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3521,Z7801,Z3521,Z3521⟩⟩,⟨⟨Z1065,(R Z5189 u78 78),Z1065,Z1065⟩,⟨Z1966,Z5623,Z1966,Z1966⟩,⟨Z2818,(R Z6472 u88 88),Z2818,Z2818⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R (R Z5224 u79 79) u96 96),Z1119,Z1119⟩,⟨(R u39 Z2035 39),(R Z5659 u96 96),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2853,Z6528,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4273 u20 20) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R Z5327 u20 20),Z1327,Z1327⟩,⟨(R u76 Z2272 76),(R Z5784 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3051,(R Z6824 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z531,(R Z4568 u100 100),Z531,Z531⟩,⟨(R u93 Z1486 93),(R Z5443 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6008,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z7571 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z926,(R (R Z5116 u78 78) u96 96),Z926,Z926⟩,⟨Z1763,(R Z5545 u100 100),Z1763,Z1763⟩,⟨Z2705,Z6262,Z2705,Z2705⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1153,(R Z5249 u79 79),Z1153,Z1153⟩,⟨(R u109 Z2121 109),(R Z5700 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6604,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z289 72),Z4318,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1359,(R Z5359 u20 20),Z1359,Z1359⟩,⟨(R u109 Z2321 109),Z5813,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6864,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z600 76),Z4680,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1502 29),(R Z5471 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),Z6062,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3422,(R Z7669 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z972,(R (R Z5141 u78 78) u96 96),Z972,Z972⟩,⟨Z1832,(R Z5572 u112 112),Z1832,Z1832⟩,⟨Z2763,Z6386,Z2763,Z2763⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R Z1196 u88 88),(R (R Z5273 u79 79) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,(R Z5723 u96 96),Z2182,Z2182⟩,⟨Z2978,Z6648,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z386 72),Z4386,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1394,(R (R Z5385 u20 20) u112 112),Z1394,Z1394⟩,⟨(R u45 Z2338 45),Z5859,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),Z7100,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5066 u78 78) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5499 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),Z6126,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,Z7744,Z3488,Z3488⟩⟩,⟨⟨Z1030,(R (R Z5173 u78 78) u112 112),Z1030,Z1030⟩,⟨Z1936,(R Z5604 u96 96),Z1936,Z1936⟩,⟨Z2782,Z6442,Z2782,Z2782⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4196 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R Z5752 u96 96),Z2212,Z2212⟩,⟨(R Z3023 u60 60),Z6690,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z459,(R Z4476 u100 100),Z459,Z459⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5419,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2420 109),Z5968,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3278 64),Z7493,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5522 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2649 u60 60),(R Z6186 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3533,Z7835,Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5198 u20 20) u79 79) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,Z5637,Z1973,Z1973⟩,⟨Z2831,(R Z6480 u88 88),Z2831,Z2831⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z5230 u79 79) u112 112),Z1139,Z1139⟩,⟨Z2042,(R (R Z5667 u100 100) u112 112),Z2042,Z2042⟩,⟨(R u64 Z2857 64),Z6544,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z255,(R Z4292 u20 20),Z255,Z255⟩,⟨Z1332,(R Z5333 u20 20),Z1332,Z1332⟩,⟨(R u45 Z2300 45),(R Z5797 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3086 124),Z6833,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4584 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),(R (R Z5454 u96 96) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z6016,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3353,Z7625,Z3353,Z3353⟩⟩,⟨⟨Z933,(R (R Z5122 u78 78) u112 112),Z933,Z933⟩,⟨(R u35 Z1819 35),(R Z5550 u100 100),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2720 113),Z6278,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R Z5254 u79 79),Z1160,Z1160⟩,⟨Z2146,Z5707,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z6614,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z314,Z4334,Z314,Z314⟩,⟨Z1368,(R (R Z5367 u20 20) u96 96),Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z5841,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6875,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4696 u112 112),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1506 29),Z5477,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),Z6078,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,Z7690,Z3451,Z3451⟩⟩,⟨⟨Z983,(R (R Z5146 u78 78) u96 96),Z983,Z983⟩,⟨Z1836,(R Z5577 u112 112),Z1836,Z1836⟩,⟨Z2770,(R Z6404 u88 88),Z2770,Z2770⟩,Z3633⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4133 u78 78),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1203,(R Z5279 u79 79),Z1203,Z1203⟩,⟨Z2186,(R Z5734 u96 96),Z2186,Z2186⟩,⟨(R u124 Z2985 124),Z6660,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4405,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1407,(R Z5402 u20 20),Z1407,Z1407⟩,⟨(R u109 Z2363 109),(R Z5868 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7154,Z3237,Z3237⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5071 u78 78) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5505,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6140,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3495,Z7751,Z3495,Z3495⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5178 u78 78) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1945,(R Z5611 u100 100),Z1945,Z1945⟩,⟨Z2787,(R Z6452 u88 88),Z2787,Z2787⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4236 u79 79) u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1293 93),(R Z5312 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,(R Z5759 u100 100),Z2238,Z2238⟩,⟨(R u124 Z3029 124),Z6757,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4508,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5425,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2490 49),(R Z5982 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7514,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5098 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5527 u112 112),Z1712,Z1712⟩,⟨(R (R Z2653 u20 20) u60 60),Z6204,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3543⟩,⟨⟨Z1098,(R (R Z5206 u20 20) u79 79),Z1098,Z1098⟩,⟨(R u39 (R u35 Z1978 35) 39),Z5642,(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨(R Z2837 u103 103),(R Z6488 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),(R (R Z5236 u79 79) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2072 72),Z5676,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2867,Z6552,Z2867,Z2867⟩⟩,⟨⟨Z267,(R Z4298 u20 20),Z267,Z267⟩,⟨Z1347,(R Z5339 u20 20),Z1347,Z1347⟩,⟨(R u109 Z2313 109),(R Z5802 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3093 124),Z6842,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4604 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1494 93),(R Z5460 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z6024,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,(R Z7645 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z959 u20 20),(R Z5129 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u35 Z1823 35),Z5555,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2749,(R Z6354 u88 88),Z2749,Z2749⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1169,(R (R Z5261 u79 79) u96 96),Z1169,Z1169⟩,⟨Z2155,(R (R (R Z5712 u96 96) u100 100) u112 112),Z2155,Z2155⟩,⟨Z2965,Z6622,Z2965,Z2965⟩⟩,⟨⟨(R u39 Z320 39),(R Z4352 u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1376,(R (R Z5372 u20 20) u96 96),Z1376,Z1376⟩,⟨(R u45 Z2330 45),(R Z5846 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R Z6975 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4720,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5489 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),Z6094,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z7705,Z3456,Z3456⟩⟩,⟨⟨Z988,(R (R (R Z5152 u78 78) u100 100) u112 112),Z988,Z988⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5583,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2774,Z6418,Z2774,Z2774⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4156 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5293 u79 79) u112 112),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u35 Z2191 35),(R Z5739 u96 96),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2989,Z6674,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),Z4422,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z5407 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2385 45),Z5899,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3261 u128 128),Z7242,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z741,(R (R (R Z5078 u20 20) u78 78) u100 100),Z741,Z741⟩,⟨(R u29 Z1569 29),Z5512,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6150,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,⟨Z3501,Z7797,Z3501,Z3501⟩⟩,⟨⟨Z1042,(R (R Z5183 u78 78) u112 112),Z1042,Z1042⟩,⟨Z1949,Z5618,Z1949,Z1949⟩,⟨(R u39 Z2807 39),(R Z6464 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4258 u20 20),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1309,(R (R Z5317 u20 20) u100 100),Z1309,Z1309⟩,⟨Z2242,(R Z5772 u100 100),Z2242,Z2242⟩,⟨(R u124 Z3033 124),Z6798,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4532 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5432 u96 96),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u49 Z2498 49),Z5988,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3320,Z7539,Z3320,Z3320⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5104 u78 78) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1736 u33 33),(R (R Z5532 u96 96) u100 100),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u124 Z2663 124),Z6218,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3550⟩,⟨⟨Z1107,(R (R Z5212 u79 79) u100 100),Z1107,Z1107⟩,⟨(R u39 (R u35 Z1990 35) 39),Z5648,(R u39 (R u35 Z1990 35) 39),(R u39 (R u35 Z1990 35) 39)⟩,⟨Z2841,Z6504,Z2841,Z2841⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1116,(R Z5218 u79 79),Z1116,Z1116⟩,⟨(R u39 Z2031 39),(R Z5656 u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u64 Z2848 64),Z6516,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4266 u20 20),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1322,(R Z5323 u20 20),Z1322,Z1322⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5779 u100 100) u112 112),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3042,(R Z6821 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z524,(R Z4553 u100 100),Z524,Z524⟩,⟨(R u29 Z1483 29),Z5439,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6002,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7544,Z3328,Z3328⟩⟩,⟨⟨Z923,(R Z5111 u78 78),Z923,Z923⟩,⟨(R Z1760 u100 100),(R Z5538 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2677 u100 100),(R Z6248 u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,(R Z5243 u79 79),Z1149,Z1149⟩,⟨(R u109 Z2110 109),Z5696,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6562,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4312 u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1356,(R Z5351 u20 20),Z1356,Z1356⟩,⟨(R u109 Z2318 109),(R Z5809 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6856,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4660,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5467 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),Z6050,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3405,(R Z7663 u88 88),Z3405,Z3405⟩⟩,⟨⟨Z969,(R Z5137 u78 78),Z969,Z969⟩,⟨(R u35 Z1828 35),Z5568,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2759,Z6374,Z2759,Z2759⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5267 u79 79) u96 96),Z1193,Z1193⟩,⟨Z2161,(R Z5719 u96 96),Z2161,Z2161⟩,⟨(R u124 Z2973 124),Z6636,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4380 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1384,(R (R Z5380 u20 20) u100 100),Z1384,Z1384⟩,⟨(R u45 Z2335 45),(R Z5855 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),Z7029,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5060 u78 78) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5495,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2558 113),Z6120,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z7741,Z3464,Z3464⟩⟩,⟨⟨Z1024,(R Z5161 u78 78),Z1024,Z1024⟩,⟨Z1925,(R Z5601 u96 96),Z1925,Z1925⟩,⟨Z2779,Z6430,Z2779,Z2779⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4184 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5301 u79 79),Z1254,Z1254⟩,⟨(R u35 Z2204 35),(R (R Z5746 u96 96) u112 112),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3018,Z6682,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z5414 u20 20),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5962,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u64 Z3272 64),Z7343,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z830,(R Z5088 u78 78),Z830,Z830⟩,⟨(R u64 Z1613 64),Z5519,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2614 113),Z6164,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3527,Z7810,Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5192 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z5624,Z1969,Z1969⟩,⟨Z2820,(R Z6474 u88 88),Z2820,Z2820⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,(R (R Z5225 u79 79) u100 100),Z1120,Z1120⟩,⟨(R u39 Z2036 39),(R Z5661 u96 96),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u64 Z2854 64),Z6538,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4274 u20 20) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R Z5328 u20 20),Z1328,Z1328⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z5785 u100 100),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u124 Z3080 124),(R Z6826 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4569 u100 100) u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1487 93),Z5447,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6010,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,Z7590,Z3339,Z3339⟩⟩,⟨⟨Z927,(R Z5118 u78 78),Z927,Z927⟩,⟨(R u39 (R u35 Z1770 35) 39),(R (R Z5546 u100 100) u112 112),(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u113 Z2708 113),Z6270,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R Z5251 u79 79),Z1154,Z1154⟩,⟨Z2136,(R Z5701 u112 112),Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z6606,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z292,(R Z4330 u100 100),Z292,Z292⟩,⟨Z1360,(R Z5362 u20 20),Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z5816,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6865,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z601 76),Z4688,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1503 29),(R Z5472 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),Z6064,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3424,(R Z7670 u88 88),Z3424,Z3424⟩⟩,⟨⟨Z979,(R (R Z5142 u78 78) u96 96),Z979,Z979⟩,⟨Z1833,Z5573,Z1833,Z1833⟩,⟨Z2764,Z6390,Z2764,Z2764⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3888,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),(R (R Z5275 u79 79) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2183,(R Z5724 u96 96),Z2183,Z2183⟩,⟨Z2979,Z6654,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4388,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1395,(R Z5386 u20 20),Z1395,Z1395⟩,⟨(R u45 Z2339 45),Z5862,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,(R Z7111 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5067 u78 78) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5501 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6128,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3489,Z7748,Z3489,Z3489⟩⟩,⟨⟨Z1031,(R Z5174 u78 78),Z1031,Z1031⟩,⟨Z1937,(R Z5606 u96 96),Z1937,Z1937⟩,⟨Z2783,Z6444,Z2783,Z2783⟩,Z3684⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4197 u79 79),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u93 Z1286 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R Z5754 u100 100),Z2225,Z2225⟩,⟨Z3025,Z6694,Z3025,Z3025⟩⟩,⟨⟨Z465,Z4488,Z465,Z465⟩,⟨(R u124 Z1443 124),(R Z5420 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5974,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R u64 Z3279 64),(R Z7502 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5523,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6194,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3536,Z7844,Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5199 u20 20) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,(R Z5638 u112 112),Z1974,Z1974⟩,⟨(R Z2834 u103 103),(R Z6482 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5231 u79 79),Z1140,Z1140⟩,⟨Z2044,(R Z5670 u100 100),Z2044,Z2044⟩,⟨(R u64 Z2858 64),Z6546,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z256,(R (R Z4293 u20 20) u112 112),Z256,Z256⟩,⟨Z1335,(R (R Z5335 u20 20) u112 112),Z1335,Z1335⟩,⟨(R u45 Z2306 45),Z5798,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3087 124),Z6834,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4588 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),(R Z5457 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z6018,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3355,(R Z7633 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z934,(R Z5123 u78 78),Z934,Z934⟩,⟨(R u35 Z1820 35),Z5552,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2731,Z6280,Z2731,Z2731⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R Z5256 u79 79),Z1161,Z1161⟩,⟨Z2150,(R (R Z5708 u96 96) u100 100),Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z6616,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4336,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1369,(R (R (R Z5368 u20 20) u96 96) u112 112),Z1369,Z1369⟩,⟨(R u109 Z2326 109),Z5842,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6876,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4704 u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1507 29),Z5479,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z6082,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,Z7691,Z3452,Z3452⟩⟩,⟨⟨Z984,(R (R Z5147 u78 78) u96 96),Z984,Z984⟩,⟨Z1837,(R Z5579 u112 112),Z1837,Z1837⟩,⟨Z2771,Z6408,Z2771,Z2771⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4136 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1205,(R (R Z5280 u79 79) u112 112),Z1205,Z1205⟩,⟨Z2187,(R Z5736 u96 96),Z2187,Z2187⟩,⟨(R u124 Z2986 124),Z6662,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4406,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1408,(R (R Z5403 u20 20) u112 112),Z1408,Z1408⟩,⟨Z2382,Z5871,Z2382,Z2382⟩,⟨(R Z3258 u128 128),Z7165,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5072 u78 78) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),Z5508,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),Z6142,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,Z7752,Z3496,Z3496⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5179 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1946,(R (R Z5612 u100 100) u112 112),Z1946,Z1946⟩,⟨(R u39 Z2790 39),(R Z6454 u88 88),(R u39 Z2790 39),(R u39 Z2790 39)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4240 u79 79),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1299 93),(R Z5313 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2239 u99 99),(R Z5760 u100 100),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u124 Z3030 124),Z6766,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4512,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1453 76),(R Z5426 u112 112),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u49 Z2492 49),(R Z5984 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3317,Z7523,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5528,Z1723,Z1723⟩,⟨(R (R Z2654 u20 20) u60 60),Z6206,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3545⟩,⟨⟨Z1099,(R Z5208 u79 79),Z1099,Z1099⟩,⟨(R u39 (R u35 Z1982 35) 39),(R Z5643 u112 112),(R u39 (R u35 Z1982 35) 39),(R u39 (R u35 Z1982 35) 39)⟩,⟨(R Z2838 u103 103),Z6494,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),(R Z5238 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),(R Z5688 u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨Z2869,Z6554,Z2869,Z2869⟩⟩,⟨⟨(R Z268 u8 8),(R Z4300 u20 20),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1348,(R (R Z5341 u20 20) u96 96),Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z5803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3094 124),Z6843,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4608,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1495 93),(R Z5462 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3373,(R Z7646 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z960 u20 20),(R Z5131 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u35 Z1824 35),Z5557,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2750,Z6358,Z2750,Z2750⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1170,(R (R Z5262 u79 79) u96 96),Z1170,Z1170⟩,⟨Z2156,(R (R Z5713 u96 96) u100 100),Z2156,Z2156⟩,⟨(R Z2968 u60 60),Z6624,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z4356,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,(R (R Z5373 u20 20) u100 100),Z1380,Z1380⟩,⟨(R u45 Z2331 45),Z5848,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3169 64),Z6994,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4732,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1526,Z5490,Z1526,Z1526⟩,⟨(R u113 Z2554 113),Z6102,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z7713,Z3458,Z3458⟩⟩,⟨⟨Z1017,(R (R Z5155 u78 78) u100 100),Z1017,Z1017⟩,⟨(R u109 Z1905 109),Z5586,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2775,Z6420,Z2775,Z2775⟩,Z3647⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4164 u78 78),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z1223 u20 20),(R Z5294 u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u35 Z2197 35),(R Z5741 u96 96),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2990,Z6676,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),Z4424,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,(R (R Z5408 u20 20) u112 112),Z1412,Z1412⟩,⟨(R u45 Z2386 45),Z5935,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z7246,Z3263,Z3263⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5079 u20 20) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),Z5514,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z6154,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3503,Z7798,Z3503,Z3503⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5185 u78 78) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,Z5619,Z1950,Z1950⟩,⟨Z2809,(R Z6466 u88 88),Z2809,Z2809⟩,Z3725⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4260 u20 20),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1310,(R Z5318 u20 20),Z1310,Z1310⟩,⟨Z2243,(R Z5773 u100 100),Z2243,Z2243⟩,⟨(R u124 Z3034 124),Z6799,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4536 u96 96) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1470 29),Z5434,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2499 49),Z5990,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3321,Z7540,Z3321,Z3321⟩⟩,⟨⟨(R Z907 u20 20),(R Z5106 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1737 u33 33),(R Z5533 u96 96),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u124 Z2665 124),Z6222,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3563⟩,⟨⟨Z1108,(R Z5213 u79 79),Z1108,Z1108⟩,⟨(R u39 (R u35 Z1995 35) 39),Z5649,(R u39 (R u35 Z1995 35) 39),(R u39 (R u35 Z1995 35) 39)⟩,⟨(R u64 Z2842 64),Z6508,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1117,(R Z5220 u79 79),Z1117,Z1117⟩,⟨(R u39 Z2032 39),(R Z5657 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 Z2849 64),Z6518,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4270 u20 20) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1323,(R Z5325 u20 20),Z1323,Z1323⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5781 u100 100) u112 112),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3043,(R Z6822 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z525,(R Z4556 u100 100),Z525,Z525⟩,⟨(R u93 Z1484 93),Z5441,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6004,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z7547,Z3333,Z3333⟩⟩,⟨⟨Z924,(R Z5113 u78 78),Z924,Z924⟩,⟨(R Z1761 u100 100),(R Z5540 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2681,Z6252,Z2681,Z2681⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3856,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1151,(R Z5245 u79 79),Z1151,Z1151⟩,⟨(R u109 Z2115 109),Z5697,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6564,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z285 72),Z4314,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1357,(R (R Z5352 u20 20) u96 96),Z1357,Z1357⟩,⟨(R u109 Z2319 109),(R Z5810 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6857,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4668,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1500,(R (R Z5468 u100 100) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R Z6054 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3413,(R Z7667 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z970,(R (R (R Z5138 u78 78) u96 96) u100 100),Z970,Z970⟩,⟨Z1830,Z5570,Z1830,Z1830⟩,⟨Z2760,Z6378,Z2760,Z2760⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,(R (R Z5268 u79 79) u100 100),Z1194,Z1194⟩,⟨Z2176,(R (R Z5720 u96 96) u112 112),Z2176,Z2176⟩,⟨(R u124 Z2975 124),Z6638,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4381 u100 100),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1385,(R (R Z5381 u20 20) u100 100),Z1385,Z1385⟩,⟨(R u45 Z2336 45),(R Z5856 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3206 u128 128),Z7087,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5061 u78 78) u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨Z2575,(R Z6122 u88 88),Z2575,Z2575⟩,⟨Z3465,Z7742,Z3465,Z3465⟩⟩,⟨⟨Z1025,(R Z5163 u78 78),Z1025,Z1025⟩,⟨Z1931,(R Z5602 u96 96),Z1931,Z1931⟩,⟨Z2780,Z6434,Z2780,Z2780⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4190 u20 20) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R Z5302 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,(R Z5748 u96 96),Z2205,Z2205⟩,⟨(R Z3020 u60 60),Z6683,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5417 u20 20),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5964,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u64 Z3273 64),Z7355,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5091 u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1621 64),Z5520,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2616 113),Z6178,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3528,Z7824,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5193 u20 20) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,(R Z5633 u112 112),Z1971,Z1971⟩,⟨Z2822,(R Z6476 u88 88),Z2822,Z2822⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R Z5228 u79 79),Z1121,Z1121⟩,⟨(R u39 Z2038 39),(R Z5662 u96 96),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u64 Z2855 64),Z6540,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z244,(R (R Z4276 u20 20) u100 100),Z244,Z244⟩,⟨Z1329,(R (R Z5329 u20 20) u96 96),Z1329,Z1329⟩,⟨(R u124 (R u76 Z2284 76) 124),(R Z5788 u100 100),(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨(R u124 Z3081 124),Z6829,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4572 u100 100) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5449 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6012,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z7605,Z3351,Z3351⟩⟩,⟨⟨Z931,(R Z5120 u78 78),Z931,Z931⟩,⟨(R u39 (R u35 Z1772 35) 39),(R Z5547 u100 100),(R u39 (R u35 Z1772 35) 39),(R u39 (R u35 Z1772 35) 39)⟩,⟨(R u113 Z2714 113),Z6272,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R Z5252 u79 79),Z1155,Z1155⟩,⟨Z2138,Z5703,Z2138,Z2138⟩,⟨(R u113 Z2921 113),Z6608,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4332 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1362,(R (R (R Z5363 u20 20) u96 96) u100 100),Z1362,Z1362⟩,⟨(R u109 Z2323 109),(R Z5838 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6866,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4692,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1504 29),Z5474,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),Z6070,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3427,(R Z7680 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z980,(R (R (R Z5143 u78 78) u96 96) u112 112),Z980,Z980⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨Z2768,Z6394,Z2768,Z2768⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3970,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R (R Z5276 u79 79) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2184,(R Z5732 u96 96),Z2184,Z2184⟩,⟨(R u124 Z2983 124),Z6656,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4401 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1402,(R (R Z5398 u20 20) u112 112),Z1402,Z1402⟩,⟨(R u109 Z2360 109),(R Z5864 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z7130,Z3211,Z3211⟩⟩,⟨⟨Z688,(R (R (R Z5068 u78 78) u79 79) u112 112),Z688,Z688⟩,⟨(R u29 Z1557 29),(R Z5502 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2579 49),Z6130,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,Z7749,Z3491,Z3491⟩⟩,⟨⟨Z1035,(R Z5176 u78 78),Z1035,Z1035⟩,⟨Z1940,(R Z5607 u96 96),Z1940,Z1940⟩,⟨Z2784,(R Z6450 u88 88),Z2784,Z2784⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R (R Z4209 u79 79) u96 96),Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z5308 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2236 u99 99),(R (R Z5756 u100 100) u112 112),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u124 Z3026 124),Z6735,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z466,(R Z4496 u112 112),Z466,Z466⟩,⟨(R u76 Z1447 76),(R Z5421 u100 100),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u64 Z2452 64),Z5978,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3280 64),(R Z7504 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5525,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2651 u20 20),Z6196,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3540,Z7846,Z3540,Z3540⟩⟩,⟨⟨Z1095,(R (R (R Z5203 u20 20) u79 79) u112 112),Z1095,Z1095⟩,⟨Z1975,Z5639,Z1975,Z1975⟩,⟨Z2835,(R Z6484 u88 88),Z2835,Z2835⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R Z5233 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2047,Z5673,Z2047,Z2047⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨Z265,(R (R Z4294 u20 20) u112 112),Z265,Z265⟩,⟨Z1342,(R Z5336 u20 20),Z1342,Z1342⟩,⟨(R u45 Z2307 45),Z5800,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3088 124),Z6840,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4600,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1492 93),(R Z5458 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),Z6020,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z7636 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z936,(R Z5126 u78 78),Z936,Z936⟩,⟨(R u35 Z1821 35),Z5553,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2734,Z6288,Z2734,Z2734⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1165,(R (R (R Z5258 u79 79) u96 96) u100 100),Z1165,Z1165⟩,⟨Z2151,(R (R Z5710 u96 96) u100 100),Z2151,Z2151⟩,⟨Z2942,Z6618,Z2942,Z2942⟩⟩,⟨⟨(R u39 Z316 39),Z4346,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1370,(R (R Z5369 u20 20) u96 96),Z1370,Z1370⟩,⟨(R u109 Z2328 109),(R Z5843 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6951,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4708 u112 112),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1508 29),Z5480,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),Z6086,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z7692,Z3454,Z3454⟩⟩,⟨⟨Z985,(R (R Z5148 u78 78) u100 100),Z985,Z985⟩,⟨Z1838,(R Z5580 u112 112),Z1838,Z1838⟩,⟨Z2772,Z6410,Z2772,Z2772⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4144 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,(R Z5281 u79 79),Z1210,Z1210⟩,⟨Z2188,(R Z5737 u96 96),Z2188,Z2188⟩,⟨(R u124 Z2987 124),Z6666,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4408,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1409,(R Z5404 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2383 45),Z5875,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3259 u128 128),Z7177,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5074 u20 20) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5509,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6146,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3498,Z7760,Z3498,Z3498⟩⟩,⟨⟨(R Z1040 u88 88),(R Z5181 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1947,(R Z5615 u100 100),Z1947,Z1947⟩,⟨(R u39 Z2795 39),(R Z6456 u88 88),(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4254 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1304,(R Z5314 u20 20),Z1304,Z1304⟩,⟨(R Z2240 u99 99),(R (R Z5769 u100 100) u112 112),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u124 Z3031 124),Z6768,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4516 u96 96) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u124 Z1454 124),Z5427,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2494 49),Z5986,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z7524,Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z5102 u78 78),Z883,Z883⟩,⟨(R Z1734 u33 33),Z5530,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u124 Z2659 124),Z6210,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3546⟩,⟨⟨Z1101,(R Z5209 u79 79),Z1101,Z1101⟩,⟨(R u39 (R u35 Z1983 35) 39),(R Z5645 u112 112),(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨(R Z2839 u103 103),Z6496,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3849,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5240 u79 79),Z1146,Z1146⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨Z2872,Z6556,Z2872,Z2872⟩⟩,⟨⟨(R Z269 u8 8),(R Z4306 u20 20),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1353,(R Z5346 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5805,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3098 124),Z6844,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4618,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1496 93),(R Z5463 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,(R Z7647 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z962,(R Z5132 u78 78),Z962,Z962⟩,⟨(R u35 Z1825 35),Z5558,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2754,Z6362,Z2754,Z2754⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1172,Z1172⟩,⟨Z2157,(R (R Z5715 u96 96) u100 100),Z2157,Z2157⟩,⟨(R Z2969 u60 60),Z6630,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z329 72),Z4376,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1381,(R (R Z5375 u20 20) u100 100),Z1381,Z1381⟩,⟨(R u45 Z2332 45),Z5849,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3171 64),Z6996,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5057 u20 20) u78 78) u79 79),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1531 93),Z5492,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6106,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z7714,Z3460,Z3460⟩⟩,⟨⟨Z1018,(R (R Z5156 u78 78) u100 100),Z1018,Z1018⟩,⟨(R u109 Z1906 109),Z5594,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,Z6424,Z2776,Z2776⟩,Z3649⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4168 u78 78),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5296 u79 79),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u35 Z2198 35),(R Z5742 u96 96),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2991,Z6678,Z2991,Z2991⟩⟩,⟨⟨Z429,(R Z4432 u100 100),Z429,Z429⟩,⟨Z1413,(R (R Z5410 u20 20) u112 112),Z1413,Z1413⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5939,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u64 Z3266 64),Z7250,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5083 u20 20) u78 78) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1592 93),Z5515,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),Z6156,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3505,Z7799,Z3505,Z3505⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z5186 u78 78) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1962,(R Z5620 u112 112),Z1962,Z1962⟩,⟨Z2815,(R Z6468 u88 88),Z2815,Z2815⟩,Z3729⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4261 u20 20),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1315,(R Z5320 u20 20),Z1315,Z1315⟩,⟨Z2244,(R (R Z5774 u100 100) u112 112),Z2244,Z2244⟩,⟨(R u124 Z3035 124),Z6801,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4540 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1473 29),Z5436,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5992,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3323,Z7541,Z3323,Z3323⟩⟩,⟨⟨Z920,(R Z5108 u78 78),Z920,Z920⟩,⟨Z1755,(R Z5535 u96 96),Z1755,Z1755⟩,⟨Z2667,Z6238,Z2667,Z2667⟩,Z3564⟩,⟨⟨Z1109,(R Z5215 u79 79),Z1109,Z1109⟩,⟨(R u39 (R u35 Z1996 35) 39),Z5652,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨Z2844,Z6510,Z2844,Z2844⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3800,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1118,(R Z5222 u79 79),Z1118,Z1118⟩,⟨(R u39 Z2033 39),(R (R Z5658 u96 96) u112 112),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2850,Z6520,Z2850,Z2850⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R (R Z4272 u20 20) u96 96),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1326,(R Z5326 u20 20),Z1326,Z1326⟩,⟨(R u124 Z2271 124),(R (R Z5782 u100 100) u112 112),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3044,(R Z6823 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z528,(R Z4564 u100 100),Z528,Z528⟩,⟨(R u93 Z1485 93),Z5442,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6006,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,Z7559,Z3335,Z3335⟩⟩,⟨⟨Z925,(R Z5114 u78 78),Z925,Z925⟩,⟨(R Z1762 u100 100),(R Z5541 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2682 49),Z6256,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3857,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1152,(R (R Z5247 u79 79) u96 96),Z1152,Z1152⟩,⟨(R u109 Z2116 109),(R Z5698 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6602,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z286 72),Z4316,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1358,(R (R Z5358 u20 20) u112 112),Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z5812,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6863,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4676 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1501 29),(R Z5469 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),Z6058,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,(R Z7668 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z971,(R (R Z5139 u78 78) u96 96),Z971,Z971⟩,⟨Z1831,Z5571,Z1831,Z1831⟩,⟨Z2762,Z6382,Z2762,Z2762⟩,Z3615⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨(R Z1195 u88 88),(R (R (R Z5272 u79 79) u100 100) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,(R Z5721 u96 96),Z2177,Z2177⟩,⟨(R u124 Z2976 124),Z6640,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4384 u100 100),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1386,(R Z5383 u20 20),Z1386,Z1386⟩,⟨(R u45 Z2337 45),Z5858,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),Z7091,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5062 u78 78) u79 79) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),Z5498,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z6124 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,Z7743,Z3467,Z3467⟩⟩,⟨⟨Z1029,(R Z5164 u78 78),Z1029,Z1029⟩,⟨Z1934,(R (R Z5603 u96 96) u112 112),Z1934,Z1934⟩,⟨Z2781,Z6436,Z2781,Z2781⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4194 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1266 29),(R (R Z5303 u79 79) u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u35 Z2209 35),(R Z5749 u96 96),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R Z3021 u60 60),Z6684,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z455,(R Z4472 u96 96),Z455,Z455⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5418,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2398 45),Z5966,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3274 64),Z7390,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5092 u78 78) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),(R Z5521 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2628,Z6182,Z2628,Z2628⟩,⟨Z3531,Z7825,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5197 u20 20) u79 79) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,Z5634,Z1972,Z1972⟩,⟨Z2828,(R Z6478 u88 88),Z2828,Z2828⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R Z5229 u79 79),Z1128,Z1128⟩,⟨Z2041,(R Z5663 u100 100),Z2041,Z2041⟩,⟨Z2856,Z6542,Z2856,Z2856⟩⟩,⟨⟨Z247,(R Z4288 u20 20),Z247,Z247⟩,⟨Z1330,(R (R Z5330 u20 20) u100 100),Z1330,Z1330⟩,⟨(R u45 Z2299 45),Z5796,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3082 124),Z6832,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4576 u100 100),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),Z5450,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6014,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩,⟨⟨Z932,(R Z5121 u78 78),Z932,Z932⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5549 u100 100),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2719 113),Z6274,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R (R Z5253 u79 79) u112 112),Z1158,Z1158⟩,⟨Z2140,Z5704,Z2140,Z2140⟩,⟨(R u113 Z2928 113),Z6610,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4333,Z300,Z300⟩,⟨Z1363,(R (R Z5366 u20 20) u96 96),Z1363,Z1363⟩,⟨(R u109 Z2324 109),Z5839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6867,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4694 u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1505 29),(R Z5476 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),Z6074,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3430,Z7689,Z3430,Z3430⟩⟩,⟨⟨Z981,(R (R Z5144 u78 78) u96 96),Z981,Z981⟩,⟨Z1835,Z5576,Z1835,Z1835⟩,⟨Z2769,(R Z6402 u88 88),Z2769,Z2769⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4126 u20 20) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R Z5278 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2185,(R (R Z5733 u96 96) u112 112),Z2185,Z2185⟩,⟨(R u124 Z2984 124),Z6658,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4404 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1406,(R Z5399 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2361 109),(R Z5865 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3216 64),Z7145,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z689,(R (R Z5069 u78 78) u79 79),Z689,Z689⟩,⟨(R u29 Z1564 29),Z5504,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),Z6138,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3493,Z7750,Z3493,Z3493⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5177 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1943,(R Z5608 u100 100),Z1943,Z1943⟩,⟨Z2786,(R Z6451 u88 88),Z2786,Z2786⟩,Z3691⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4212 u79 79) u96 96),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1292 93),(R Z5309 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2237 u99 99),(R Z5757 u100 100),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u124 Z3028 124),(R Z6736 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z478,Z4500,Z478,Z478⟩,⟨(R u124 Z1448 124),Z5422,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2457 u16 16),Z5980,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3284 64),(R Z7505 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5097 u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5526,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6202,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3542⟩,⟨⟨Z1096,(R (R Z5204 u20 20) u79 79),Z1096,Z1096⟩,⟨Z1976,Z5641,Z1976,Z1976⟩,⟨(R Z2836 u103 103),(R Z6486 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R Z5234 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2056 u8 8),(R Z5675 u112 112),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2860 64),Z6550,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z266,(R (R Z4296 u20 20) u112 112),Z266,Z266⟩,⟨Z1344,(R Z5338 u20 20),Z1344,Z1344⟩,⟨(R u45 Z2312 45),Z5801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3092 124),Z6841,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4602 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1493 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z6022,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7644 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5127 u78 78) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u35 Z1822 35),(R Z5554 u112 112),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2748,Z6350,Z2748,Z2748⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z5259 u79 79) u96 96),Z1167,Z1167⟩,⟨Z2152,(R (R Z5711 u96 96) u100 100),Z2152,Z2152⟩,⟨Z2946,Z6620,Z2946,Z2946⟩⟩,⟨⟨Z317,Z4348,Z317,Z317⟩,⟨Z1374,(R (R Z5371 u20 20) u96 96),Z1374,Z1374⟩,⟨Z2329,(R Z5845 u112 112),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6972 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4716,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1509 29),Z5488,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),Z6090,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z7694,Z3455,Z3455⟩⟩,⟨⟨Z986,(R (R Z5150 u78 78) u100 100),Z986,Z986⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5582,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2773,Z6412,Z2773,Z2773⟩,Z3641⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z4152 u78 78) u100 100),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1216,(R Z5283 u79 79),Z1216,Z1216⟩,⟨Z2189,(R (R Z5738 u96 96) u112 112),Z2189,Z2189⟩,⟨(R u124 Z2988 124),Z6668,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z406,Z4416,Z406,Z406⟩,⟨Z1410,(R Z5406 u20 20),Z1410,Z1410⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5879,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3260 u128 128),Z7207,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z696,(R (R (R Z5077 u20 20) u78 78) u96 96),Z696,Z696⟩,⟨(R u29 Z1568 29),(R Z5510 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z6148,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3500,Z7761,Z3500,Z3500⟩⟩,⟨⟨(R Z1041 u88 88),(R Z5182 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,(R Z5616 u100 100),Z1948,Z1948⟩,⟨(R u39 Z2797 39),(R Z6462 u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3715⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4256 u20 20),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1307,(R (R Z5316 u20 20) u96 96),Z1307,Z1307⟩,⟨(R Z2241 u99 99),(R Z5770 u100 100),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3032 124),Z6796,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z495,(R Z4528 u96 96),Z495,Z495⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5430,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u49 Z2495 49),Z5987,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,Z7526,Z3319,Z3319⟩⟩,⟨⟨(R Z904 u20 20),(R Z5103 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1735 u33 33),Z5531,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2661,Z6214,Z2661,Z2661⟩,Z3547⟩,⟨⟨Z1102,(R (R Z5211 u79 79) u96 96),Z1102,Z1102⟩,⟨(R u39 (R u35 Z1984 35) 39),(R Z5646 u112 112),(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨Z2840,Z6502,Z2840,Z2840⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3852,Z35,Z35⟩,⟨(R Z1147 u88 88),(R Z5241 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5693 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,Z6558,Z2878,Z2878⟩⟩,⟨⟨(R Z270 u8 8),(R Z4308 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,(R (R Z5347 u20 20) u112 112),Z1354,Z1354⟩,⟨(R u109 Z2316 109),Z5806,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6845,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),Z4652,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1497 93),(R Z5464 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z6038,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R Z7649 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z967,(R (R Z5133 u78 78) u112 112),Z967,Z967⟩,⟨(R u35 Z1826 35),Z5566,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2756,Z6370,Z2756,Z2756⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1174,(R (R Z5264 u79 79) u96 96),Z1174,Z1174⟩,⟨Z2158,(R (R Z5716 u96 96) u100 100),Z2158,Z2158⟩,⟨(R Z2970 u60 60),Z6632,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4377 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1382,(R (R (R Z5377 u20 20) u100 100) u112 112),Z1382,Z1382⟩,⟨(R u45 Z2333 45),Z5852,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z7009,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z5058 u78 78) u79 79),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1533 93),Z5493,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),Z6114,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7715,Z3462,Z3462⟩⟩,⟨⟨Z1019,(R Z5158 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1917 109),(R (R Z5598 u96 96) u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,Z6426,Z2777,Z2777⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4172 u78 78) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5298 u79 79) u112 112),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2199,(R (R Z5743 u96 96) u112 112),Z2199,Z2199⟩,⟨Z2997,Z6680,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4448,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R (R Z5411 u20 20) u112 112),Z1414,Z1414⟩,⟨(R u45 Z2394 45),Z5954,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3267 64),Z7285,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5084 u20 20) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5516 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),Z6158,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,Z7800,Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5188 u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1963,Z5621,Z1963,Z1963⟩,⟨Z2817,(R Z6470 u88 88),Z2817,Z2817⟩,Z3732⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4262 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1316,(R Z5321 u20 20),Z1316,Z1316⟩,⟨Z2247,(R Z5777 u100 100),Z2247,Z2247⟩,⟨Z3037,(R Z6806 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z510 u78 78),(R Z4548 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1476 29),Z5437,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2506 113),Z5998,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z7542,Z3325,Z3325⟩⟩,⟨⟨Z921,(R Z5109 u78 78),Z921,Z921⟩,⟨Z1756,(R Z5536 u96 96),Z1756,Z1756⟩,⟨(R u124 Z2669 124),Z6244,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3566⟩,⟨⟨Z1111,(R Z5216 u79 79),Z1111,Z1111⟩,⟨(R u39 Z2001 39),(R (R Z5653 u96 96) u100 100),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2846,Z6512,Z2846,Z2846⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31691 ok31691)
