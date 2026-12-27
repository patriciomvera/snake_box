import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s21069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785697394393132) (lf 57349) (lf 57349)) (node (lf 999903581552459918) (lf 7822284277342989189172) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115943859833552900) (lf 882806686598234144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 130307497500845)) (node (node (lf 79791760533807327459983364) (lf 864777994168942608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637717129) (lf 85221680873486) (lf 15637717129) (lf 15637717129)) (node (lf 1504253957554880526) (lf 129755660353606) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 139104060407996)) (node (node (lf 2214731785) (lf 8264852997332330070040) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 130855172530246) (lf 101716973625493) (lf 101716973625493)) (lf 53332287348761) (lf 3260711)) (node (node (lf 1253401) (lf 6641602572536254922782) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 6789068429939049660430) (lf 1564843) (lf 1564843)) (lf 15101296848) (lf 3449251))) (node (node (node (lf 1597587) (lf 864791194952532022) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 7896161326730020814902) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035945575462789314) (lf 15839395872) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16309182643)) (node (node (lf 9597722763) (lf 900815587817930768) (lf 9597722763) (lf 9597722763)) (node (lf 4094009381) (lf 130852286791700) (lf 4094009381) (lf 4094009381)) (lf 8929188018558074372242) (lf 3227907)) (node (node (lf 83418980840616371656237060) (lf 9298023787849274884120) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424633159703) (lf 7231754255613330292744) (lf 65424633159703) (lf 65424633159703)) (lf 1826971) (lf 3359035)) (node (node (lf 31338296188937) (lf 7822239229252087496734) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559213) (lf 936857583674245134) (lf 12953559213) (lf 12953559213)) (lf 1990851) (lf 94568939094032))) (node (node (node (lf 13221568645) (lf 963886881576763476) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 15838961787) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 127557308809252) (lf 114912455598217) (lf 114912455598217)) (lf 9298262528114529304756)) (node (node (lf 112710479093893) (lf 900825483422728208) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 135248185573408) (lf 131403384938639) (lf 131403384938639)) (lf 1098999269653364884) (lf 3293453)) (node (node (lf 6641530511650192507012) (lf 6641602571436743295004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 74772696530952) (lf 31339772813337) (lf 31339772813337)) (lf 15101305045) (lf 3375437)) (node (node (lf 1269787) (lf 7084360466799689891884) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 882786895388737556) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 734172511369134104))) (node (node (node (lf 4765048839) (lf 1008889885857349648) (lf 4765048839) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 1098963530357309448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249052438445024641036) (lf 114361558040632) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16577896681)) (node (node (lf 81604190059559036492267526) (lf 5829873772398985314328) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691405331) (lf 891813891691561016) (lf 3691405331) (lf 3691405331)) (lf 103367511432038389123694614) (lf 3522845)) (node (node (lf 87421443301523) (lf 9297978754052024352796) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515701) (lf 129751767580684) (lf 1515701) (lf 1515701)) (lf 778271) (lf 3391835)) (node (node (lf 846763051944411276) (lf 7896017207143898185774) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 114359275880470) (lf 106115624304824) (lf 106115624304824)) (lf 15503777959) (lf 1008895937198424092)))) (node (node (node (node (lf 1138821) (lf 918828892922937388) (lf 1138821) (lf 1138821)) (node (lf 35736342749213) (lf 8265042163909842763828) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571875973) (lf 891820483057057824) (lf 125907571875973) (lf 125907571875973)) (lf 1067481769849749676)) (node (node (lf 9740205143287027277828) (lf 1008893184392282128) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 127554490237064) (lf 114359612325902) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027423944) (lf 15570960472) (lf 14027423944) (lf 14027423944)) (lf 16510730462)) (node (node (lf 10134659219) (lf 6641611576436974796824) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 15973613723) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12691760790363645214744) (lf 3309873)) (node (node (lf 48929945346069) (lf 7895981169550786134046) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400987) (lf 7305586271203111387150) (lf 1400987) (lf 1400987)) (lf 843843) (lf 3416479))) (node (node (node (lf 1409359877) (lf 918839888039215168) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 8265042170506912530496) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035945575395639430) (lf 135255500439584) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549875)) (node (node (lf 1155085) (lf 1135002771930857488) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 114359612391446) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 51133264076869) (lf 3482023)) (node (node (lf 99516339626131) (lf 7896161310237346398232) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 1062926487000285192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 999920077649821850) (lf 3506491)) (node (node (lf 84626873552489231146975240) (lf 7822284265248361283614) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 114358739468302) (lf 12685058205) (lf 12685058205)) (lf 1876069) (lf 107214061027344))) (node (node (node (lf 11074183301) (lf 1135030264486920288) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 698140414741495816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 936859236700815496) (lf 1107999868549251108) (lf 936859236700815496) (lf 936859236700815496)) (lf 2023667)) (node (node (lf 918820095354028164) (lf 1008911876090232848) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 90170356072484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761367) (lf 3424531)) (node (node (lf 7822230220957683957892) (lf 7822194192156302082076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937331224) (lf 828737104132898824) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 14832804045) (lf 3359055)) (node (node (lf 1286299) (lf 7527136367765052981292) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 1098959680723746836) (lf 12819292319) (lf 12819292319)) (lf 7986798663) (lf 864780748853870616))) (node (node (node (lf 13355786375) (lf 783712100156669968) (lf 13355786375) (lf 13355786375)) (node (lf 11745419399) (lf 698140415009931276) (lf 11745419399) (lf 11745419399)) (node (lf 130306155323589) (lf 936857587298123844) (lf 130306155323589) (lf 130306155323589)) (lf 16510779624)) (node (node (lf 86871016292486) (lf 7379400274593406222360) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282388627) (lf 129754721378360) (lf 12282388627) (lf 12282388627)) (lf 122609976533143) (lf 3473695)) (node (node (lf 100615985504407) (lf 7896071240443822080028) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526425) (lf 1062940780920094732) (lf 12953526425) (lf 12953526425)) (lf 1827031) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 9297978763947629002798) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953551032) (lf 936849887629606934) (lf 12953551032) (lf 12953551032)) (lf 1908965) (lf 878297595452440606)))) (node (node (node (node (lf 1138823) (lf 878307492130979886) (lf 1138823) (lf 1138823)) (node (lf 53328528793625) (lf 9298113875234985246772) (lf 53328528793625) (lf 53328528793625)) (node (lf 8412634141899923931268) (lf 129755525972000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911023)) (node (node (lf 10268778629) (lf 864785690750451728) (lf 10268778629) (lf 10268778629)) (node (lf 3154485291) (lf 129752775114766) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 135255769612406) (lf 1728595) (lf 1728595)) (lf 135255903944894)) (node (node (lf 14161436819) (lf 7527082313574408159256) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 15839592603) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 680011) (lf 3408183)) (node (node (lf 48929945346057) (lf 7895990176750040891422) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389140541) (lf 9076473702282449567758) (lf 8389140541) (lf 8389140541)) (lf 1876131) (lf 3539325))) (node (node (node (lf 2483134469) (lf 963877535526600768) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 8265060184905422045248) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964745) (lf 936839992964333604) (lf 48933166964745) (lf 48933166964745)) (lf 16980549861)) (node (node (lf 42334217805837) (lf 954862082686615568) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 130852286808086) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 102762089264516544363790356) (lf 3211529)) (node (node (lf 99516339658901) (lf 6715326497336932417564) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 666607517547266056) (lf 105015642742935) (lf 105015642742935)) (lf 8389402717) (lf 3195205)) (node (node (lf 101715094462613) (lf 8265042151815214858270) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 1107963581578280974) (lf 16980091037) (lf 16980091037)) (lf 15906709733) (lf 109964249595920))) (node (node (node (lf 1006706695) (lf 783709901133381648) (lf 1006706695) (lf 1006706695)) (node (lf 15369412773) (lf 828747552714588168) (lf 15369412773) (lf 15369412773)) (node (lf 630859) (lf 7305793449980110340134) (lf 630859) (lf 630859)) (lf 2023639)) (node (node (lf 918828892453707908) (lf 954875276826345488) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 532527) (lf 882796796832153638) (lf 532527) (lf 532527)) (lf 65426915254295) (lf 3408153)) (node (node (lf 47830836387863) (lf 7084333436405832597532) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 1044943974328483848) (lf 12953526455) (lf 12953526455)) (lf 14832738461) (lf 3359063)) (node (node (lf 1286173) (lf 9298023798844391161900) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 7305793440084505690132) (lf 1564831) (lf 1564831)) (lf 16577798375) (lf 1135014318682636312))) (node (node (node (lf 11208417415) (lf 900805692213133328) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 891797947766325260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 114362363347012) (lf 130306155323533) (lf 130306155323533)) (lf 16376463544)) (node (node (lf 783713206178758790) (lf 8264843990133075312664) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 107762542116932) (lf 29140480991253) (lf 29140480991253)) (lf 1108007568553951382) (lf 3195173)) (node (node (lf 118209782161559) (lf 8265042150715703230492) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 891789697939456012) (lf 516147) (lf 516147)) (lf 6510321697) (lf 3473761)) (node (node (lf 86441664234464075638292494) (lf 8265006131814288850990) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1630403) (lf 127553415872534) (lf 1630403) (lf 1630403)) (lf 16040943819) (lf 878307491057238046)))) (node (node (node (node (lf 1204363) (lf 864790095440904244) (lf 1204363) (lf 1204363)) (node (lf 18143888220177) (lf 8265006136212335362102) (lf 18143888220177) (lf 18143888220177)) (node (lf 5839069255) (lf 108857557303328) (lf 5839069255) (lf 5839069255)) (lf 16443662547)) (node (node (lf 900803497552822404) (lf 963864884028997648) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452171) (lf 891797948303196180) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 135255904059510) (lf 16309199059) (lf 16309199059)) (lf 794689)) (node (node (lf 46731190542357) (lf 7527136356769936703512) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 134156257550452) (lf 31339772698647) (lf 31339772698647)) (lf 1810635) (lf 3178809)) (node (node (lf 48930482233365) (lf 7896017198347805163550) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094009373) (lf 936838891976294414) (lf 4094009373) (lf 4094009373)) (lf 1892515) (lf 89620666875920))) (node (node (node (lf 4630814725) (lf 1135014321366990912) (lf 4630814725) (lf 4630814725)) (node (lf 1351843) (lf 9298113881832055013440) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 936857585150640164) (lf 128107132035271) (lf 128107132035271)) (lf 16443547829)) (node (node (lf 95118293049483) (lf 918834384642424848) (lf 95118293049483) (lf 95118293049483)) (node (lf 34637770711055) (lf 10402594848) (lf 34637770711055) (lf 34637770711055)) (lf 121510330671253) (lf 3326217)) (node (node (lf 99516339626117) (lf 7895918118056491204636) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 828737101985218568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 3211591)) (node (node (lf 101165338640532) (lf 7896161313535881281566) (lf 101165338640532) (lf 101165338640532)) (node (lf 4228309039) (lf 675621313871790100) (lf 4228309039) (lf 4228309039)) (lf 16443613413) (lf 123156241842192))) (node (node (node (lf 1543626759) (lf 900803493189845008) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 85221278679048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 129753512869926) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577650871)) (node (node (lf 2080514063) (lf 1135023662652096528) (lf 2080514063) (lf 2080514063)) (node (lf 368657) (lf 127554490163238) (lf 368657) (lf 368657)) (lf 65426780905495) (lf 3391773)) (node (node (lf 47832447049751) (lf 9297969746852769595420) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 1108015259832991752) (lf 12953526453) (lf 12953526453)) (lf 794719) (lf 3539287)) (node (node (lf 85837127663781805736280076) (lf 8265105209906579554348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532537) (lf 1099008061383540756) (lf 532537) (lf 532537)) (lf 16040911047) (lf 878296495806578716))) (node (node (node (lf 1122313) (lf 1134992876326060048) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 129752775098380) (lf 15637880999) (lf 15637880999)) (node (lf 8707854109071898132620) (lf 1108015263859523652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664527069)) (node (node (lf 1140973577) (lf 7084261376612771282968) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 114362498113606) (lf 64324987297813) (lf 64324987297813)) (lf 53332287348821) (lf 3326245)) (node (node (lf 7896026205551489900690) (lf 9298077833243826683932) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 127552744783884) (lf 1548467) (lf 1548467)) (lf 123709958095056) (lf 3252619)) (node (node (lf 122606218043535) (lf 7822239241346715402292) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734412161093) (lf 1108015260772515862) (lf 46734412161093) (lf 46734412161093)) (lf 139104127639725) (lf 1008895937332641822))))) (node (node (node (node (node (lf 155653) (lf 878307491996762156) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 7896071253637961613364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 891813885987192864) (lf 117111747322053) (lf 117111747322053)) (lf 139104127393965)) (node (node (lf 9740205138888510980100) (lf 900806791724777488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880969) (lf 747682759824424974) (lf 15637880969) (lf 15637880969)) (node (lf 183624750678030) (lf 130855171981382) (lf 183624750678030) (lf 183624750678030)) (lf 1139544861982818492)) (node (node (lf 10035172900632860393480) (lf 9297870665461944008728) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 13959913560) (lf 134702591025301) (lf 134702591025301)) (lf 48934106505241) (lf 3309863)) (node (node (lf 18143619768341) (lf 7084324430306089467934) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564827) (lf 666610816082149390) (lf 1564827) (lf 1564827)) (lf 843877) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 878307492667850806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 7527172407557188288576) (lf 53330676293661) (lf 53330676293661)) (node (lf 963880284776317062) (lf 135253889826848) (lf 963880284776317062) (lf 963880284776317062)) (lf 1108019665060905138)) (node (node (lf 13624254603) (lf 918829986595848208) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 1098963531162615828) (lf 3020201997) (lf 3020201997)) (lf 1744981) (lf 3293443)) (node (node (lf 86321931657363) (lf 7822338305145354944536) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 7305541231908302716936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 3391803)) (node (node (lf 48930482233353) (lf 9297978755151535980574) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559197) (lf 891790797451083790) (lf 12953559197) (lf 12953559197)) (lf 1990819) (lf 94562496643088))) (node (node (node (lf 10000375941) (lf 1135023665269669972) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 698134917183275016) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595131529) (lf 129756332064804) (lf 128106595131529) (lf 128106595131529)) (lf 2023543)) (node (node (lf 112711552835717) (lf 918839882200645648) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780147877691534) (lf 882795697320525860) (lf 855780147877691534) (lf 855780147877691534)) (lf 1098995421161226388) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 6715389547731715719196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 129751499145224) (lf 35737953558553) (lf 35737953558553)) (lf 15101305037) (lf 3391821)) (node (node (lf 237595) (lf 7084369473998944649260) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 81369766297620) (lf 12953575583) (lf 12953575583)) (lf 15369543845) (lf 734173610880778264))) (node (node (node (lf 9597689991) (lf 1134990677302771728) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 1107970729612066824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495245658989871116) (lf 129754720829496) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 16577896633)) (node (node (lf 96217938911371) (lf 6346382606463792283672) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 114361558589496) (lf 12282405043) (lf 12282405043)) (lf 135804116164807) (lf 3359007)) (node (node (lf 100615582834835) (lf 7379562406379015110684) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 1107962482066194444) (lf 12416622745) (lf 12416622745)) (lf 15101321431) (lf 3473755)) (node (node (lf 990878240020267148) (lf 9297969756748374245422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 82469277925398) (lf 106115624304824) (lf 106115624304824)) (lf 15638257865) (lf 1008913529384468508)))) (node (node (node (node (lf 1204357) (lf 918841537910636588) (lf 1204357) (lf 1204357)) (node (lf 53328528793629) (lf 7896125296833490157620) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377247941) (lf 114362363183136) (lf 125908377247941) (lf 125908377247941)) (lf 1135037413930401964)) (node (node (lf 10268778631) (lf 1134993975837704208) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279761125512) (lf 114358739755022) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15034097868) (lf 15839395928) (lf 15034097868) (lf 15034097868)) (lf 16510730430)) (node (node (lf 12013707411) (lf 7084333434206809341976) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 15570526296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12691792317210438467608) (lf 3424565)) (node (node (lf 18143619768329) (lf 9297933719155262193694) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295240175770) (lf 936831195394785294) (lf 855787295240175770) (lf 855787295240175770)) (lf 1892581) (lf 3441021))) (node (node (node (lf 2483101701) (lf 918841539252813888) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 9298059838636526469184) (lf 53330676293649) (lf 53330676293649)) (node (lf 1646665) (lf 135255768875040) (lf 1646665) (lf 1646665)) (lf 16443662549)) (node (node (lf 24740957921293) (lf 864790088797028368) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 85222218203158) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 64327403610181) (lf 3514795)) (node (node (lf 117108525670547) (lf 9298167903037351002136) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 5534689829625983565832) (lf 101717107859607) (lf 101717107859607)) (lf 1810525) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 7896071241543333707806) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 130855843512334) (lf 16980091061) (lf 16980091061)) (lf 7852564549) (lf 107214597963792))) (node (node (node (lf 13221666949) (lf 702645106632753168) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 85221278220296) (lf 12148121765) (lf 12148121765)) (node (lf 8560226109437932765320) (lf 129753378652196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880279)) (node (node (lf 918828891447050372) (lf 1135012667535654928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3154485265) (lf 127554355945508) (lf 3154485265) (lf 3154485265)) (lf 48934106587207) (lf 3277077)) (node (node (lf 7822230220957885309060) (lf 7895981168451274506268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405158271937314840) (lf 936856483759947784) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 16980353237) (lf 3457359)) (node (node (lf 1302683) (lf 7822284272944942678060) (lf 1302683) (lf 1302683)) (node (lf 1564855) (lf 1107966880112705556) (lf 1564855) (lf 1564855)) (lf 7986798631) (lf 878307490654584856))) (node (node (node (lf 10134610055) (lf 810733698323546128) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 85221546655756) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 1044943978355015748) (lf 114912724033677) (lf 114912724033677)) (lf 135256306679992)) (node (node (lf 95667109314694) (lf 7526974227183351070744) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308953267) (lf 130854233006136) (lf 16308953267) (lf 16308953267)) (lf 135804116066455) (lf 3522847)) (node (node (lf 118208171548823) (lf 8265006121918684200988) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515673) (lf 1062950676524892172) (lf 1515673) (lf 1515673)) (lf 14967038111) (lf 3375457)) (node (node (lf 1302559) (lf 7527136368864564609070) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 828744800714293270) (lf 565315) (lf 565315)) (lf 1908937) (lf 878300893987373086)))) (node (node (node (node (lf 1204359) (lf 900815587817930787) (lf 1204359) (lf 1204359)) (node (lf 35736342749201) (lf 9298167918430513791028) (lf 35736342749201) (lf 35736342749201)) (node (lf 8412670170696942895236) (lf 1098986069003108384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407344877742)) (node (node (lf 110511187370117) (lf 900814488306286608) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745468587) (lf 130852286742542) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 134156257230936) (lf 5839167571) (lf 5839167571)) (lf 1024097)) (node (node (lf 7748434236364146507923) (lf 7896017195049270280216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 15973810331) (lf 1499191) (lf 1499191)) (lf 104576584825608356753915930) (lf 3424567)) (node (node (lf 48932092846103) (lf 9297942726354516951070) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 114358739009550) (lf 4094074925) (lf 4094074925)) (lf 1925351) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1008911880586788928) (lf 4630618117) (lf 4630618117)) (node (lf 87046201075363972785569808) (lf 9298077853035035983936) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933166948361) (lf 936849888569131044) (lf 48933166948361) (lf 48933166948361)) (lf 16980549845)) (node (node (lf 80999653353768227677749252) (lf 1008905279020367888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 90170355646496) (lf 1433647) (lf 1433647)) (lf 102762974726248130400632852) (lf 3227913)) (node (node (lf 117108525703317) (lf 7084261378811794538524) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 675614713043927048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 3293509)) (node (node (lf 101715094462601) (lf 9298059819944828796958) (lf 101715094462601) (lf 101715094462601)) (node (lf 9298023808193998979228) (lf 1108015260235644942) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443580645) (lf 112163272884240))) (node (node (node (lf 1543577607) (lf 810731499300257808) (lf 1543577607) (lf 1543577607)) (node (lf 15369281669) (lf 882790748243132424) (lf 15369281669) (lf 15369281669)) (node (lf 614411) (lf 891803991590617126) (lf 614411) (lf 614411)) (lf 2023607)) (node (node (lf 1171471) (lf 1008918473160097808) (lf 1171471) (lf 1171471)) (node (lf 385041) (lf 891803996086911014) (lf 385041) (lf 385041)) (lf 65426781003847) (lf 3424537)) (node (node (lf 47832447000599) (lf 6715425576528734748700) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 114358336815112) (lf 12953526455) (lf 12953526455)) (lf 16980353181) (lf 3424599)) (node (node (lf 18143888187405) (lf 7822320301741961707564) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1044943975133790228) (lf 1581121) (lf 1581121)) (lf 15638257863) (lf 734173611149213724))) (node (node (node (lf 13355901063) (lf 918820090991050768) (lf 13355901063) (lf 13355901063)) (node (lf 11208532105) (lf 114359612309516) (lf 11208532105) (lf 11208532105)) (node (lf 121509793800333) (lf 127557309071428) (lf 121509793800333) (lf 121509793800333)) (lf 1024123)) (node (node (lf 9346855575561) (lf 9297861658262689251352) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 127556503429188) (lf 31339638464533) (lf 31339638464533)) (lf 1108003719927611542) (lf 3227941)) (node (node (lf 118208171532435) (lf 9298059818845317169180) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 1044943974596919308) (lf 1007679) (lf 1007679)) (lf 6510288929) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 9298023799943902789678) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 1098960780235833366) (lf 1663171) (lf 1663171)) (lf 16040943787) (lf 900827138461597726)))) (node (node (node (node (lf 1335435) (lf 878307492533633076) (lf 1335435) (lf 1335435)) (node (lf 35736342732825) (lf 9298023804341949300790) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821732469624815622) (lf 127556636950560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443662515)) (node (node (lf 1006739467) (lf 1008900880973791248) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 114359612375060) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 1108019664590389364) (lf 14295916691) (lf 14295916691)) (lf 3162371)) (node (node (lf 46732801155093) (lf 7822284261949826400280) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 135255768875035) (lf 65424767508519) (lf 65424767508519)) (lf 1810587) (lf 3211577)) (node (node (lf 31337759285257) (lf 9297969747952281223198) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 738668410120208398) (lf 8389107757) (lf 8389107757)) (lf 1990891) (lf 107212852920336))) (node (node (node (lf 9463472261) (lf 954873085252239432) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 8265105220901695832128) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 891802892078989348) (lf 114912455614601) (lf 114912455614601)) (lf 16443416757)) (node (node (lf 112710479093899) (lf 963870381587218448) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 15570526240) (lf 131403384971431) (lf 131403384971431)) (lf 134704470204565) (lf 3457291)) (node (node (lf 117108525670533) (lf 8264852999531353325596) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 882780298318970888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 3260743)) (node (node (lf 828746454143238280) (lf 7084333445201925619756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 1062931985363812372) (lf 4228309023) (lf 4228309023)) (lf 15906676933) (lf 123158389325840))) (node (node (node (lf 2617368583) (lf 918817891967762448) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 127553751810056) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1108015261846257702) (lf 1679437) (lf 1679437)) (lf 16577880279)) (node (node (lf 3154255887) (lf 1008923970718318608) (lf 3154255887) (lf 3154255887)) (node (lf 532497) (lf 129753513418790) (lf 532497) (lf 532497)) (lf 103366625961301253300994070) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 7084369465202851627036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288703129) (lf 666609716570521612) (lf 106115288703129) (lf 106115288703129)) (lf 6510338079) (lf 3178841)) (node (node (lf 85837127663780156267462668) (lf 7084360467899201519662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543137) (lf 1108015260638298132) (lf 4362543137) (lf 4362543137)) (lf 16040911015) (lf 864780749122306076))) (node (node (node (lf 13745036271621) (lf 774706000279355408) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637733513) (lf 130852286726156) (lf 15637733513) (lf 15637733513)) (node (lf 8707854107422429315212) (lf 114362497564742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104597410012)) (node (node (lf 2214731791) (lf 7526983234382605828120) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 108862053744710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 48934106603593) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 7896161312436369653788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 129757942480908) (lf 1548459) (lf 1548459)) (lf 15101313244) (lf 3277175)) (node (node (lf 855771350710796430) (lf 7896026217641687826484) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926090784102505085681668) (lf 114360215437344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130307900154029) (lf 1008913529518686238))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900814494413422636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 8265006135112823734324) (lf 18144022470681) (lf 18144022470681)) (node (lf 125907840344261) (lf 101160975794208) (lf 125907840344261) (lf 125907840344261)) (lf 1135037413930598604)) (node (node (lf 9740205143286557491204) (lf 918821190502694928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166211170440) (lf 882790748645785614) (lf 101166211170440) (lf 101166211170440)) (node (lf 183624750645262) (lf 129757942956102) (lf 183624750645262) (lf 183624750645262)) (lf 16577847519)) (node (node (lf 1543675923) (lf 7084324427007554584600) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 15570960539) (lf 134702859460757) (lf 134702859460757)) (lf 53332287332425) (lf 3326247)) (node (node (lf 13745439023113) (lf 7527046288075924013086) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 675618011578810382) (lf 1466539) (lf 1466539)) (lf 942181) (lf 3219847))) (node (node (node (lf 1089541) (lf 963877534855512118) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 7822320312737077985344) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035937878814244998) (lf 15838412832) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2007157)) (node (node (lf 13624270987) (lf 963865983540641808) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 85222217744406) (lf 130303739076749) (lf 130303739076749)) (lf 48933972369477) (lf 3350935)) (node (node (lf 99516071190675) (lf 7896125281440327368728) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 936825697433911304) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728667) (lf 3440955)) (node (node (lf 48932092911641) (lf 7379562407478526738462) (lf 48932092911641) (lf 48932092911641)) (node (lf 16980123837) (lf 1044943974731137038) (lf 16980123837) (lf 16980123837)) (lf 1597603) (lf 107213926793232))) (node (node (node (lf 11074117765) (lf 1135024766928781398) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 698136016694919176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107132035209) (lf 130855843692580) (lf 128107132035209) (lf 128107132035209)) (lf 1684411689229664342)) (node (node (lf 112711552966797) (lf 954868679756480528) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664260774) (lf 891802896575283236) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9003002017000365523092) (lf 3408145)) (node (node (lf 7822230220957885309074) (lf 7084324429206577840156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 1107960283042938888) (lf 35737953542169) (lf 35737953542169)) (lf 16980386013) (lf 3457357)) (node (node (lf 253979) (lf 7527091331768779194412) (lf 253979) (lf 253979)) (node (lf 1581247) (lf 127553281196052) (lf 1581247) (lf 1581247)) (lf 9003074085041038983332) (lf 878288798956634136))) (node (node (node (lf 10134560903) (lf 711654505045000208) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 698136016963354636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 130854232457272) (lf 114912724082829) (lf 114912724082829)) (lf 16577798329)) (node (node (lf 96217938911367) (lf 6715317487938654404632) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 101165472350264) (lf 12148170899) (lf 12148170899)) (lf 135804116164759) (lf 3408159)) (node (node (lf 118207768879251) (lf 7527136358968959959068) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 936838891842076684) (lf 12953526425) (lf 12953526425)) (lf 1843423) (lf 3490139)) (node (node (lf 990895282651873428) (lf 7084369475098456277038) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953567420) (lf 1107967979624333334) (lf 12953567420) (lf 12953567420)) (lf 1908967) (lf 1134996726765027356)))) (node (node (node (node (lf 1335429) (lf 963864889196724268) (lf 1335429) (lf 1335429)) (node (lf 18144022437905) (lf 9298077846437966217268) (lf 18144022437905) (lf 18144022437905)) (node (lf 117111747289221) (lf 107758045659168) (lf 117111747289221) (lf 117111747289221)) (lf 1135037413527748780)) (node (node (lf 110511187370119) (lf 783720896249823248) (lf 110511187370119) (lf 110511187370119)) (node (lf 127555698213000) (lf 85221681332238) (lf 127555698213000) (lf 127555698213000)) (node (lf 15034097864) (lf 134154378182744) (lf 15034097864) (lf 15034097864)) (lf 16510599358)) (node (node (lf 12013723795) (lf 7895990173451506008088) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 15838961752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761939) (lf 3522869)) (node (node (lf 48930482233367) (lf 6641611579735509680158) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362575925) (lf 675618015336906766) (lf 4362575925) (lf 4362575925)) (lf 1925349) (lf 3473789))) (node (node (node (lf 4630585349) (lf 954868685058244672) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 7822338327135587500096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166964805) (lf 135255903092768) (lf 48933166964805) (lf 48933166964805)) (lf 16443662517)) (node (node (lf 42333143965709) (lf 900818886352863248) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 127553751924758) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 48933972254741) (lf 3547567)) (node (node (lf 117110136283283) (lf 6346391615862070296604) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 666607513789169672) (lf 100617327796375) (lf 100617327796375)) (lf 6510321749) (lf 3547567)) (node (node (lf 84628054252200188107210760) (lf 8265006123018195828766) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 1098992667818098702) (lf 12684992669) (lf 12684992669)) (lf 7852564517) (lf 105564055535632))) (node (node (node (lf 13221798021) (lf 711652306021711888) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 738675560167014408) (lf 11611185285) (lf 11611185285)) (node (lf 1044945627757707400) (lf 130852890279972) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880247)) (node (node (lf 918828892453707914) (lf 963880277192015888) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 385069) (lf 129753379201060) (lf 385069) (lf 385069)) (lf 65426915254343) (lf 3277079)) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 1044942874816839688) (lf 101717107974297) (lf 101717107974297)) (lf 14832803997) (lf 3391829)) (node (node (lf 1269907) (lf 7896071249239915102252) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 936838892378947604) (lf 12819226783) (lf 12819226783)) (lf 6912794663) (lf 954870333587488792))) (node (node (node (lf 11208351879) (lf 819740897712504848) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 747682759690207244) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306960662733) (lf 1062958376864497732) (lf 130306960662733) (lf 130306960662733)) (lf 16510779576)) (node (node (lf 95668115988618) (lf 7822122132363240767512) (lf 95668115988618) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 891820488761327684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108007568553951430) (lf 3244321)) (node (node (lf 100615582834823) (lf 9298023790048298139676) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 7305793435686459179020) (lf 516157) (lf 516157)) (lf 1826975) (lf 3408225)) (node (node (lf 18144022421519) (lf 7822284274044454305838) (lf 18144022421519) (lf 18144022421519)) (node (lf 581699) (lf 7305793441184017317910) (lf 581699) (lf 581699)) (lf 16040960235) (lf 878301993499017246)))) (node (node (node (node (lf 1335431) (lf 900815593925050414) (lf 1335431) (lf 1335431)) (node (lf 53328528793617) (lf 7527136373262611120182) (lf 53328528793617) (lf 53328528793617)) (node (lf 8412670172895966150788) (lf 1107993268392067104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986913395)) (node (node (lf 13490004101) (lf 918828887084204048) (lf 13490004101) (lf 13490004101)) (node (lf 11611234443) (lf 85222083526676) (lf 11611234443) (lf 11611234443)) (node (lf 5839151123) (lf 135255768875096) (lf 5839151123) (lf 5839151123)) (lf 1024065)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 134155989114996) (lf 31339772796967) (lf 31339772796967)) (lf 1827037) (lf 3473719)) (node (node (lf 18143619751945) (lf 7084360459103108497438) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074909) (lf 78071231414286) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 89620398407696))) (node (node (node (lf 2483200005) (lf 1008913531800387648) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 7896161332227578953792) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 7305793448880598712356) (lf 128106595147973) (lf 128106595147973)) (lf 16980549813)) (node (node (lf 81000833945388945089052676) (lf 1135006070465789968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154436111) (lf 107762541953056) (lf 3154436111) (lf 3154436111)) (lf 117112149942421) (lf 3260681)) (node (node (lf 99516071190661) (lf 7526983236581629083676) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 6789077433839769534472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820749) (lf 3342661)) (node (node (lf 101715094446217) (lf 7896125284738862252062) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 675621310113693716) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 116561319460880))) (node (node (node (lf 2617319431) (lf 819738698689216528) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 891797947497889800) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 1044943976341749798) (lf 15772262603) (lf 15772262603)) (lf 16577781975)) (node (node (lf 1140973579) (lf 1135019264605519888) (lf 1140973579) (lf 1140973579)) (node (lf 4362444817) (lf 114360350629926) (lf 4362444817) (lf 4362444817)) (lf 47834326425623) (lf 3522841)) (node (node (lf 30238650327059) (lf 7084360458003596869660) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515703) (lf 127552476348424) (lf 1515703) (lf 1515703)) (lf 1826911) (lf 3473751)) (node (node (lf 85837127537679366701088780) (lf 7822338316140471222316) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222010401) (lf 114359142121492) (lf 35738222010401) (lf 35738222010401)) (lf 15638257831) (lf 878288799225069596))) (node (node (node (lf 13356032135) (lf 954848888546885648) (lf 13356032135) (lf 13356032135)) (node (lf 15637733541) (lf 114358605537292) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 127556502880324) (lf 130305886822541) (lf 130305886822541)) (lf 2072701)) (node (node (lf 1140973581) (lf 6641539518842936737816) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864357) (lf 129755526684740) (lf 64325255864357) (lf 64325255864357)) (lf 1108007568553853078) (lf 3260709)) (node (node (lf 6715326495144419672198) (lf 7822338307344378200092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 1062958373106401292) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 12986944728738600517664) (lf 3285391)) (node (node (lf 86441664369572614550798350) (lf 7896125293534955274286) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 129757942562838) (lf 1728707) (lf 1728707)) (lf 1071986469458493610) (lf 954870333990141982)))) (node (node (node (node (lf 1597579) (lf 900827139937992756) (lf 1597579) (lf 1597579)) (node (lf 53328528777241) (lf 7896125297933001785398) (lf 53328528777241) (lf 53328528777241)) (node (lf 118210990497927) (lf 1107994367903711264) (lf 118210990497927) (lf 118210990497927)) (lf 16577880275)) (node (node (lf 5033517067) (lf 1135001672419213328) (lf 5033517067) (lf 5033517067)) (node (lf 1417261) (lf 127553751908372) (lf 1417261) (lf 1417261)) (lf 16309215443) (lf 3195139)) (node (node (lf 46732801187861) (lf 7896071238244798824472) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 135255769178230) (lf 30239992635415) (lf 30239992635415)) (lf 1827027) (lf 3277113)) (node (node (lf 48929945329673) (lf 7084369466302363254814) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107741) (lf 828740402667782158) (lf 8389107741) (lf 8389107741)) (lf 1925315) (lf 89620801110032))) (node (node (node (lf 10000343173) (lf 1135017070347386952) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 9298122889031309770816) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 1044943976207532068) (lf 128106595147913) (lf 128106595147913)) (lf 139104664461493)) (node (node (lf 112711552835723) (lf 1008906378532012048) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971407) (lf 15838961696) (lf 131403384971407) (lf 131403384971407)) (lf 1098999269653364932) (lf 3195149)) (node (node (lf 117110136348821) (lf 9297870667660967264284) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 891787497707929608) (lf 1515577) (lf 1515577)) (lf 6241755165) (lf 3293511)) (node (node (lf 101165338640520) (lf 8264925065921484406828) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228243487) (lf 9002686729286012026900) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 138549404860432))) (node (node (node (lf 2617434119) (lf 954846689523597328) (lf 2617434119) (lf 2617434119)) (node (lf 56628540203047) (lf 129752775065608) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 7305793459875714990136) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975)) (node (node (lf 25840603750411) (lf 1135024762163740688) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369129474180087824) (lf 130853025046566) (lf 1369129474180087824) (lf 1369129474180087824)) (lf 103367511432038939215151126) (lf 3473693)) (node (node (lf 84023517546404981246148614) (lf 7822239228152575868956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 1044917586317459468) (lf 12953526453) (lf 12953526453)) (lf 778327) (lf 3342681)) (node (node (lf 103914386137229) (lf 7527082325669036064814) (lf 103914386137229) (lf 103914386137229)) (node (lf 532513) (lf 828744798566613014) (lf 532513) (lf 532513)) (lf 16577781959) (lf 878307490923020316))) (node (node (node (lf 40133852274697) (lf 783713199668314128) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416491657) (lf 698139315632504846) (lf 12416491657) (lf 12416491657)) (node (lf 5033746447) (lf 127557309087814) (lf 5033746447) (lf 5033746447)) (lf 139104597409980)) (node (node (lf 1140957193) (lf 7822131139562495524888) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 127556637646918) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 48934106603545) (lf 3211559)) (node (node (lf 7896026205551489900678) (lf 9298113862040845713436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 1108015260101427212) (lf 1548443) (lf 1548443)) (lf 123709958095056) (lf 3309943)) (node (node (lf 999886538786652302) (lf 9297978767246163886132) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 1107975676205760544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127590605) (lf 1135014319085289502))))) (node (node (node (node (node (lf 1106053) (lf 900827139401121836) (lf 1106053) (lf 1106053)) (node (lf 18144022470673) (lf 9298023803242437673012) (lf 18144022470673) (lf 18144022470673)) (node (lf 125908377215173) (lf 1107986671322202144) (lf 125908377215173) (lf 125908377215173)) (lf 1135037413930598572)) (node (node (lf 9740205143287027277830) (lf 963857187447488528) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127555698213028) (lf 891797947900542990) (lf 127555698213028) (lf 127555698213028)) (node (lf 123709085556937) (lf 1108015263993741382) (lf 123709085556937) (lf 123709085556937)) (lf 16577847487)) (node (node (lf 82814444134824463330082835) (lf 7895981166252251250712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 15839395995) (lf 134702322458773) (lf 134702322458773)) (lf 53332287332377) (lf 3244337)) (node (node (lf 31337759301653) (lf 7822194193255813709854) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 6789077437138304417806) (lf 1466523) (lf 1466523)) (lf 827427) (lf 3375485))) (node (node (node (lf 872488965) (lf 900827140743299136) (lf 872488965) (lf 872488965)) (node (lf 53328528744465) (lf 7896107289032050409536) (lf 53328528744465) (lf 53328528744465)) (node (lf 8486466154191170060422) (lf 135247849783328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727329169461)) (node (node (lf 7453250302387237781643) (lf 1008901980485435408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 747682760361295894) (lf 846771849111306380) (lf 846771849111306380)) (lf 64327135158293) (lf 3449251)) (node (node (lf 117108257235091) (lf 9298077831044803428376) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 630578720528236552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1663131) (lf 3473723)) (node (node (lf 48932092846089) (lf 7527136360068471586846) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 9076689875064563744782) (lf 12685058221) (lf 12685058221)) (lf 8929278100447367282850) (lf 95668450738192))) (node (node (node (lf 13221601413) (lf 1135030262339436640) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 698139315229851656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044949476249747652) (lf 1098992669294493732) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13798700558169410289718)) (node (node (lf 774704907278172292) (lf 963875879145439248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 114360216412196) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1098999269653250196) (lf 3358995)) (node (node (lf 7822230218758660702340) (lf 7527046286976412385308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405154423445291032) (lf 936838891573641224) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15101304989) (lf 3539277)) (node (node (lf 221203) (lf 7822239236948668891180) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 129752304451604) (lf 12819292335) (lf 12819292335)) (lf 1892455) (lf 878301993096364056))) (node (node (node (lf 11208302727) (lf 774704900767711248) (lf 11208302727) (lf 11208302727)) (node (lf 12282355879) (lf 698139315498287116) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1108015263054217272) (lf 112713566560397) (lf 112713566560397)) (lf 16443580601)) (node (node (lf 783713206178758790) (lf 7084252369413516525592) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 127555698122808) (lf 16308936883) (lf 16308936883)) (lf 135804653068487) (lf 3440927)) (node (node (lf 87421443301511) (lf 7822284264148849655836) (lf 87421443301511) (lf 87421443301511)) (node (lf 1581241) (lf 1062939681408450572) (lf 1581241) (lf 1581241)) (lf 15101321375) (lf 3539291)) (node (node (lf 990895282651873420) (lf 7896026214343152943150) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953567416) (lf 936838892513165334) (lf 12953567416) (lf 12953567416)) (lf 15638241481) (lf 1135014318951071772)))) (node (node (node (node (lf 1597573) (lf 864786796906020910) (lf 1597573) (lf 1597573)) (node (lf 35736342749209) (lf 7896161325630509187124) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172896167502018) (lf 127556502716448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943791)) (node (node (lf 13490004103) (lf 810742494416699408) (lf 13490004103) (lf 13490004103)) (node (lf 127555698196616) (lf 127553751859214) (lf 127555698196616) (lf 127555698196616)) (node (lf 123159329734856) (lf 135253889826904) (lf 123159329734856) (lf 123159329734856)) (lf 15973728446)) (node (node (lf 14161207443) (lf 7084360455804573614104) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 15973179480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761931) (lf 3359031)) (node (node (lf 31337759301641) (lf 7084333437505344225310) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 1044917586451677198) (lf 4362575901) (lf 4362575901)) (lf 1876163) (lf 3506557))) (node (node (node (lf 1409392645) (lf 954870336271843392) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 7896125303430559924288) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 1108019656671526944) (lf 40136939708425) (lf 40136939708425)) (lf 139104664576181)) (node (node (lf 42334217707533) (lf 918833285130780688) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 129752775180310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 64327403610133) (lf 3178761)) (node (node (lf 86321931657349) (lf 6641539521041959993372) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 6789068426640514777096) (lf 135801968418967) (lf 135801968418967)) (lf 6510321741) (lf 3178821)) (node (node (lf 84122774184073) (lf 9298023791147809767454) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 127552879001614) (lf 16980091053) (lf 16980091053)) (lf 6778560549) (lf 107215269134352))) (node (node (node (lf 1105927) (lf 774702701744422928) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 747682759421771784) (lf 15369347237) (lf 15369347237)) (node (lf 1044949476249731208) (lf 1108015261712039972) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023655)) (node (node (lf 7527046286980775231620) (lf 1008916274136809488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362461201) (lf 130852890828836) (lf 4362461201) (lf 4362461201)) (lf 48934106488855) (lf 3326231)) (node (node (lf 30238650343447) (lf 9297933718055750565916) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 936857583271591944) (lf 12416639157) (lf 12416639157)) (lf 16980353229) (lf 3539285)) (node (node (lf 1269899) (lf 8265006130714777223212) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 828743701202665492) (lf 1564847) (lf 1564847)) (lf 16040927463) (lf 963877532842246168))) (node (node (node (lf 13355835527) (lf 864776894657298448) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 882790748511567884) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301325) (lf 1071965576119238724) (lf 121510062301325) (lf 121510062301325)) (lf 16510681272)) (node (node (lf 95668115988614) (lf 7895909108658213191704) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482805) (lf 114362363895876) (lf 1482805) (lf 1482805)) (lf 999917328870719638) (lf 3178789)) (node (node (lf 118207768879239) (lf 7822320292945868685340) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007677) (lf 1062957273594757132) (lf 1007677) (lf 1007677)) (lf 1843297) (lf 3440993)) (node (node (lf 86440483642843358226989070) (lf 7896071250339426730030) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1614019) (lf 1044943975268007958) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 864780749256523806)))) (node (node (node (node (lf 1597575) (lf 900815587818102830) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 7896071254737473241142) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 114362497417248) (lf 1630279) (lf 1630279)) (lf 16577896691)) (node (node (lf 13490135177) (lf 954857684640038928) (lf 13490135177) (lf 13490135177)) (node (lf 15772000427) (lf 738675560972320788) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 135255769809014) (lf 14430150867) (lf 14430150867)) (lf 8389402689)) (node (node (lf 29139004497941) (lf 7379562404179991855128) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930791) (lf 135255500742774) (lf 34638441930791) (lf 34638441930791)) (lf 1810643) (lf 3506487)) (node (node (lf 31338296188949) (lf 7822230222052832739358) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389107765) (lf 1107963581577822222) (lf 8389107765) (lf 8389107765)) (lf 1892547) (lf 107212584452112))) (node (node (node (lf 4630683653) (lf 1135012670153392192) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 8265096213702441074752) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 936856485638996004) (lf 110514274869385) (lf 110514274869385)) (lf 16443547861)) (node (node (lf 81000834017446539126980612) (lf 864791188308672528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 13959913504) (lf 25841409253391) (lf 25841409253391)) (lf 134704470319253) (lf 3293449)) (node (node (lf 117110136316053) (lf 7822131141761518780444) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 675614716802023432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 3162439)) (node (node (lf 84122707067016) (lf 9298077834343338311710) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592287) (lf 6789077440436839301140) (lf 4362592287) (lf 4362592287)) (lf 15638241445) (lf 117660831105040))) (node (node (node (lf 4764803079) (lf 864774695634010128) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 114359612276744) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 114360350081062) (lf 13758980235) (lf 13758980235)) (lf 16577781943)) (node (node (lf 25840603766799) (lf 1008922871206674448) (lf 25840603766799) (lf 25840603766799)) (node (lf 532525) (lf 91269867700262) (lf 532525) (lf 532525)) (lf 52232641372183) (lf 3375389)) (node (node (lf 47832446984211) (lf 7896017197248293535772) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639129) (lf 129757942448136) (lf 12416639129) (lf 12416639129)) (lf 6510338135) (lf 3490135)) (node (node (lf 85837127663781805736280084) (lf 7896125292435443646508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543137) (lf 1098959680724205588) (lf 4362543137) (lf 4362543137)) (lf 16577847527) (lf 774708756574732316))) (node (node (node (lf 7305658333200028598407) (lf 1008892084880637968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416508041) (lf 127553751842828) (lf 12416508041) (lf 12416508041)) (node (lf 8117504253868195217548) (lf 129755526135876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 14020088513050675216444)) (node (node (lf 18143082831881) (lf 6715326495137909162008) (lf 18143082831881) (lf 18143082831881)) (node (lf 64325255864341) (lf 130855038312516) (lf 64325255864341) (lf 64325255864341)) (lf 9076798001593970114710) (lf 3309861)) (node (node (lf 7895918115861830975622) (lf 7896125283639350624284) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 127557308612620) (lf 1564861) (lf 1564861)) (lf 123709958095056) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 8265105211006091182126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 130857454190614) (lf 1613893) (lf 1613893)) (lf 139104127639757) (lf 963877533244899358)))) (node (node (node (node (lf 1335443) (lf 1135006073083625524) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 9298077847537477845046) (lf 35736342732817) (lf 35736342732817)) (node (lf 127008023044231) (lf 13959364640) (lf 127008023044231) (lf 127008023044231)) (lf 16577880243)) (node (node (lf 80396297311661228071944203) (lf 864786790262095888) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3020251173) (lf 129752775163924) (lf 3020251173) (lf 3020251173)) (lf 14430134419) (lf 3219847)) (node (node (lf 83418980840614172431630340) (lf 8265006119719660945432) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 135255768916086) (lf 34638307581975) (lf 34638307581975)) (lf 1827019) (lf 3309881)) (node (node (lf 48932092846101) (lf 7527091324072197799966) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559221) (lf 7305793436785970806798) (lf 12953559221) (lf 12953559221)) (lf 1925283) (lf 107212987154448))) (node (node (node (lf 11074084997) (lf 1135019269370642508) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 9298167925027583557696) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 114360215863332) (lf 128107132035269) (lf 128107132035269)) (lf 139104664330421)) (node (node (lf 95118293049477) (lf 1135007169977434128) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458746023) (lf 135247849324571) (lf 131404458746023) (lf 131404458746023)) (lf 990909030104334484) (lf 3244301)) (node (node (lf 117110136283269) (lf 6420241642551826022428) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 114358336356360) (lf 35737953558581) (lf 35737953558581)) (lf 8389369885) (lf 3342663)) (node (node (lf 101165338624136) (lf 6715425585324827770924) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575607) (lf 828743699054985236) (lf 12953575607) (lf 12953575607)) (lf 16443547845) (lf 138551552344080))) (node (node (node (lf 4764917767) (lf 963853888912556048) (lf 4764917767) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 130852286693384) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495245658989871172) (lf 1044943977549709368) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 16577650871)) (node (node (lf 3154370575) (lf 1135030259721961488) (lf 3154370575) (lf 3154370575)) (node (lf 3691421747) (lf 1107976778201088038) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215052822) (lf 3490077)) (node (node (lf 84023517546408279848181766) (lf 7896026204447548293148) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622745) (lf 114358604791820) (lf 12416622745) (lf 12416622745)) (lf 6376054815) (lf 3359067)) (node (node (lf 121506572181645) (lf 7822230230848925761582) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304824) (lf 891795194289324054) (lf 106115624304824) (lf 106115624304824)) (lf 16577781927) (lf 900827138327379996))) (node (node (node (lf 9739988966106397196292) (lf 819741997224149008) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 698140415144149006) (lf 15637880997) (lf 15637880997)) (node (lf 183624750678086) (lf 127556637098054) (lf 183624750678086) (lf 183624750678086)) (lf 139104597278908)) (node (node (lf 2214731789) (lf 7895918115857467949080) (lf 2214731789) (lf 2214731789)) (node (lf 134702322573461) (lf 129755660902470) (lf 134702322573461) (lf 134702322573461)) (lf 53332287348809) (lf 3227943)) (node (node (lf 7896026205551422750854) (lf 9298167905236374257692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 5534689832924518449166) (lf 1564851) (lf 1564851)) (lf 15101313232) (lf 3342711)) (node (node (lf 999903581552459926) (lf 7527136372163099492404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 1107976775717404704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127590573) (lf 783720904101576748))))))
set_option maxRecDepth 524288 in
private def p21069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a46218661188e16ac61b83ef188a30c402a858704c2174438f4c458ba208ec622877d8bda1cc632485a68a13015c2e444f58ed21df2138cc41188616c41388c3f1b2630cc3338c4704f230c402a84e90d621ae43c2872b0e621d746c385d30a1210d461b83eb005a13d2284c3f1084e34c42844d93987e069c00086b90e561d742e983f10bd6109c2648d4b9b2a142a698c4a31a6102262e58d4a810f17b43044001810e000404442719886310461c805704e230c411b85cd187e36242e886651866069c04386b70ed21c0c130871f85663114384c5ed0c2509c66218c411b52175411d8c3900ae16c461f81a7010e1ae435b872b0ed21cfc38f87090b9231243308dab04e217ac15983d905ba0a7462285ed0c12181c2a7867f074a364a6d5c3131b3b0f641a44d839b3a0d22274c5d307e22b1c043808303220674012802d1b062f9c5e68c37086a16d42098411084e125c25c846709d214a26d4c279186534c625584af186e34c45e64da78db21b926d2c29b071507760ee81489b4700b46c24da183da2fea6cfc2370b9a098a6cec3d717f534f611b818f063234f40434d9b83422fea6ccc2b504c1365e15980f09b1330e461f80571892172439b87830d5e36226cac57317f5364e61f8bfb0afe15cc1ed8a289b2315cc28545c987da1724266841a9b1f0f446c6c56d03fd362e3b4870284032b1c1004d89810e361e0d18bfa9b0b0fac2d584f589560ffa279c4f30a3a13d2655c3ef1955360e015802716c936062e484d9083535fe042833b8ed21ada19cc33906fe0cea0adc05903da056a6bec00b000e05d26bdc23704c234ec0424d7987e210826bbc7750d9935d60378424862319443298178861f0c441bc830e9ae7158c2bc4d7182d615ac2784d6f8a2a35b61e5868c980b05f45df819d180905f60cd81a7178505e60be801302f134463298d109ad735ac5e18c05030e2f8a6b5cd6b177e064c5da4d6b833e06245ee4d698a8215e2306c019017632ba305c60d0b1a182a6b3c4b50a5135966b287c904261f0a6b2c20d044a1fba6b1c5a3004508062b682009ac302840654d5f8786355a660c1cb198214a26aec23b0bbe09c26adc0eb052a0284157492b87de15042a1841492030d9c1f348f18d2624822c0c92b11e115fe2c085150afd1c4e3c0871291e3356c47882071201356e1068219127535666ac8d5b0456085447c4d5b9ab22404109891e9ab3083411382251359079e0e481e69aaf0d9c1ef46178c2e08ac113822111cd35566aa82250426087c4704d559aaa239c10388f89aab083410c89329aa702840644d51839e072406444998932188a6a7c0a101d1353611e82950045352e18d82629a930f041ef4d478566184a6a2c3ed00c2106a6a1c37d07120a9a6a0c23b0bb6169a69fc05500ae315269ec2631a7703bc3574d3981061bc637887850d611c1e3bc87069a6f1cdc3c186ae9a6b004c00c80e89a670a4c1614d318096104a1fec3eb07f934be3c187369a5b146c2938476848f08d41234d2b832a062c0d08bb69a53213410488569a4f0b0c3094d2590be21540ac884c9a4709a430946198c3214a231fc63f0cfd32b6084814288c31144297846081a315b41e8868e819b033400480d087930f24656465f8ad2197c3464d21838a0eec0a781f29a3f07141de80df03e934761e28d1b8c921a320ffc1cb03fd34662b28d17878a1a3a495c22704420854470469f92561a5448f46178c2e23c410f891e8c2f0864112896a87d3153c340414b8cfe1a0430b85b90b4d05160a2800b02950f9e1f4837707cd1a76002869f0d3934562f8845888cb028c23280ca885301cc21446d38c921a3428e862289d71e04369442987e213ac2ee84289a270f3c348440f8b6a103a688c3cb0d15343e175838a9a1b0fc421c85d3084d342e680871a9a130eac1d782588e3b1dd438e4d0787de08e402680229a0b10d437c4a93952614a2681c5c3009a1042399c7690e6534063c286f08a1313242844cff88721be62e98cfa8d4b1a9437c40a7839e029a67ec0a501d1108e1f8842299f70fc42124cef8bb2178416246e399de1b8a67cc6a90dd133de386878699eb08ec1384cf3821205d236fc5470dbd33c61d681e48e931d24677c7930ed533b614982c683cb15340f24ceb8a9212fa674c5dd19cf0fc42144ce587e217842144ce3892e131235fc7790d7d1c363c987488d971dd436546ad8d5a1c323abc7850e611d463c987508e971b643b646a98d521d2a3a9c7730ead1a9e353875299b3072466c4ce18e661da437b4ca18aa2328266cc55319b1337e1b38cdd8bd619ba66dc1cb039e03a266cc3b103cd335e38587810f15335614982c499a71aac3c74cd187420f7a1b2c36507bd333e06081e6999b08f411f838a99970a4c1564cc98df61e0c3974cc7875e180c34146d98f121b62662c24b074e0a9a661c0e50401330608781fe997f0fcc1fa8528997b124c26e4cbb80e6109265cc2e3196f0a4c1d3838a996b070c29f81d6996704540d54cb1875204c464f4caf83ce078c1d48146995b072c0b481fe995716fc20940ef8f061bea076c0ed002203ba654c1090045329e0e58200994b1e4c371435986b20e7c1ef4ca3874e0aa2650c1c9018a1b7e1d681e68d571aac36f46c58db21e2436241e5839204cc0f24c9f8392079264ec097037d) (ReplayFast.packedGroup 6 0x1e1435e469b8f061a6a289c7670a251c963b185128e471d7c28946c98ec2144a1bac72506e91b1e39383748d771c8c1ba41078d8e041a350c6c9020d027e35d809e800b1a84002469b8d360012351c6a3000928260e48d8a8eff01846cf4509886214223bdc3f11ae91dd61f98d148ee7158468f4765878233423aec2391a11103e1f7840e8dbf072436f4113839a044a22cc3f308b107860e481e083c707240f141e9839207a212cc23904b110561f78414884f0fc421342ed847e0bb2250c3f5094107f60e581fc8407072c10141fb839607ea208c3ef0821197e1e5865e8eb70fbc681474d8a9e331a235c46b08211cee0b0802285630bfc1c542ab85560dec15841b9822a06e239bc06919cd1bee28983750df61d92395c0690e53176467d47218bda18122c3c5bb0b0d1c161e38cb88df71dcc39446cf85de051a366c72b0e091b0e18984c902f51ae60bd801901d5191e2b48d128c33175c2f685a68c1b154430646158eda172e3c4874c84cb0fb413244e78c3214a408784a089c701d467244218972359a1ffc3eb07fd098e11b8262864303cc04142f7805206740424265899e106a0aec06f19cd000e1328003085631042e983f1084205746208667188e1994624861505ee172c61f823700ba134419086470ef61dd43808262884b174c2158cfa884332ec5f342f7988209942e983f1000610ac17b8c308827174c1f8841282bb099462085d3000610ac1f8815d082701a4212415d8d7230c46198265168e1b0c0398be70632063c2098c4900aa057404444138d8600540038b47188209942e983f1000610ac5638c3f086630dc2da84130822152421084e309ce192c29484550b4d108613283f11882000c21584208d870994001842b0df2310235ccc4104ca174c1f8800308560bde03a842484cb310417b8b4704ca0a0c619426585ee2d1c1328c3e85ef30e40018431187d099617b8067186201945f3826518710bde61c800318820bdc61f843105062d1a17bc2f7187119161eb834885ef000c61f842d186e0fbc62085b5085610c45a38041082630cc13d8c3100c2173417b8c49099a0c6c04487050df61cac3c1877f0e32191c30a8c4709762f341ec819f06910bde6198c41000630fc2168c370b6a10ac1f78431168e0104208841304f630c41328be70a92198417b8431168e06bc08483d90c8a0c4c328817a8c8b01846cf86fb0f061c646ca834885ef30cc1ec8c47187e2f34260830f05ee14742bb8bfb07ce15cc50245858f061b0a138c01901e1099603083190326131c0aec6fb0f061c646c1415b8aca15f2040c7930e420dd2001cc4104e2013c0ad807500e601a40378c3117ce2d1c5cc82370b0a19943338c3f1892311c0c883210b96134430a86470ef61dfc3ba872b0e021ad4367826502ba057c00180d701011616039806900ea30c45a38c33009e01bc5cc8be7002e16142e58c490ca217ac210c5d3084116163228d3c89eb08dc07c82b5000234ec12f415b84e2013c6208c3902b61614032806717ce30c42e686650cce30fc6248c47099e172430a832109e91616620827102b630e45a38665187e312428484cd0e6e1e0c3ad858517f51ade2f98612840308dc6cc415b98720fb40278c3302b60194033806317ce30c45cc83190b9a30fc0c984cf08361cec3ba86cd1b42057a0adcc331872013c5a38c43187e069c0ad8c310a162f9c0358b990c8a01ac61c85cd168e0fb402780010d721adc39587690e7e1c0c20d8d9f09920c4c0bc83d10401142e2678a0882b730cc5a3804f00e201b45f38b990c8a30e461f84cf168e069c3ae800317f6056c2b986cf1b56142a3aec4cf034e020435c872b0eba352a6c4c5b1010d310e5a38c331872013c0c081bd00e201ac6188b99046e173461f8bfb01ee15cc1ed80010d6e1acc3b487790e061bb413080df04612d962cd861294130fb42e68d93098f0c646cf4271988209c45a38d91098e09c45a38c41050628245b285eb01312d9601d8b6501fe2fea504cc39012e310c5f38c3f035e30cc13d8c311b12282462444c784e22d1c62084c71b230fc42e9843d0849245e32c8338898f09c45a38c41050617ac48b44c38986145c2634917987236a46198d91187e365461983d907ce245a6c4c0611b1136466198181035e30fc5e68bfb04f630c46c88c490cc215fc623830f0ae60bdc4594d9180c213346c885c894132fec5e68c3f186619842bf8c47061e15cc17b8a089b231cdc3c1875b1b2136ae395875c9b532f9c61c8c4384f630c461983190b9a017c1f68c3f099e310c20d4d9b87de104a6cac1a517f5364e38f841a9b1715340f144e98b1a184a138c4e904e1161e1f780470b0d13d639e84f50c8d36262e4871f011308dc0444d878b2e16640114d31856603aa622c3ed06423604621cd9f0e3f362c39e464581ee2fea2e8c3f10b62011c21a858788ea1042239c47308ce14a2274c10117f509c662084e904e116160d18d9089d3161c2c285830ba2312438f8c3100aa310c6198667187e362462383f10ba613a42d586b9186e1cac21a877f0c89310e02a831b04c61bec3c186af1b36000238fcda90ba21c7c61c8c3f034e000435c872b0efe31241f885d50b0a160c2f58645884e1324322471f8ba2312461f81a70a1234dc00045d1987e199461981a700021adc3b487030b06)) (q (ReplayFast.packedGroup 6 0x2d6464b8181176603e40288cc718f200b403f86b50e3a09e463381810c89331e1bd82ef192e09e4633807104760fbc2da8275189e0bd41798c9b17b6012c25d81dd0046115c20a41dd80860772051c0a30ee90c860138051064110f621e808499871a940424cbb820230aa65cc5af037111ae2da843f08d51e26025878888d7011c2354caf892630de23187430e49233602f8c948c8b191461548bb8e7e31e2456c00516b200ac13f8c4e912701d468245f585ea17d2441c00516b21b3403f485f80e61be242ac45b0f4716bc1fe46f58ba61bd22fac5ad0491115622a85f48af300145ac8579085e011c63c4793800a1b345ac477b8b5a1cd23bbc0831a76098239fc43319291cd63338c9a8deb10e43bd46cd834e3252365c00516b21b0e2188c948d4b067464a45e1886a10422d4c0f7185515e60028b59085610bc2f0443d831630aa211c0310546091a01bc03705e60922132c2e3078e0cda0dac51509e1057e0b28112824314742bc402f807216bc0dc82f30e6a1a941244005992a00bc6438423189e00140128041007a00ec63c8bdb16fa10b402cc4ad05461c42002cc95000a00bc6438423192e313c0328059085610b404c8c9118f206bc2da8d9b17b630ac2358b7d0556282415180ff0167074c4334059992a00140178c870846325c627806500b2160c2d485af0b5a31e464d844302be1e2404c827b1b362f6c0c08c5b094600d461580610166091437786f501de1b2c1008121176604160e98cab01422df2059c2a30879016664b8c4f020a1b3402c8c79021200e45ed81b90e6a1a9412482f30165041664b8c4f05de06d40c081af03662f6c6338c2b006a0f5c0828248837312b41ff41b580ca06e404c405980ca099437e87390d9a31e401c81b50e6a1a94124805904f6316c03085cd0efe1b0c20d4059835e06cc02c46cd888616d40af88ad185603fc21eccaf1921099603287571a0206d463c844302be026412481af006a2f6a0dac03907fe128c2568bdb035e051a0afc0650886026414181af00b3319c1798bda805f00140178059192d0416685834a80b3019437c400597f200145be803b036a2ecc02c8105190e01a464b843d04f61ddc04c8c5b0992060414182b518ce0c6412f87011aee32e40af410597f206d45d9800516fa3254132810500b200ec2e68c970f261cfc36682008f27133c20d842d0bc3324463c85b508d5099664b81b9888a32420dacc95000a2df40da806317f20284132871901de06e464b827b18b60174698825e84cb09940dcc319020b325c13d8c5a800b2fe464a8005176606e408284238502325a132c265023f0f5c61541058846018c0548c4f055600c415188930bc231e40208099020a0dac63341058302010462781050f1230ac64d83d705ea0d2c6858244820b0cf46278bdb020a0bcc4478245061e1bd42df86cb1b36128c08f47118b5e091c67083fe8bc310b46488711192d06e664a81b9084703fc61541b9812e2fe40dc8c5b036a0cf40c98319067221520dcc0a904ee09cc6338c4f0556064c151884e800b001404b800501ea2fe464a802f190e13cc267885f031a30aa017c43d192d001607a80a917f23254002802f037213cc0348099007e00f462782ab17b60a8c0c4884e83732fe40dc842310be34942678c8700d217841aa83388847064c2818c67110e0d540a788ba8373233442c8151110500be64a802f17f2108c6438c37036b325c059c28318cd00be5fc8c9509e615ac03484f10132125c020803d18f22f6c256818910b9001607a80d317f232540028bdb036a30ac63383d703da00bc1f38880805f07ec0fe8793078615ac46088c909fe231a002c0f501362fe402c80a9020a00bc0dc8c2b03a609f462782ab046a0a8c3d180b30d7e001265cc1ed185532be2358b7c8e2333fc64346cf82620ea42a88c9e8d7700e41ff824909461b3a178c6b10d5e34040778249048e0984131839305e20a441dc86bb0e220c8a5ccc0ef19561dfc00c8b9887f700dc1fd4cab8b9a01840778d3104c131261608c478bb633d2132c1930691017e02f8264988b18a42d34c43877e0f8261bc4cf186d1266175849898830a6c2d34c3f8976105261cc5cf0e110fee25683fa986f064c42f4c338a8a19ea618c30309792fee2ec8ce697cf0f445e6c56d194d2e66189817a968f01042da8410917721540a888ba958f07b447b49718b060ff23c9c56703f91e2625d8caa884701a4211445788ae029a3c2cac50a511a8e351870288cf028c23387748e3f1c7c3bf47838ace329a3c0c51d09811de610389708bc3178421347778ba6109a273ccbf09cd1da602a8d7a8ecf0724657450b80c2142a235c3ef08d51d8e02a82008ec30184622475f87da3602263c061098d05f60d0817c83af070c0eb41ef838a07ba0fac1c503e91d162a88cce8cef19cc33b4245846a0912124c235049107660e181d883b7070c0ed41d5838607521fdc3eb07f510061f5840083ef07140fb41f3838a07ca0f8c1c503e1097e11b825e88370fb420d4261846e0982396c3cd19851bae39686ea8dc31cb437046d58e5a1b52351c7690d451cf63b4873c8d831da4360409f8eee027a3a1c7770e891a863c086a08e171e0438546c98f121b2235dc7890d751c9e3c487428e471e4c39141078f26041a387c7930e1d1bb63bc86ec8d7b) (q (ReplayFast.packedGroup 6 0x2d6208fc22d020a0f6c170800516b20bcc0cd8085023e1ad2116cc9900be0c5c0ee86cb190d047e38e811f0695041664c805f062e0774643800516b21b0c64b8c4f04fe319c0028b5904622f6c0cd8c9900be0c5c0ee8c8704ea316c2e683db05c20adc3b486af0d660acc0778d2f0dda1dfc263841b06262fe4264827100d607ac615810107ae041411642319932017c18b81dd190e325c13a8c5b0b9a09fc63383db05c200145ac83eb18f210bc15b86af0d6603bc69786ed06621dfc263841b06262fe426482710f2607ac6158c9502020f5c2b9823087d7012464c805f062e07746438c9704ea316c2e6827f18ce16dc1ed82e1000a2d6458e8d9b192a10c40d382b70a161da43578bf9056603bc697806b02121dfc20d8d0706261324052827103f210821edcc9900be0c5c0ee8c87192e00145ac8025005600b40148027115a313c63c8bdb16fa319c11c827507de02842bc8c5b192a142c5fc83d580d632a21bac4211b350cc6170805f19320acc1608c5b065b173413043178bd6325a18ac2c1057603c41e58d8c85f3108c07e8d3885c3326464b805f000a2d6402b8c8703ba10e464842bb80da3122138c06b04e205fa15bc00516b232ec041425d81fa0002121c3d10ada1a32119c5cd0056015404186b10d5e1d5c68080ef1a5e0ff41ff824704921dfc130841b08a2124c254839305be0ee4148855d0df508be2b2868c83bb01bc39440dd830a03720e8c48303431aa439240dd810a1abc69788cc80bf037415d800516b22ecc028805f18f200b417c80830d621d5c64b800516b200b43338c951b0a326a06ec2bb000a2d645d9805100be31e401682f901061abc07781dd18b6037418982b504bd03760d083db01ba12ec653856d0975037619683db0212053463382bb000a2d645d9805100be31e401682f901061ac43ab81dd18b606046158c951b0a326c25a82e10486074425c8317062a037417c82bb000a2d645d9805100be31e4016808303ba316c64b86af01de09741988c9081bb077462d805f18f20aec0028b591766014401682f901061ac43ab84b507fe129435986ed0d5e03bc1f5832d022a08dc58d8b1f04c20adc2b9822f046603741ea837489730aec0028b59176601440c081dd09ea316a1edc005037a319c0ee8c5b17f20c640028b59031e06845d98c2b03f62b1a0d0cc67000a2d645d981dd18b60f6c61581a1079612e45fc831903da0f4447b44b987960f6c1e884ba87b700140de818118ce0aec0028b591766014402f8c79005a0be404186b30dda1ac43ab832d021230ac64a8d85193612d417082430ae607441ed823283a30cb40e884b9029112ee1968109057600145ac8bb300a2017c63c802d05f2020c3578d2f03ba316c0ba817900e6132464385cd08350b8625a82bb000a2d645d9805100be31e401682f901061ac4680832d05de0b8225cc00516b2017c63c802d05762ecc02882f901061ac43ab83fd1a020cb40248043189e2df40588246896b0aec0028b591766014402f8c79005a0be404186af01de077462d858304010dd61ba86a10d390b861248307189d0aee0028b5900be22ea15cc09b04be03840aa869c80bf017c5be8c9708d6324202fc05f192d03ce6a38260816b16545b2405f85760cb464a800516b212d4643843103ba316c2e683ed0b6a2ecc079809b004e012c08a823700a22c6c58f841108b60c8435886af0d7a1a740778d2f016e02d4130877f00be106c1cc82b705720b8426586a106e912d62da832d1932173c02584351b3612d425c851f0df235e403984f089730cb42da804b086a366c25c85e11932173c0548b1d08f210846bc856309190d1e0148433037109161798244865b0cb4648433183ba316c0028b59176601441988260865b2f6c0028b59065a319c0cd81dd18b600a45d9805101f20ad403f8c970d5e03bc100833184be173418c8c8717f210e442f432d97b60cb464b42f985f22eca196c00516b21a940028b5904fe313c0148bb300a203e415f873485f300142d48b58857f16b417c807f0de209220eecc9703ba09e463341dd83ba325c0028b59176603e40288347189e00ac44186b10d661d5c37682bf17f2063c25d833118f20bbc17985af17b6090c1968144857f00145ac86cd057d19162d786ba857f0d1c6278bb31932176c19882f317b60424038800516b200ac02880f911061ad438e81dd1b3a0c4c67a8cf302f60afc2b58ca6868f09d464b41dd992e2ecc0c081dd18f209e46338347097716d419882f305ea2f6c64d84bb0096366c15dc43f192107760c0800516b22ecc07c8051005a077464d807f0d621d5c64a84331b09077664b81dd05750cb60e88c2b03da0f5c11642bb800a199c0de4243800a2d6401684a30e7e0ffa0eec181192e00145ac8bb301f232642ed823b00a22c74038827918ce0cb467a827505660afc15d8c4f005601fc35886b30eae340438385f5193616cc19882ef05e62f6c0848c2b192a0f5c16e824305462df43228c7908660ffc25181dd0716186e30d82ec8c8b010c1f784bb0046105405d8148866300145ac802b01f2014403f86b50e3a0f641a5432d800a2d6464b827918ce06045d980f906260cb4198834784ea313a198c00516b20144015807f0d6a1c741a3432d865a0cc464c85db163a19141c582bb0d6d19160b18313000a) (ReplayFast.packedGroup 6 0x10d60e681cf0b42358a208c469082109760d38084816707340e78d86809b10d41be8389055a29e40268a5d007e20140598cdb152102ce01e8a9f039203d40598abc809b0df41c482ad086a013457a802514f216b4566804916222bd412e842b085e1be457f425d95ea16b45668a9f04ba1ac4357875701de32644b78aff192e202e0e781cb0b9a1d8c405496f953e2bd40e4851b0a4a2c3425f83fb095a2c1c21c89d3016225ba64cc055192f09d456d45ad81fa041437b833b162216b457f8057085e020a2d6c1050dee0cec212832115221bd4583404d94f200940268041009620145668a5d153e16b412ecb0d033a097406e843115222bfc58386f5162116b63588d01048e09142d68b1115d2199c58c40b7813603d405b4c958392251c0e98ab695472be42188b02901b189c08e8aa29013073c0e582c101e10cae1958d7c900b29e41518acc8fb31f6415a8adc8fb3149c290851b0a4a2a4a3ebc1cf039603c22ccc3890706349a21bcd3b010510d61be8389055a1f640e685210706073c53c8c95004608e42cc8acd0546326457a843515fe10dc4028419101a19443464437847229e41be8389055a149c28d8437101211e421f8441051110de0e48c970fad10d667d8437086a0a2264cc37d07120ab411c8acd14f20a8c0e487d70a4e146c1fb847b1012325e05687a0992b0df41c482ad0fb22b6c53c81cf03960fbc1f88af515fe00cc2e68061192e2b3415185af048e32543774c9795b60fc457f80610b9a0fbc57a8033039e072c588828114ba03f421780830d5e32560778201101709846cb8a908fb3149c0e6851b039e08ec01183ef08f629e43ec8acd04ea2c423ecc1c90546202c3ec80ad0f4907c60a881f08c7f152c1d5863e8d7708ac35d4c91816207620fcc52f016207640fc8c48990f17c42944c79847a08ec1614c678a660c5262dccd9008623a2627c2230452212a183c30716b1312629786ca8c5f18bc31e85a6976714cc1108bb283fb15ac0b581fc98571204354875497f315ac0b581fe97b7148c28f84f097670e6405581d896fb1aec361c86f0416220235dc221042a24ca35bc5470af5142e24984fd0965077e29d81df0dd90e4e1c986c30d761adc28546d18aa61b42474c55311d12d962a983b10cfd2d662e0825891ef154c47b4b1f879e282632885690d1923060998a088f230ea43c846bb87261b0c46086ba9637124c39146bb87261acc35d4ac7826612fa4d9c5470469129625287228d771ad435d8962936315944d2c3cf0d1d25ce2a38cb091ef04c4474415b8a8a056a474c3b1193d23361d88cd908e20fa2460c2070412230245dc3c506b5119e31382fa87270e4c36188ad08ce12e61d184b8915b16a42bf8543091112ee1d28545097619fa441c3a506c921c61d2868090bf0f0442cc3a306c91e4e1d1824086b70e7c1ad83e28f2304c40f04231873208c431386e10f221bb23c4c3c10eff0d741f1439387261bee1d186fa87270e4c361477b8ca61a321c9c393041a0814438477987460c723b4ccd303b51d3e2a082348d871b0c4d283670d860f9c4d2473f878a0f8a39ac3a50df51c961b48d488df70f146ab46f18a960e9413846ed8a7619da368c3b10d011b361d881e48d871b0c34c89b08d97114423146c78b72021a361c5650af6151434a89b28d7b114439146a58c661a9235dc69512e51ab6356874e8d6f084c10b88ce8d6b15142d446b38a8e16a2352c3af0d43151433f469d8d2628aa2f0c137098115e62a385788b5315942bd45798dbe327c02180b90246008a285ca29042a230227ac7130dcd132e24d8112870315841c044bb878a15941f186630d1912e61e28364896b0f14254c3a107c9119e2338215041621c2233c779119d114e125830a887b0e8412044218a8a08d21f5c45109050f6e036802287af0da41f343bf891215fa1c9c8e9040e21621c0c0df03ed0dd60398cf2866333e4241431f8ace0f2218ec3bf062f0d4c1f14315822e075a178c3df07020aa2170c0a905550ade2b281dc854304f464f429f8c6a19fa138c6330cfd09061e083e4846b158c2bd4231872614d4058822d823a076a0eec5410af506a60ee81a883f31d0c36e41df8f1a1d0c23141dd8db21b420d8c2670585055e2a381e6823f015421885cd010a34dc20d41058b5e108a06ec05101f201fa04fc19b006e1bc4000405f808605240e481df0a51001664c805f192e0c5c0ee8c87000a173462d827901ba047a002c231045a04141ed8c9900be0c5c0ee8c8705c2325c069800516b22c6c58f80dd17f20be408f827918b610f411a83ed0d621abc68080ef1a5e091c3bf841b05420a7c18f831d02ae1b1c34e8453013d047e02f800516b20b8411683db0462041417c8b7d0142090464c828500da0c5206ecc9900be0c5c0ee8c87023e1abc07783310d6234043ab80dd17b604240358231045a041412083db05c2325c0028b59163a0be45be80a1008603c40fc827118f219140d8816905760a12138c0430b6a119c1ba423181ba2f6c08283170b5e16b463c87891935047e11683db05c20ada06ec10507b6326402f831703ba321c1708c97000a2d6458d8b1f045a047c633827918b6173406e823105e2330a118c11f18ce04143bd8c9681bb326402f831703ba321c64b811f18ce09e462d85cd045a0f6c170800501ba)))) (q (q (ReplayFast.packedGroup 6 0x3dc11980830b122b6c358829d00e21d5c281803281ef03dc548806b19b503de07b8abc8f3b2c1c1838439162110de3ca8af5060e10ac5838b11088a10e452e8b0d15fe00b402b827f15d209d40d3808515b61abc21b80ef10151c1e15987068f2b2c1c183843f16210c1e1838b068e0f03bc13040e181c21aba21bc04f0b9a0134557806b152203e421b87628de70ad40c7831901ba34ec12f4503960e11ac57a85af0392073c06380430a062a7a34dcb190cc22c72317c1cd039e08ec03a80228b1316bc01c8d39048d140e1a38b0c82ab015404140e1846e1614077826104be03842c481550d3505fe0e481cb02fe07240e58b1488ef2224102887685bb2ac456e804d161d09de2818151155505fe0bf8865042e21da0bfc22304122222082ca5d14be296c0198105148a01240bf85ed0b9e16c40368613050a11dc14e806b149201bc52a806d149e294426386ff0e0e0c641c38383066607240e582b305ba21b413b887e88ef005c00a85ed000e0df428d860704b218bc33f417f802a005c2e7817e84ef082452541058066041452a8073149201d452782b50706034c1c482c304ed11762ec8708886b117439142778092072c52581ed10f9041652c80490066292c13b8071020a293a13bc4170a4214940e58a4909de07b42678886820b034c12d838307120b0c07aca5f14b6173c3848a5c80b31944276404d8322133c08f4049809200cc08080ff01f6290c0318a64809300cc53580f501fa2a040318a4a80670df40e4838303960124082809704ee00cc13e804c806709dc0248105012e0df40e48383039600cc026c3df1aaa29ac07a87a6806709dc23b8049020a01342088097012a10ac0e481cb100a0d9c6aa8a6b156a2ae45598a950066016213bc049020a025c04a8389039a0df40e481cf039609dc01182390f3a1e643ca82a7040a29c43d0427788ee01240828097088a07240e587970f361e7c1028aba820b0134024838906fa0e0c53c8105054e093c12685fb04720a0413e80b3086a169c13b83df03a62aea13bc04906fa0e2408282a705021bca082c04d009207340e78105047216f401f828104b2008c13b86f394ee03fc55d427795760e0c1ac81d38392072c3cd879f04121eba082c04906fa07241c181cb04ee041407f86f30fae0a8c434803d01222a5c0e988651096083c1f2886e90d3072c1c982a3016633ec3c2842d15911f5e0e681c9039e072c3d0887b10ce1e9401182050122213a379c0ff009a012423b841114de336c1c48383150a2bcc13d82c315a20ad44464105809a012423b8411156a29e413b845b00662acc15181050de61afc05b87a799b62a0213bca6b0f4e1f5c53280fb04ed1e9e02483890706336c161827b14ed09de024837d07061f5c53287a7056a29b413b83df07f51e9e0e681c9039e072c3d4886910fa1e9c10280230122214258acb7d119129e62448476911f2bcc4478afc882316ec02084410821223e2168b0a88ef012453c823b192e29cc0268b090bda149c28d8477071207341be81cf04ee09cc1538b15111e008c2c78608911f000c571837d03920e1c01e8a9b061232541798941015a223a58aca730546000a537cb1514dd29c66188a6a8f0b149c290851b0a4a29c4151878499532a3c15a8ad8992f07340e783ef0082008a618c2a31565171e1c483830b8d2c561518ac294f329cc53c80ff156d29e666d8ad514e601241c481cd06fa0e0c0e782c315120ad43d487a7004600fc153800305462232024c049161201342f68049160a173c3098389070629e466d82c294f301340248b0507120df453c8275054d29e62f685b11b12181c69683ef06fa146c0788d4093a7336c547480d8c52188a404cb0308662bba0bfc5b1070e14942f685a70cce199431140f18c5219fa024c0f100922c4a078c04914be01240788a7907120e0c16381cf039a0df40bf82a70472093413a80230fb21ea22e3c2c50fad16ae013802d14dd03c61be838902fe0a9c02481cf07120e0c0e580f104ea0b120bfc17f186201241c483830b56336c16345ab87f60df41c18d5687f70fec16882cd11210fee44682d7113d0c1e290851b0af612320bfca5f009301342f6817f009216c4303837d0a420e0c28d867f0cc21a32024c04d02fe274c53b8a5b15e6009c07e8049159604142d786f706760c1c17c832100aa2a3c4048ad8860f10ac217872915f9012652d8c970092171c2ec85db1a7e2b6404186af19b63262024c5ed101a01240288809151d01262de808708b6274c57980830d621d5c1fe85ab162a012454e83fb161501260248306993303bc3b18a8e82ff01341c4837d054e05fc2f685bd192e073c0e68d070472072c4b78c99089a326e1c98aba9933175c1f88ce70cb6169a0bfc17f12df14841c1868c901b0e241c181cf0396184c07482c282ff01342f6837d07120a9c2de8c97039e073468382390a360e1c29281cb0cca198425e867f1932008c406830d12de06f4328865302fd20360e681c9029217ac41d883d103a20343ef4c998b9e08e40078730992f073c0e68d0708561ca45788a5514a610b452c4af195e210bc2198afa95e32bb42188af093a716ec4e94c31820203f45354a7981f203f453249d388d2021a4b7c1cd039201240a14805839a072428d8525028630c40a046f98b7610422d6c5930c11) (ReplayFast.packedGroup 6 0xe0c1c482c305ee011c16e85d30856020c02785210a4a026c33284f11af1026e04d843315ed026e55586f315c9020e5428433151901de013842b01ee161c00080770dea202203bc0f707e20094317800107120e0c16182f7004e10ac07b858715ee10cc5874027804a03dc0008389039a0e0c0e7809b05ba009c1f8862f08721bd4161845d0fb22054011804f00e6140c1c1838905861f6440988170092020c35886af01de161429385210a36149453d8add15260ae4558402781ee0004012809b05ba011c01385b115da21a40198049002e005402780830d621abc3ab80ef01c201b45698b010bda173c3098077056618140dc826081c3009c07b8001004a026c43480f91601026e0138af90656336c1f880250c5e026c02a80511505026e1c183f1004a18bc1c482c3039e07341958023047208cc04d800101ee17442e9861301c10cae00080f707e200943178389070601bc1618b0905ef174c38440e18f4e07240e78acf15ee00ac2c48083053a1ac4067875710a9026e012802700660124027801715f218bc039806f0135009e00082f701c2009c07b802505ba29ca17bc0f70002009407082dd0056000c07b8001004a038416e802d082e01e40e481cf03960a94067847505ee2ad216ec02b005a07240e780470b562b0c238870681c3009407b80e10a060b74584432180da353a17bc44907250b7607080f7000216c42f682dd0c0a181c238829d054a000c07b847508e2173c2f680570c260acc17b82c10f4e162457742f781ee11c422d805715aa1d841968cc90f450b7607b80e1004a07240e780c90c06031a03bc5ed00ed038601980f70002038407c806b00da00542d885cf002e17b42d380570092020c3578d2f01de184c159832d154e1d7c3248ade81f3173c2f683890706349c01980150b62173c00b85ed0b4e0e1c29280f90c4618a413a8d430c0d03e600a85b10b9e005c3be40e180ae012404186af01de00cc00080f901c201c416e858314f60be413a8ace85bb015c04186af1a5e106c55884cf161d03e6019806d00d60b72070cadd0fb20cb204fc015002e16c42f685cf0b4e14841c18d1a80eb0ff46708246808f10fc37c4025800e00cc0228043008e0094000807501c20bdc195832104f2027c02b8aeb0b8e2bdc07c8ace8b8f001c0198043154103e601b819b1afe1bda04fcaed15322b145438ae10b5e03e404f444b8446085c47044258416239a195c0070066011c57842f7800203842ea800700660cac07b40e185ee001c01980f7000216c40708adc85ef01d40038033008e000407b825b00aa2bc417b85c70fb2109435780ef04c217345804425800e00cc02180250106021407c8763033a2a3217bc007006616c4070c5ed0b9e03842f6800d001e01de1be851b0bb501d60038033000201e403a825b00ee010c0238aef1536011c4048055008a009417b86b10eae000c65c8b0285ef0bdc581432b801a003c2d8837d0a3617b42ed80e18c0a030c30340758002001c67f800100ea038413c80070066011c0218045065500de2d78036868f0d1c429811910d50d1e08e811b10950cae5778a9b00062b8c0178b0281c3000403c8ad500ef001c0198045039a148429281cb1a1a0a141b5866506aa05d42784075800e1094000c00100ee03dc215858701c1000603b886d15e600b40008ad900ea2bf4195896f0b9a0154041832119321aba195c87b00ed01d603b8075000e21ea0dcc45b12e101d61f88077039a073c03a8acb04720114011407580ee000456c805510da2bcc016888701061ac43ab85af10f6010c0dc8a9c800301dc4368af30396112c1f8862f00ea010c0228a9d159616bc443809f10fe2b9c0298aad065606040008b0b0d621d5c1a3488781f2274a43fc07710da2bcc22583f10c5e011456585af008621fc54e444b90da01e407b81c9039e072c57e888715960a9402280cf08e2112c64d488790da2bcc43d8043153a221c4b7c1011575221e2d7805710ff00b404186b10eae06e60dc8b0a90f703dc2818b0490db03dc02384751aa121a628180f6900b03e404147a781f22a223b1c0f914f91d86238847515dd1c1e15280ce8643001c66d407796260c84402807701ee17b4019806b00da0c84027804915fa29dc56c8aad004e17343b08083162e1abc38381c080ef0c8403b8afc8bb7052c4b740778066013c0248a77151e009c3d380830d5e03bc03b8aad00e22b642e6876280ef00cc1908079029a01dc07b8b130bb617b4691480b84d20b0a402cafd0f4f10c45854321870600cc037838900ea0b0c07b845d1625038657984331615026e5448aa914e62b54190802701360ad4070432180020c843d347f98bb2184a3ebc34f06c605e23d3ca6b031629a234dc5db0e11074e34d81d28f3b1e7410482170fc51e763ee820b10691a6e0e481cb0d351e563f887d504461fea34dc5090fe2087c3ea4509840e084c3ee417f8392072c35d817e8a0711c46a844378392072c3dc87e1040e1fe2183cd551a52212a119c1cd039e16742cf80228383175c30940f7860e2c1c07b8a5d088a2c4207bcb0d0f3a2bfc02b879515ea10dc5668039060e10ac07b8aaf0322021418380790f3a1e542268aff15ea10ac35886af0eae34bc6d185090d3503de18380790f3a1e542268aff00ae2bd421b8acd0b5e00e42158a410382)) (q (ReplayFast.packedGroup 6 0xb6c2c48833106a0e9c0e580e501c618bc39b82570df20aa415380430b7222322c4c35d0b1125c60038011074e095c15482a70c0203224b7c293074e03a466d8d4f003a0a9c12b862e8b131d941ef433385c60cca1efc36107bd0196032858892c707fc0358ca682730e9c09c80bf03c1228628e81fe911b0e9c187830d04aa195a1efc2db074e0f7c39841a9873a06a465a48878e1e1b5a43fc7091ab521f62508c8690f701940bd486b85b628fc1ae886a90db0004382486b85b60f9c51f406780ce3572434c067188d18be1e7862e90ab194c1214851817e0a9a40bc4fd197920560a78322902705340ff46dd87560a7a09bc63b026e0c3a224c3a708920c2230dc61b0db9202e305848b184118be308860f0c5d202631a83ab0fb3194c6b7867e8f4f092c18742518c72094418747a39b4e03ca3c2ccbf02950b261e7856d197e169c37c861105911df6031806b036d1d8e2f586708ec318e4338441d82de107427945238a2e148c23d473b8a5632c214bc2970715059e0b3873a8c33031430c475f87a2034c5e6474584ae18e418744818902106428884e08997058426544818832120239ec2d9139d07d61de81f48e6f07341728cb68e630b4c4f846f981ca1be2396c255026a0c3a388c28700ce0a3a383cca70142171a2d5c6dd015a186a274c01d01d10e162c584e886f7090c32985aa86170e141bd830a8df3038c01146f383fe33040bd46b985ce188a34dc2c117991a46173862d0da5113e245844e8c8f1944323465785ca008a322c6390cd518be1d38cb7199a0b9c2d3450386c2140a30dc7430d9518662a881e88c1b04dc22142a18aa20ea41508393193e0bfc20981298252008a2f0cccd18820e2a2edc2cf05aa26f22eac1e7193e010c6b045d1879e33b22e4c2e70715171e0ff8ca700d603aa2d5c56d07a2090c0ff8ca70ca201ac35c4599803205ea2c4c0630165113e2278737088d161e06c856103e9161612181c101a115e62b683d10d21149e30885a68a430a5c22a450394261a5450244ef87520a82251c1590abe07ca23ac1370985114e128828e880b10142e244438806130a137c5a7088609bc19a4449870a0aba221c64d0cae169a21bc3a9193d0afe01a82be8837015437941f9873207e212ec05504b9104e004860c85ef155c17b4027841a009a1ffc21d18cd0c561158c4e83e3157c0f84245872a0c52100c3a708a5071e01a824480b7016c1004107838e041a1b8c39906e10ae61d582b883a70e740e9417f8ade05fa1fec0390f450cb6030832c87c30e9439f42a18a9a0a821edc3c30f050e4e0e4874485ff072c396408385fe020a038c5bf00e10e262218b46870f0f1468b86190d1909ae1e7861104d633521b8c53d19210cc62b3857a865715946b640f38a7a03ca193c3ad0af10c962af815103e50bde27c8cbc83630f1c0d842dd8a2a147431d85e0857318d433e42a5874a09de1e1836484670e141bc824b055107b616282c701420f6a0e9c53f03b106e62668b8c820b258c0568a2281f3194433640f58c060fa2079c0ad03b103862b0868d076a0cc40fa40cf8c9e1cc2059c3d103f5027e19383710649026e2ae84931856136a041c10b0c3501d63ab8d010c8901c60258c3e80bf110c209404f807216bc1ff403b80ca04240d7817a804f08141088876800300040138a570002009c52d80f700760e241c18071058e17b4161804f0002009c082847114b2149c0e685210a4a16c413a846b19fe36243028a4d14a6295414e8039085a1c4425184ab095a2984523863500bd01c6000802701e9013e0008027020a03dc01d8a5907120e0c00b8007009e10ac2c38a53085a295452d862f05860bdc52f404f804e000408280f7000e292c0e784710392033c152801703960e4c0278a550c5e10e4144404f80760e241c1880b01ee0004013803b148a01d40278a59010601c4527832d14be1c0c2f6873d038217245314083882e296429085250396292427784cf03da264203ac2b3056a297c34d8a4e80770004013810501ee336c00385030002295c013c09b006600ec07b8083004e10ac6a88475039e0724063829d08b6140c57780750005026e0478027813600cc024838300ce0e2403182c3013e009c654409f80d21484292806509de072c45088a510fa022c13b8850804f026c01980690a42149403284ef01ee027c140803300d2018c1c1806707120b0c02487d9004e228445284190f09026e01d80f70a06020c2c3809b016601a400180e1111e173c58440e1839e0724063829d1aa2116c03a8aee813703dc01d85870106026c070809901e60fc4317836b050d03ce6a880f7039e0724063829d08b6020c4478acb15e601d62d7807481c300ec6a880f7039e072406385fb0a06019c03180e0813700ec07b85030136027c584409b81ee00ec28181cf0506073404d802306fa0e0c1f081d3156d026e1be85210706146c2bb83e101362ada070c5991611026e0bf84368077001c01d8032810707240e782a5018d01d601c807480ef173403080ef01e5009e024838906fa223414082a6804b00e42d78246800303dc012802700ee00045788047154501de012800101ee0e241c183f10c5e01dc019806f05860bdc58483f1004a18bc07b8001004e011c0418ad108662b5a041c001004e0fc4012862f00ee00cc039806f01ee) (q (ReplayFast.packedGroup 6 0x28dc3138bac8363043407a83cb062e11ec0d8873c862f0e8c18b47a3826607a22c3c3bb0b0d01de03b86ae8e7f0e8c39f477b80d605da3aec28507151cc63fd821310691c1e6508a6e8bbf1bec07a41398d2a211a086c3d10ada07fc5f380f5079206a40688243039211ec39e860f057a0eb46508ccd07160a140868139046621ec2c7860484a30d8412843c987a207241d88ccd0ef5078605f812f03c10cbe1e88855141205ea156c5b310290a16197884881eb03d448087e10fc61b9c30b856d079203445f382bb07a2090c3d1836b0c920ab4142828d049e17ac163848d0e0e163608080ff16490ab607a89010dce0f442b681ff04861e8c30b87e30fc2058406885d712c62f9c04881670df221ec6a680a10e12163415582ad0eba1cc410f85de90ff090c06885d70ada0f444b18be7074e092c43f47e18fc2087c41947e38fc6087c41a478580121e1249dc5ff0c6219f243dc6f903811c460e58ccd0e21212608688148f471e8c39e48158c3e0bb23d1c3d70f451da65b382f505e61da422744f585be0eec27a47a39202185c07a422d872a14e411647138a9612f20f1c551025e078a373c6e7043e084c49d46e792d6081c4d646a7875a18622ddc38d05f5078e06081e28a17046c28545878dce1c4c16f83411029113e1cb8676866b23a462d814683530e8c6af40f594e2292448081a901e907be3d1858681eb07bc16d80f481e30ebc0784267803600544bf41b1879e0a4c13381b114c2194c1aa8335067208fc03584e9089d03d60248a0512d628fc4d68a51072a0ebc2b080f51462120607986d70e1a0faa0f7c69512d60124502839514a226b44198835079e07bc346868b0a3a14542278a1912e21b9436c8a43196a28dc08a8a470981113e1e7829304ce06c41aa833506720de4175806b058e353c202c24f054d07be32189ad0ac214fc0248a05072a28243298a3b143207bc251815906d61b9437486e70db21aa43538cb50902045464e8a28835329c4524804903520f3c0e58a7301a2183c121856d04d60a4c42a8a0910922f9c4b181ff019e0b0412785e9050e0a241b5866310f6002c03284050c0216ec2274a73999a0ebc42348499092297c536c3af071506a634a8a7101a2090c4808a49009228144b58835106619d4307856d079e033c12785e917ce07fc160814d050e0a2419e836b00f206a434f447b85b61cc223cc54908f629b423c4a7185b629c22dec2a70bda16f43024a7192021cc2537c48b1725247e00d801501cd16ce00c801301d507be4d68a19077616cc48f81ef1b4e0912536c40309190c8e1a0832294d733341c582a914be187c12785a694d3188424f82ec94cb0b6c4d64a6385b62812530c267078e3352202c24f05120aac04c84051aa5297e2d0802105d9297600c800b0191296e1aa83a118851a8e1d780f4849b0934048828e84e3152c13842e985d20cda1f6c3ed0d45295e0a881aa866b0d5419a45fd8a9e17f201fc287007e0a32528c0d91359293e06c81f0949b0e9433f45fd8bfa18c433d43e98a9e0fa433f85f70bfa3112525c6330cf51a8e03086a306590d461a883e687270e4c36d4a4992021cf201fc03f16b106a608b81a888cf04742334a478c6e18ac1634a458c6e19c2521c3950a7204740eb4141807a0502251c3bb094529060b082ec89eb05642af832309ea07ca509c70b0dcd27c631b85a693a7006c00680c88b6f122c5af45b3935a247c0a78a188a4f0f04190c3ab0efd0b1e3078526858b0b1c19082c4818f007400780c687cb0f341f245898dc21d62024c3610b12012439e45898b120e7c6a44299853202ec22b430f8b6e16cc187473d85b61cf24e7c40319d526f611e823b058925fe0748c7884df0b8c31c862d04dd25c61dd8586808b010c022830e90a3153c36e4785800e03aa2c4c3610b111dee2a981c90da21e142f680d08e23153c1f485f70f0901960328098886f127c29444138dce0e4e27581aa825313bc1d481c90aa21b3c1c98413025210da341c3cb0ef5192e31a8b648bb703345b045898092176c2c487308bcb157438687510907120c28884dc8bbf25ac34a897e8b130e7c39f4201829a06aa024c049040221445b2430b81721c4401142e78ada32fa100c0490c7e012418585f90bfe21442c4836104960804187823f05ce0b9432581430b4e00f42f2828b0bbe19aa185c04910a216241d386830a960d8412583a704020c3c18582e5055e010c0a1496f85260aa22c4c69b05b625ac1af824b009218d43a6830f1462045429e80ad0c361622435c53910d5223629c838f10d704640eb48518c6a01223c2c24301a215b42eb87848d370d741f34255874e0954428464b801e00840a1463d874e18f42ff867c8b1302b40ea451f994228c224ec51f0172029a024c049079e1272281c39d01e5127616d8049078a1cc21efc39d19690cce24e864b0c5a1ae2024c2ef0b12140c1ef886d0b120b6c43583df00920ccc4d6883514320eec34d82c101b215842c386e50dd21b64354848308a228c4650896b073a32d454081150e8a18ba34dc3df00920ccc14982c700da353c66243338d360342024c36105b6162441a83df052621ac66a82c301a622344d6896f00d615841998a190776161c37286e90db21aa42418451146232844b5897103a618bc0548048911b0f7c14982c319aa) (ReplayFast.packedGroup 6 0xfe4398882e80730fc400183ef111e022405b800f003a16bc01c83d70f5e0f645b983dd053a009437b87331836100441580c907f233c4417440188b6031423784010a1232fc28287f10ace20d21eec3f1001e007426680ca87b30fc418dc0ff1835022600183f1063602242168c7c863702dc00183bf07e20f6421682830636305a1ecc00307de0efc14180b718160c6e2bf83e713e10bd614183be816f000c1df83f1016e0a0c17a842d07ba306a17ac3ef07ba303a12dc25b043e08243cf425b8f36084c3ea42498ace1ada05bc00307e20f6405b83dd180502de1f7842d07ba3002044c3ef18e5000e1f7808918e202dc04483bf19120a0c63082810006322c1ec827b18ae00e42d782830b3a163c010800f04b60a741668607065a16b437e87011a021c7401b85f504922f5464682ef0cc2051c647818106360d2212dc5cd00c2009437780ef04c20b4c1f387ae81130efc12d8a190506318c1ec80b710f6018417a83bf1432096c2158017001e1984002808906361c0438e83490302026243dc3bf143209ec12d8c5885eb0efc50c827b04b631641df8a1904b621ec37e82f490f70a0c14083ef1a02312c6498c7710f6318a17ac0b70b9a016c1df8a19050609ec21582f515ca2e7415e8c6485eb02dc2e6805b077e286413d828104b610ac00b800f07de0f64263809905ea2b245cd82bd18990bd60c082f506961c6c6808c930bea00e463b42f585e60bd45eb81af17e528661f783f1111e10ac2448a19091925fe1e68bf8891f11c424745a587f220ba164c515193d096e12d846d000210ac1f983f512fe14a212dc42b091d02de1df83f1016e314c13d8c7e816f0fc463d83f114a230ec12d8afb0856320464182bd1746123c22d8471016e2dc215ec5a50b3a163c0108017001e168400e848d091203ac0748543057a0b22528c3f1077e0a0463f461f8c3e10c42198c6a949b15a42944a05885a2d322d6c6330b59211632888308e271a4c02c88448b5b0fbc1fa8712877f0efc21585ad091a28122d6c42b077e12342d64a4b89fe1a64524c83100b315a402c49f18ae620d21dfc9f1149210b421883ef0856294c1df4a49885629241f88a55077d29264f883ef07e210cc60481a307ba0fbc1f88c0902021e5c1eb87ae877f28641df4a29981a30642178b4093e327c4502842b091228662a1879c940b2d4c1f883ef18e210bc63d49f187e20fbc5788a588b5b16b41f883ef169610b45a745ad886616b24e1c3cd03fd01661f883f500b126f61f883ef0bd6025c226479d8aca32fa2d6c3f107de10c4634458b8b1616b2029c0530056063c04244cd88e23212257c4af17be134460e44af899e13345f244ab895e2f042558bc8895f12bc2568c128f2b1e743ca497f8aca12323bbc54514990c4e07e80550eed00ee18984c90075160602b80290336021223bc2270ae9009e2c0802708ee21821f6c30b1ab22184464820f111108de11b83ec8e0f06fc383471f8e3e24d2373c2230dce2224464820910ed25ae16285c686b7050c1ad8148927704641c9886a853f0eac2a2829e8dff0f441ad46c1878a1a3235fc567078607fa2c1c14f1a420d0420940b780620a8c05b86bf0d82160c37b84228d7f016c05b86bf0dfd24d62e68d4490f700e42fa448f877e123a426c04911bd21261e881fe908f150c11a47ff8a8616a2178c3a105e11fee3a585748c2b18542ba43df87be369c0f947e3848a369c19247e1879a15b45f381ff02c21be2342c5330a5a21d434286f10d3221ba3b1c3cf0d1511562fb84548ebb0e540eb473d86d61d8a398c54d158d132e1d7893a824f049c26547118a820cc21ffc39507fd1c1e0358b9883db26f40f6413786c604da0afc37113850496092815e83eb035c0fa46c7947213e451e46c38c72095c2e246bb8c3e2d5200cc0190016032a154c23905511a16298853310f1009e2b780268caf01f40d6462b871e076230fcc75085e31fa154c23d05511866297852d145901160228d6082bf127c0af46178a6214b451c458d8b1a246c2808a348b1b141c27c891c88f714cc297852d12e9009e2c080270ade1604426821d10c9009e013820b10950b962c6847a85ab02b449642cf85aa0b3c3ff412d825a13120afc2e502bd177e29885330a5e25e22e8c5310a6614b44be45b19436128c51e444b8db20dc2212c44b084a112c47c821d1265112e114844a884b084421245998dc607ca28fc0af015624d218ac56f062a185c437821d10ad11ee5af80fd167d088e35d86c30446085c432435f815a251219cc5310a5e28ca18bc3a90392333432b838a861715bc6ac830b042208a4440430b909a085c42b42c5802216620efc39b03bd09b65218da7094509ae00980070291099e31589f084ab0f4438842338a96292a0d8c1cb0eba080a0b6cb650d8e1b42086c5b90c11042e0b6826d067103d62d885b90cd5012608680f50392177c23d873d079e099c1d682930716042c02487370496331412a82331ab21cc4162835f0c5e16c4185410b8bbe11ec1e780f50e7a043453281b102161a342aa856905b628645288a3b077605640fb86e90d520fac28f410b88f60f3c0e4873d075a0a4c1c58a5f14c609ac1338a650c3e205400c810b022234d430c85d109161a1430782c714d611642dc85ff0a52153418b821301b21c1a18bca51147e))))) (q (q (q (ReplayFast.packedGroup 6 0xd26249855709b50cde3c081dc864f156c2cc85748007000c1ea431d80061f8218bc003062d099e001826682cf000c0b342e780060fa2137c00304dd0b1e00182c6857b000c5234129800604a2150c0030541099600186f884b7000c31741ed800617820eac00303d9033e00180ce835f000c193417780060e1a0a5c0031a990426001814a81d3000c2d340238006008a06bc5690ca21a22062c0c5167a10b459d40c5886610c46044075821206bc01e8074816f04640ea409981322f7459c8185177d02666958b2f03062cd2044c34d04c9000e0018098806715943444021873221aa00bc5590579000e001803307a215b4010801706f901de0cd8bb8803b14cc15e400f829e035c5c240038d32000c2ad803300ee008400b800f0f2e1ebc1e28a0902ee1edc05b85010f56128c652876b0aea1a4c29687bf0de21ed2007c56f001e122c34c800301b2007434988390d460b64401401d803a005c0748003006600841e28a0902ee02dc062825b0f8e0544044425b82b21a4c04487d1171a1bc427c87cc818b1f3c412814f011102de1e2865306a60cdc1bc831c81132e3428385010e261bc4420400f8006007400b80e9001e036401980771725003e34c8003006601dc01080170f2e1ebc1e28a0902ee1edc0a88be08007022401987c5078a28243fb85570a02000c3ea8533057a0d643f5400380661f141e28a090fee1404010801702ee000c3f9800f02a61fb43298cde801f1f14010800f0d261ff432585ad0fd6051c3fa811b177101de03b87c5044e1e7a03bc21504221e5a019c033016e0d2403b84b90f5e08543f840b787a200cc00189bd0f6208ac110882710b21f7a019c0b700660f14441405989f200e63fd8a42806702dc2d680330d3220ba019c05900661a644184033816e031434c87dd00720b9c36e87f1103609b408e88230ca60d5c341866d0c4a00ca05bc0b7000626f441e40c589721a6406240898d321fc203bc56f04b61e541b4808900ee08843cf4089842a082c3d7836901110df619781fe86b71d0c3b8434b865e21221a4c22b042e1e7a18fc44b0ed90b9e0e582e681f7047407d42bd843a0af218dc3d114110bd628a86dc85e70ad43b942f18236160a15ec5750e960ffa15ac6e30ae909ce08b81aa84b318ec23a41e98c4e2f220aacda7148503ee2558bc281970e7c06540f7876207a2075c3d117f1039e1e885c681970f0c3bf40c786c21e9a062c1c9016e0fcc1fa8839007216b45b28529105e18944748115006700cc41a852d0aaa292427c84930c2a12ca05bc693013300cc02487ba81131cfc3cd40778e7e1f5202ec2210ae900e62958515006620d401c88390a96154c417805d14921a0c2ab8493104601dc2ba876b194a1d4425187f107a2090c321881309b901de3ee8033106a08843d7405d806620d401c88390a9620bc27c8a48807300cc349883480670174001857f007200cc03b85450f39017604485eb00b902262bf80770a8a000c010800f091216b414f86a31076207440380b70f3a1f7c0a480c7023a02ac5334033802e003c6a8803280ef15fc3ff80b700ba16742c78021001e0fbc00e86050192122422280f70f3a150404487bf0f6a01dc6128c110d2a12b43d78bc7078a0d6a03bc59d0b1e181400780b7003a032402e8489088a02243d9879b0aca01dc5f3825b0f5e0f141f386650d1901de0018017003a03a407580d1058202643d280b100ee2ca204cc7bf087a1a543d740778b3a165c1f883ef16ea2dbc5b4802d00ee0552044c089020203fc594408996c203f45a1405d8d6a000c04c805d0111026602e86b501321ebc34a87be813301741f883ef089a111c24386b5013202de0e485470f3902662ce858f0c0a003c00e80c9013220ac3ee80ad16c2086404b87ca81331a5441f87e7043e02b45b04089904e1a5441e405d8b5215042a283670b1e16841e2867107c60e7c3204039890e1ec2001c017001e10ac1df809907ae02dc00180e7007202dc02e80b7007202241fa83f109da132442240898ac6017620c88308073022405b800300720004062805d0196039e525883480bb03142c7803900ba02dc2ce8605105616b42d240cb88da1e7201cc039018b10ac1df8017001e032a01cc039016e200c05b82d90f5d00e601c82f501ce0bc400783bf0856022407382ab002e026402e80b70f5e0f64062846f106a03ec169881081f725bc1be879c81cf00e414083be80bb022401c82f507e20fbc62e83bf016e10ac00b800f013209ec1408181186a01745f681af17a20bcc1a5871b1a02071c1518c6d091e2db202ec3f107de3144576831900ba0d2438c80ef04be31bc15a82bd173d00e61f883ef007231aa065c3d70131031605b800309fe292201cc3bf0856005c007809907e200e461e80b7077e163c1f8800f04e6031412c80e70f5e200c06586cf018e1f740558b728197200c3d783f1001e007441580cb015e2dca073c3f118aa0e7c13b872507e2005c00e80e7174a0ad43d480d90fd103161f88c55018a0e8413b831b174a0ad418f87a901f6306a18fc3c11a650c6e00b84e8818b0fc405b87af018a0c6c5b940c5816e1ebc1f8800306d6317c1df83ef07ea0f64062831f17a633ac256882e863f1f741f881af18362fbc284822106321fc441a831f10450f6605b800f07de0fd400e882b0192) (ReplayFast.packedGroup 6 0x2a046664025804a30a2015c019066900a616481fe804b00a45a2802500562ffa014c029180e00b413f8bfc805b009401d4029804a2ffc0148c15005a00bc01b8703067600d201bc037183a011c5f2807319fe308a023c02517fe015418c805b04bd00de0128bff00b60cb2017c029009e3052012c029182a09ec5a2804f006e2f2c0148c1504ea2ff42d7827b168a09e4603823b008e307402b82f916c600bc3588d01004a308a017c029182a00b40288053005d00960148c1504ea2ff42d7827b168a011c60e805705f22d8c0128005053a11c407740478052305413a8bfd008e1ac43ab8d0107fa009422d8005053a03ba023c029182a09ec5a2802d00a201d201bc029182a09ec5a2802d04f2301c13a8bfd033600dc37b833b01ba2e5c123842f0b0100ae140802b17f900ee0158bfe805300a4614804b1846011c002403584ba309a017cbe5077e2e5a014cc29179600bc5cb8035183a017c5a2802911262ffc0158bfd1a0a01cc5f2841b04fe301a01acbcb184611ac21f8b6300760e243ad8b4517fa00d4613403b88d20012017cbcb007601ac031806f00da2f945a28c1d17fe00a4017403b984e341460e803b17fa0a045a2827517fe2f2c0ce8029009a047c2188be50992015404286af04fe1c1a01dcbcb00562ffc611846b0dea2d8c60e8c27007600d6151803501fa067402b82bf00fe30bc3588d01038e199c603403b84f62d12017c04d184d00ae0158b45005e3074611842b185900ae01d8c15009e30a401d8c150b5e00ac02a802f183a0be45b1806100eb01d45cb403b807630a2123cc1d00eb1bd4611403b8076308a030c061004a001414e8075185203be6c48c2c80eb11c461140618dee0cec028804f8866309a01dc02f183a10e42e985b519fe001c2468d790e9e366a017c02f00762d142188c26807700bc01d8c15085a309a01dc04f184500be01d8b45184600bc60a804f88220012017cc2900762d1420b804f005e0a0c603403b985217340158c2300762d8c189805b8566001461c8c2c807700ac614846b182a16bc01d86af0dde1cbc028824707fa2e5c002829d08b6123a01dc5cd00c203bc130805b05662e5c05080ed195601ac6c7402f80762f2c0178c268077173403080750dfa1ce4131803b1269013e60e828317ca16bc55f8ac1180e131c18c86fd0e3e1d5c68084d509ae013c1fe842308a9123e6b0860b18b6033223ac5e9148911b629d84510a25002e005800702f509be1a7826e869313e41a440b78a7202da233c431140911961ab846c82e715ac0b944618436223221dc5fb0a4110ae21d872a8767258c37942a18d9e0a82137c3c704dd0d2e1ce846685f300c417c433f8ad20fc434641098212345a167c1330d4d05d61e28a08803f0fdc230400f8f5a1f244078015003e0f2c0cc882102ea247c00787ee83170f3c1c540c981921cd43d682a70d321ee2064c2a701920f642158735079e062a154c33f05be16ea064c735019108e631a874c83171a6424f40c9801a006c11c819703160322153c29f01f508e611e82391202065c1d782a6847f037c5d541a58d2a0b6c3de41a38ab634820ccc1cb07a2333207bc55301ed065e0cb82db05ae1e820cbc7ad05b220020cac55b042a07d20c6c20b1485062e30183af055105f60be819903460694597417d82fa2d240cb8b3082fb05f40ca8bce830706340c1818b032a2ee20c1c18d1662060c59b418d8332068c0c68b2a81f7240407d41e9847a08e42bf81e9055211c415341e98b3e164411e823913a6181415740fb81f61ad4167823f056e1f2441b88190b22003400f85a30c82051c0f4882c847f1a5435a823f0f790b3e35982cf01f61ad41d9834b0d2a1f6a1a5c21b040a0d2c3f743b3906e086c3f242cf81f61f2435980fb0f8208241a587c283d3046c0f440c5818a28a211fc23f0aca151c11a81c901f6003400f85a303ba15f40a387670942327c1d684650a5108fe3ff85910d6a167c006823d047e08e400d8605019216a428d82ab07660e2c1e782cf093d0d2e00a801f0ace0d2a237c46f095a1fba07dc48f0d6a164400685a3095612cc40f85650b521acc0ee892b08ea1f943208843043e03ea259c695095512b610f87d289571ad41eb881906d6123c3ff86b3106e1f6c29f83970b3e164400682390036181441480c9015a1da45b5449f85a6203a247c48f07ae1eb223ac00d003e11d2247c6b50d2a1ef223ac5410a8e05220f9c55f02a207ca225c1c50ac2112a237c46f0412084c3cc446f8fb6081c3d6446d82e2245a22ac5350897114461b44478a8a0cc2222c4870afd10ae0e483b119990c8e16f832288270cfc27a440184ca2f9a1a6c5d302b90046008800701910c36171834d06190fe61e6878287eb157420c848485370a6c22a40e78ada039a1f9c64f0c221d8a1f7c4930d790e8e1e083588213042434641578746151c0ab83ef193d05ce24f817309e10fc632e865b01d10fbe35f83bf07b50fa62b286c085ff159c17f43e38ad21a22086c5530da22d941cf810c83e7083c1db841303e50f762b285450d1a042434743d980921ee2046c093011a008a1eac67f0a2a146c3468ccd019d0efe050804300050e7e1d780f109961a042fc80e88213175c34085ed02110cae329832a80a3014440243878bda1764074437d840e140a1a9c215064d)) (q (ReplayFast.packedGroup 6 0xa9e204844c84d309a405e801485470d1c43a885d022e22c20c5c29303150a862ac83ea853317c40528458850706544b889e484ff154c32a806c836b145c0da427b8c0217ec00d426984d2005213cc669060619ba13ac5e30bce006a077c3cd01dd09be643843a84d3052c22b424f82de093a05fc0b9017d033e18d856f019e05d437340cf963e033a133c451094a117a127c1650029033e0ba80ce848f052c1c540cf86360c2c123824f0636085c34b80cf1115093e123831b0616033c126c6931195033e0f080ce848f0c6c0b9c21504560b4c4c740cf91d2336409180b9002a05bc060c651018213ca050c0b9014e1464067406f83c207f40b584f302e635c40378517002a02840674231804615bc351848b0462215412342318086065c21e823101da2e4a123c043078a008c1d281cb020615b412180d11a3a04a40cd85f3048d080e0118735008504062a981008087010c0f6c6b5004506661d782708253132c01a410f806a1d8a021c1970086012205fc0bf0029010e011819700860854115822113560f244b440438d32065c021826704de25a4011819702061a8c4d58a2f0023122c06c80ad16be00445c9410389960344074824280871a64021410181e20f3c1d881c90c9604045b286d10c5218c42c5804f03da344404182ed003203da080c3b116ca17f40298629020103c6265806d01e20406027864f0ec5010e01183c9032e26ac2ad8b650da218a431880430d4617e45178035040604a44f740e98c92013a06ec3b10c9609c40a340c589360662045c11b0355019630e810f0941012e2ff85f90035008e0cb80e900ca065c01183d700870b6413a402380ca0f5c13c810300ca065c16d80431356008c10386b312d1008e02189ab004625a41ce83cf0656285c4d8822f0ac203644b8860f09021b9401a8a2f0db2180412780dc80470dac6508cf1004609a4045828d037a17ac2078073018a09ea021c3f90ace0f340ff80e300aa0dac048824d037e17ac1a6804b008609ec06280ff02022c84591842d164d09ee16d8a2684f3099c0cb41038d26065c08182d913b1097e23a80348207040c03281970d260b4c12f89f684ef0f3414983ad03c200a408f803700aa1274653402982c2048c0144103832e0b6c081427585b62732133c2d305b627ba0ecc39503b100460088d4e84cb0e8413b41ef840e07ba0f0c3ad03c1097e1b487648463036406d899083eb184c2bc41038d2628ea032c065032e03a648082db1479019634a823b0ffe019449280e9123a08ec0cb879311de02b429d85650d961d1c370837d11fe032c21e81dd1226241c118892881d3019448682d3032d019612f806501d21ffc11d40e981d2040c1e08197087a099405680ab13ad03a6081823b04ce065c10c853f078a15941f486830c8607d44fa89b5143a0ef40a780e906b2282a0fac5650d06065c10c85030dae32940fa82d3132107d62b081f51a42279a133c23b0ace0f0c35f868312d5099610c84a90c16176a131c5370c4e113a081c23b032e040c3ff897682071594341895f020624e410681fb8ac203640fd89708207032c0ee895712f60e5c1a0811b05be189c17d8cd70dd901f6362810280cb065c12f8969043208ec03289ab0aca0cac0ee8561142e28d41dd814f02320f7a032c23b04be25a4132819704c628bc06882430c1e00d42f48445144e01f413382d9139a1804061806516ad099e0cb826704df0b644e642678486034430780350c02093c1554265832e0b4c4f74263843214fc130c5ab0a05097e359823a84bb00dc14c4247852e06c42d982ec847b15b468e80d1009e17a41ae87608477065c024869312021a6451e41e99b4e0ffa0f2c14f064d074e2b0820280c70ebc03141979202231c0cb88db03ca0f140e988dd03d20ebc6ab420381be1dcc0fdccf907d507a646d889903ca074c46e83a5059a090445241e58d32231a0e9c69311b5071e2c38d20835f0d8c3a241a58c7a096c0cdc5d70e120ae20ccc12b139d065e35a869511b905de02780d082b717740ad416786ee28220adcce7085201bc059415785d6203209cc58b0e1104a60278762819318ec30640c181ae1b442ec806b8762035c02985ed00d501d603a80c907c60f3c3fc40bb82de336405d80c10029049e09981e503c623041bc80bb024e015400a83770efa07ea08fc3cd006e07ea086c56d00190426466815a81fb363c1d982c50ee903ee2a2857a811b151c1d686df011a327a077c037040503a612288870645037617081d2801b0f141d2854f0019033e1d681e6801b003408440c9801a0cfa046c00d077d0216006808c80ff00341c34075801a0fc2036c00d073d01ae006810c80c700341ee4061801a100202fc00d02ad000e006800280b7003418e4057801a099a02ac00d02cd014e00682e680a30034137404f801a0b1a026c00d0579011e0068128807700341504037801a099201ac00d019d00b60068176804700340d7401b801a03a200ac00d0045003e461887304122212006c901001e005400782a7106e1eb40068196801f03240074015854e0692007c00f027220ca007c6990d2620da006c00d047a005400d86950d260f6407d83a7033200b401a8973062e3594007403581f60e9c0f4402d83321fbc006823d002a006c1e78317199a336c23780d9005900be3498048805b) (q (ReplayFast.packedGroup 6 0x28d415a8a16810f156c002802500562d9431285530a5e005c0cc864b01e21634179857502a21db419385cb077a27b428589da80570f1425a802a804b14bc00b890105e20aac2ab850102a208443498575064e1dac1de83bb0e1a1d444f98a1b0ca63444307861108a20c4c23f82f7083228e4515834d009a126413a4005802e001404384250116009409d8932804b14bc2ad81a312d214040a88575064e1db41dd86d902be194c18980248347156c297814b0a0205442ba83270eda0eec36c815f10120be20a5c1f91399022e0028087084a14bc00b808b126626ac2ab85010aea06643b5876d06ba26a2045c52f002e07142ad808b12d214040a881990aea0c9c4b3876b06e60fba045c55b011614040a88575003a0c9c3b683b506da1b64435833503322802045c55b033216342ba801d0ed6280c65288090639021e2b780270a5e005c0d1814b027624e42ab85010de2021c2ba893712621dac3b7849302a61d4427584dd0116190c49782f50d8104ee29781e90aae14042ba876b0eda1b642e582d506e202dc09d41e983f226220a5c017034614bc0e2855b029614040a88575064e1dac3b6836d06e60eec36c86f1010e07a41f7895c83d30dc443589c68297005c0d183c50de2021c190855b0a5e0b9c0a585750a0e25ea043c3a50d061f6468885150c62021c43841ab8ff60dc20d1c3c507c20cf40d181e9066a140429785570aea1dbc275876d0b961b643b5819914b60ccc0a981ab050624bc08d89368507140429785570aea1db42e586d90ed6007405b899683d324e419a8199133226e42ac828283470f8419e83c50a5e156c0ab850102a215d4193876f06da0eec275832d14b60cd40cc81a312a6046c4ae41a3803a24ec4fc414b8296141c5108a0f03d2068a0a5c55b0aea00743b589fb194a068a002c52f002e052c00282f10a02155c155833b0d2615d44b6831f13a10cee00b814b000a0bc4280852f0ab60544349832712da0ef41dd801d13e6286c4368a0685e31a4c51e414b8d260cea002c2f10c16005c01185010aae14bc00287fb0d26052a002c02302a214042ab852f0aea0c9c3b6836d07761b64349800501e60dc444e400592c2194c189800485e315bc0138017004614042ab852f14b61a6c17887fb0d26266c1ff893c85e314042ab852f02a20c9c2ba83bd07761a4c4b082f1074627a21bac5cb0a150dbe08b839286bb1b642e580b6869b015c3344313838a155c29784510aea0c9c3b583730e1a0c4a199c33312610d1e0a9815113390bce2ac852f13560bcc4f7414b8296262a19fc6270a150cee10e821112790cde0be83fa827718fc4c3412b8d262742077c115027604ac0d5814d01dd0b9e297876b05ce329449c81a312bd0cd61d386350572132c2fc83d48667268405bc1c3092621ac05b811909620dbc21a432d8a02084452b431d9a42285a189c47f09a61c8a173c76d06260b9a18cc21d044e21ca045c3410115005e58f8016862f03342db40198762154c66c8c5b11d209c400c402b8de20c8401542b58422156c15a43138ed61db465286d91a4209141b889be85e31dac3b68ca50db2348412289fc85cf1b6416ac24506e2260200bc175002d0ad628382f08507141c00e4231815e0b520a5c3711279029e0a580a68403085414141e58ce611b20bec2db05cd059e0be82b482cb0dac64e40bb82ca02ea067c38d019d055e170823081c319340ab40a38a820cda02ec53300b901d610287e28077072401d40178d32005c18d80a313d6242c4c782eb0a5e197c4f283bb029e0c9c28389ed02ce09c200bc699002d01ae2ac8574802f005c051831b0ad2194415580e10451007e054801e802f005c1de80a306360c4c32f8a0906ee09c430c806b142a0794516406b8ca215a407040178636269c0518313002e1b4403580750b15005e504837704e226a4283852f1266080400b8994840328241bb82711352046428380d70ca215a4297863506660ae436e8517059a260c2658559187201fc2ba866b09ee1dbc19e8200862724642b488f90ca20382181c25719450bee058889085f30dc412289c082bf057c4ad42eb8d2627ca114c6931465051e08c8a0081470bac10b82290636028c34a890280331b7400c814685d70c6c05188f104220aae34989ae81bb33dc1f540a38ad2035c18d84250aa633644748c5b01460aac06e42e785a60b644dd425385b22722020c2530b8a0104144402b805633620aac1551499079628381e4848f205412342e180ea0f9c1b38074859306fc038844c856b30145968b39033e2d0214ac52502a90a0e2ad82b5032909a628b81b506ea13b20aaca690715029e00a80bf014d028614a80a0819f0e5c1ca896c80eb01d404886a3019e1a64461831b163e22040e9889e81c3114406f80e081231a64126407585c215a43288a090706024424b854904de13b4173807481231944067856f06360b846508b1f0d46197c34c82c9091a09a40aa80910d2628e4283892082ab1a4c51c89af140e25b40aa828285cf18dc2f4866885c31a642b7848b0593033c18d8b1f02490806275820084d303b409a8b94824b03b4134409181d6049420e80ed012109a65c9813581b2036c4c7409186c609a409a8091037d0b1e298853312d90afe299852d12cd05be27884ed02de1ca215ec391071e21e2155c1cd086d) (ReplayFast.packedGroup 6 0x1b7419a82b9099614541bf85f9005600d433585cf0d11081e19b81f1040e08461d383630c6a19f426585f9006a19b2103c69913e507c610381f1048904362808211021907c6103821f121200144c686f113be05d44f081e589260544283852d0422156c0e28575064e1dac3b68373194a1d4436481e503e1087e103869913b5081e34d8206821b043452742078d32087c103410d8dc601aa006c2d7127d001634c800d000a04344ed82a50489043637f8337034a0baa002c00d0d3208ec48480050d32003411d810d048b1a4c4f1410d801a1a6411d810d13b508ee11d80cb040d08ee065821f90a20baa002c00513b9084e3a58bb2840f242c00289ea821f15b40e5810e83ef1a6409cc693140d003600681390d320b4c45582a503ed00be31082ec801b15b409c8699005e0b4c42988ab004200340fbc693116900be2b781a9079222ac0178a06827321fc1bd86ff0d3204e40fac24d0d260b2c4e841e588fa0d220efc4f909fe28920e8c451195d043e2a7810e82730eac1e88635066a19f406882550271049e2d980b281d713e43fd40e78d2a22d2052cd8f02c22f9c075856d0396154409380e7014a14a425085950b3619240fa419b89f215d209ec06b0e920fd2022c6cf008a1e42063c63b027a031a0c8c3bd0701062e1e5865306ae058e0b182e882270de4089412997862ed40c88b2c816b02d41c28640821f090c0688649038221f42fe82710c6608cc1bc83770da617dc01a801b0d16173c3344053879e17f4087805306f204a4027829b003504a631486d2821f164c308810e820713f449d40f588a2077a02fc3cf00bd03c606f83ea81c334443298357009a19b2046c36b19b9017e0788515134a1a3430781288097013c4d2402d8d06194c68883570a3a1454308860f01c2006c31880f50cf500ae28b85f9009619e409486228033040c0cd801902ea00ac42d802d0d6623ac103871111f500b601589230976249c42d83e90d6623ac10388fb0d3624440a28627023a084c21e83e70c16198c5ec402b856e12ec01585670786258c35f805f1a3234741978a5d042610f4027860b031617a45bd402b80461acc015808d0aca0fa43418d1d0d36124c188802d04762384472821f038a157c06c81e507761bac0fb402d828a349415181d1005a2eea11dc535040e23d40568627089e334c116421f91c2056447241d1828a349442982a31776189c2dc8bbc814715740e8408d90c6240c10388f2805723f442e820711d900660cd8103003200ac046891907a2018c34a8926811b066c08180190056028c42b856717ce363c1e8831b011a018c0ee804311ce248448d81c30a7a02b4339849308a2157461b40a38206066c00c802b17ce363c35a808d0d2a028a109c5671b1e0f44195831b12d5077e2ae8b1a814723cc10f886280571acc18340198336040c00c802b120a0b6442b402b8d2a111c4908863043e23cc195802a8033006405186951231028e0cd80190a7619cc109890511f20e6c0e286b311ce02c422885610d9630dc0ef87470c4a1b840ed8115094e028c48d42138d2a0066081821300320c1a109c9211206084c43142298a82130209dc53d02750696068824303960692081c103033507ee473891b023a243a081c6b50205066e024886082072404081418b831602bc05688e28317212c058884e82071a7c0818695123214ec1958857031623e4015826111cd062e42b832b03f62452081c103124104ee1b880b10c35040e16d88628057034418d8547005503f60e483ad031503de3288032816f00840028017034606a407b819b02f202dc34d813a816f068c0d480b7029e15bc1a0848b06ce2fa207bc00503461de401040b78d2626da015c56d07a203f2010c0050632001400b810303d208ec11481a3016e0f4412186430d3214cc2808a1502a600ac4ff863f066a28b44e482f70b12008205bc005020608ec34c80050a66005c0f48501045203dc50a80b7134d08ee34c896484531a0c2aa81e90a02068c4048699003a27fa0f4c699145d068e34c8228829725ac6c7402b848a1b6c27581a300562852081c7350d36052c2b78017047614042ef800510aa04ec0cd834102a6040a012c0250ae9052e34d856f002e08ec28085df000a052c07b81e9000a066c0a5c56f14b6202a081c103029507a60a5813b03470d04081419b8d26287a0a5c69312f104ee3498a0c82070dbc12240f782a605444cf40b787760c9a045c8b901562712002c699000900ae1a28272800b001404583c90055022e4808005002e00ac04583150a5e090c32180b712d221542ab850112b615d40a9876b0eda1dbc3a8872709d6205c26e89670a22124431f854b0c66117c4aa83f7068232cc26240b78a5e052c2ab85010aea1dac3b686d90b960be41b880b70c7e272a045c02b000a021e0e583af02060f4406882431b1e066c0e08285052d020e349896c8057001448082430c86005c17885010aae14bc0488be71b1e11dc069814d004b17943b54005800a0094015830b000a00940158b650c4a0ec42978017010626ac2ab85010aea192c138876d132a0dd44d44083800a009401586d116ca16e41d881c90a5e005c2ad80870c1217bc2f6808b0a0205442ba83270ed61db41da87510e4e1a2c1c5864309ba144423180a901ee3444041408b8762192c1388d111406)))) (q (q (ReplayFast.packedGroup 6 0x3143bd8be2805f2404017869905d500be48081f50ade007c0f182390122065437286d907fe020c65082cb0255007e48082ef027e0b840ab8557003e15b412180d107a221540148083005e1a64349803906d604e2017c90105de04fc00f856d04860f4442a80290106033c0ab855705c21a64349802f007314cc01c402983960eb44b181e10052091a017c90105d614cc00f80d10486193c2b681cb027e055c2ab82e1012215bc0ad85850e1217c406d813d09021a740d184030a9209bc23c849b017a02142f5844c803f04fc0ab855705c2240417781f502c61a64349805701fa042c01785b101861b9465287270ed6007c2ba81f90672185c2018730803f0eb417086c7059e1534099818d0346007c25f40579202058c34c869301220fcc0fa813f02ae0b8404180cf058e03ac12680e1042616c406183bb0dca0d4c0f786d909fe068c0ec875d0d3a02a408a8403088604b42fd805682170eb40e48293079e344432983570316343c085804f017e10120c6c54d0f45058e480869905d60b4c048413f920204ac16c8090807b13e401e41398c1e013412f866c81d7155c075818c803b14042ab801c81ab13e409f40358cde19c42e0803480f7132403d409f93da25444dd813913d501ee15f855900f615d416580b680f71db436c816305962512012c06b004a1dac3b780d50e1e1d44275809f09ba137c0d6849500f608da10bc55713e6248450d80db077214040a98232827b13fc09e41ab853214a20cdc78704c504fe1dd821e827313e40d5401b841604e410e801a826f0afc2ab893312ce04fc0cd40898d320afc34983cf0aae13240fa81390d8e085c34883630aea1dac65285b11a22194c044860f009e0534322827503fd012e1e78259026e1a4416e85c3009506ae29981aa807328e43638038832303c467c819082571a6409542138d32084a041c6990105085e10b8244846708cc191414783f6051c11ec1170236259a012c557004908ce38a87170d521d4c241415b82b6090a0efc24317ce363c32180d3029a077a09fc76b0eda329436c84a3027d08c61548a130945084e3498a1a83bf155c0ef87550d520a8424284191445077e0ef855709be0bdc20c8a2483ff1a4c0fcc557145610640fc850f0a1a136c3aa86a908fd07e62ab85750ed61c343a884db0a2211fa0f2c1e5049907a6328816f01ad04a60c1812883c7082c34f41118a6e0cfa00dc1810035005e1778016805f044401741d58a2a09a20bbc4ff183d05a646280ab1395058e0b189cb148627020b1c37103d228b408e89fe82bf0d5c08583c702c6005209fc15f142904c602680d0825b148c675411f82d22902089c5dd02b9029606885850bda08ca02ac0a503c6044c0b0825d00a9044e1e6811f03fe048c014851d02250036168800c81cb1cec2e840c3947a056450d405182620ea40e482e3078e014418640b7939613e44e6408b8462147c4c2405d8c5a05da023c305056100de056808a8057006c01b82ef005610f410583cf0669006e01b82ef005621b4177802b006e017400d82e102f2011a02ec05f016d011e01b86a301ca006c0ab82ef005607d41e7869102a22a941e787370526017406181d50c22011c12d40e5806e0bbc21e802a80bb0a4c662404784f60c0a01bc03700360bbc015804700ba03942778b1f0d26082c34c82f103ca28e2072c04707520bbc3c4802a80bb0ea412081f4808f00dc00d82ef0056011c1d1820b163e1a64349808313a20b1c17883cf0d22156c280815103ca28e42ba83270c761db41dd86d9143607a41a786531a220454335830f009d011e34d81f4806f0bbc01586350a4e21445b2802180421a6448c890503f2239a00dc01b05de00ac02383cd0e6e072c14983a70b9205dc38282e1006e04fc030404785de00ac00d83a3079a0cd411c4037879a072c14983a70b9215b4068825b0e6e180412b85e909421b0c23982ae8037006c31f82ef005600dc05b863f079a0d64105403d8426017201bc01b0a9218ec177802b079a21540688691009e04fc2058be7006e126c096401b8036095411e82ef0056006c01083cd04160ae46c780d10d22013c6c4803c80370bbc0158be701ca011c177802b079a363c068860f0c221a4400d85e90079095632580cb047108f6177823d005508e605b820a827f1524206813f19c6131400588a0840f1aec30f846716a105de31c817680a33694028403d86c20944229803d195907a61cc853303ad00ae34d802a80ef01dc59b402b802e07c4002802b040d01fe2f5828e805707a400b85570992001411c864b0d4618f431f82b90dba18d4015880908f617e428b85150fae00d435c868900fe12bc2ba876b194a1a6447c84a3122908e60f4864b047200820f4c01703e200140f482078416081c28081f5077a054434c81f5058e0c9a126c6931471081e103820b8d3223c2103c1f509de1a640a88501077a185c19341f58d320aaa0f4c1f10c9621440108699059a241200bc69b03e2001434c801705e226ac325885112d207a410581d2802f1a640fa801704aa09340d181d3042a081a126c01706c6093212ac3630556093631a80f883eb1a640fa42458416020a11dc30b0d9e088a103c30b044623dc12641f585c221440fa41f1840e07c434c89db06d21a4c1f089e2843f056419342078d361a4c103402b8c6a) (ReplayFast.packedGroup 6 0x150c044c5a900b10036006894502ea252c0448866801b022c4a58b1f0019027e34a894e81230d1408d81f2811701642b286831286157c1078695129e0a7c4a081c70c860104006408980b2159434189430abe083436083c50c86071c1ac894080ef022403b81a7033e2caa044cb3517d606745db40198d2a0142002c0050031021600288bc81070014453407b800a2322037c00511a501b600288d680d700144444061800a22ca02ec00511350166002894c80af001443b4055800a2182028c00511bd013e00288ce8097190c0204049852616f466540458ac2064201ec03d00830f3c117403d81d226c201cc005008200f4010c0210406007401c402b8042080c0fe802b17f1010601082031366009201cc0d7018202ec0b6401d8972008410186510042080c01c804104ee0a4c0f083ad020215a41e78647052a05bc278841d049e0074050404183c20eb432c817102be06d405c81e680730084101803904fe26cc01dc005008100e6010820300de03b4010820300de07841d680a1049e13cc5ed81b5193e00ec20e80050042080c65084891ae600e4020c049008100e601080390405007614983ad0042080c0e483cf0c8e34d46a78cfd0c1e0b0400e840508ca18142a8815480830014464803d8d2a237a01dc12f0246029a01cc03b091a1ca401280388077154c20f806c80730014453823f111100be16888a880431acc017885f004100be0148695000a2134080802080570ddc2ea4021804209240178695005500be0108249004a00bc2a38331004100be00280210792237a010c0210d2a1acc015c0050092001425c88c88043008435980050092229a010c2d1004100960028048804312e40028021004a0424014402589720092014c00500922322012c00500421b3435a800501da15744d68a31119228dc24581c501b21144249853500720faa010c6b3147d007e2e0828a803b0eb405f8cca8037222c06d8992802f036400f401185b60b5c44b40058d320044480801d002e00141e4864b1329001600b8011120200740fb82ab000a15b402e803b04720d8c13b804517cd005e48080170042006c01588510c7e009458f805f016e27244a28037044200a2012c01b002e240400e800504460092015c01b00420044480801d132a270402f8004803700840088901003a07dc15580830256001402e83cd00361cdc1b1872d00c1008616c8017802224042b78091009e2204342886f10a218fc0d2831b0386230c4628891019a010c2ac848b016229d40e840118d3200f4017821500560d8c01081eb120215bc00888090c9618fc31a821101f20334021848b026e2d7c0558036802300bc10a803d0056008448083390022005c58f80510096010c10980d50499005e480801d03e2005c1658201025613e4063824c8023008448081a3005e08540f5856f0022020a01ec699120200740fb802f042a00840f5802513fe017c08089c1015e0102017c02103d62404048804f0c96088c0158211005d008634c805503d600f4015890110a2024400e8021194204ac16581f1163e012c028824d0086039406a8212804301540f5803d005624044288091003a020c16380210256055c02b820103e2012c0444057920213e427f824d01921a72010c05503d600f4015890110a2024400e82cb03e22c7c025824d0042010a02ac1eb120200740fb8053009e085434c8024809f240400e8699115501062b78215053a0c5a01ec901047500e654581a0806f0d7c4e440298a5e31241ad806a8043155c01e401f81be22a200ec56f1202007400f8021163e017c08080530086088c18a848b019a090c0688d8f17ce190c324814d01a6013c2f4863100520b940d98670805315cc34c889110de230c2f280b10e823122010c01f004200744808029079205ca014c01f004208ac00e890105de088c18a831b014a363c5f38029008605843c281df02920592010c699003e007448082ef113e15c42b7802105c20ebc0cc86a30086231424588c3092600dc1e4855303ce03b444080a901be2a2c225403782fe088c18a824307a216146c78649023e0a5a010c891059a227a00fc6991202007400f805f0202014c017856f09160334010824301a2192402785e905b2094c4a280ad16ed0086480801d003e017c0808053163e010c017856f091603345af8021005a00e40458137006e09b40b440398c661cf40bb8104805f1a64448886f0276230a00fc699003a2404177801f004a0c6c021885507920f4406882430ada072c2c280a50be600a401783af14da0ab40d8402f8aae01ec04f402981a216142f882430c9e1c24052831b0ada072c2a7810f0cf6139c09340258ade049424586a3066d007e00e8901113e156400f888107920c6c052886f0d0a010c02c88c4803f074c16688c30d46224200ec90105de024400e8215044e08840fa820b010615b412180d107a221545f380550052192415d860b02fa016c02785e900820dac01f401d8d3200e4159856f1202007c0f1802f0636010c28085570486190c42a856d0472024400e80830d26286c0a98341004a143430b84dd02621d6436a865701de110c34e402582a614042ab802480731a64480801f005e0c6c02182430c8621540488693042d00be480801f005e2c7c34c81f50ade078c02181510a0208e404881ff021a03640f282c7172a)) (q (ReplayFast.packedGroup 6 0x2e2041c06b036d017604b805c806f00dc058800e80470204042802314fe12dc643402380de008c5c181871739008e0378b8c803301ac0de4011815e0062006c02316ca02bc06183af000a033427e808301860ebc5b2809d001a004205bc4bd0986126c035814080f702dc112821912cd01be037819f03262dfa01cc03900ed016603580308047010c04e8022805300a402c4071916e0564440405780ae270a035c097004f01ec0138076804b0094220807100d5027e030809f0d0102c617d886e813f0ddc05d4055813e1a5402a409b82f202c40bd405980b2026a050c34702a2054c34a89a2813f027c177811b0141031e144828f06aa0aea016c02d060d009e01c8488803b007401340c58452009a061c6a1004d00f601e802680830104013406380c6009a060cd69004d00ce0198026817f03ec01340bd9866009a05dc22f004d02e64d8802681630bfc01340af888a009a055c3f9004d02763bb80268117077401340878d6a009a042c541004d02062b2802680af159c013404b8a8e009a01cc543004d00c62268038805f00bc2138038805f339c226402185b600ba00ac1cf039a005200cc5eb0115003e00788af00321a6c4614019801e22bc00d8084801f006401888d50976021c44288c3001e0014107803111aa02bc00c832b00da22e40cb82d109ea012c451400f918600c446a82ef010e221400c802110e6003c195806d1172065c13688d105ae1a9444a403180ae00141cb8673010e22140e280190aca0cac03686b31172065c43982df077605642af853f0d2a230c1e283e906ca077432183a111a222543138493023a19dc3c3878b0f1e1c3c3a8810701021c8c38586ab0652138404e829105fa08b4018823680af021c4428019065601b445c81970abe015c3598872810f0064043832b1171021e05888af010e00141a082df0156230c0d488730032111c46a856703ba01b446881ed02221ab41a540b18156032c46140af91860d1400d88ae810f0064043808507ae230a055c0850032021e2a285670396021a00ec9730039029e3598026814b0cac01340a3856e009a050c97d022e027e508811912b1026601387ff0009022e04b873d06d619bc0de8429059101d603a8ba88113022404584d109b22e8a045c1b9171102265d38bb1099e2e4203eca3912ce029c1ce807d01e501d65d084cf17150096243802500e9021e3888d8f01a2090c5f380650355021634a88d481072d745b984cf16f101fe34a888a80f715fc013402989f600a202fccef00bd014610d805080ab01540fd406589ca019200dc29f004d005e00b801a80e7039c455406d804e2c7c07b806d0ca21d3c11a857f013e06d40398cff0cd2108405a406d804e15a4328832b063601b413c85eb00f615dc05281e903a901ee328806d04f217ac423848880db211c3288a0906fe0ddc1b0808906120a0403640778b52009a03ac487003101ae03581bb000900b66aa802d11020814437406f970206245c3406d837e059c002406b813201ac03b404f836e013a035c1870326063c59840618a8a009a02fc4e302ba0b0a02ec5eb006a01fa02cc4190051015e1dd814f011501560c080ae807701cc5fd4039840e00a2013c0250033009c34d803b0032192c013c01900c2009c03d803900ae01ac1f6805d16ca23a4312811500aa02141188043163e02c202ac01900ba2d9402b806b004e01ec01c805500c2197c0cb863300b201b202ec0270075015e013803b07920062029c493014500a6456802880a3054c1a18102801b00344ba80ab13a9013e0508004805b083c10d8864802300444624029804a013a013c6fb00330064013802904ca009c00c8087007500a6013802900f600b41688082805b017c01d4029804e0e8400c83c3005215b40ba83e5029500a642a8018804f240402e82d700f50066014806f0032009c0e9806a804f00b40134019805201bc013806b00ae020c00c802d87ae1b9a00cc01906d21d9409d805c803301ec0288085005a0062028c07b00a21b942518b1f0085014636c83710d2a017402f8050805300a403d805300ba1a8c01d40538d2a0b340288053010500a61eb802780ae009c03780290a7e02f402a806b017e05d434d819700ea0182014c05100a61a8c04182cd00b9009e05e8055004e01ac02b853d0172014405d8197064a01d437280610db21a6c31f802908c201b205dc02700d62c7c0e98082817302ec05c40bf8cea00ea05dc175017502e605c80bd80d60eec1db808506a201ea05cc06b00aa065c29e807500c202e404183a301771a5403d40b980d601540cb83250dd21aa42af80f0816f231410d8874806f003401b80ab12c902be0a3823d12a902b634a8878801b02b4057800c8163020c168807a814f28b40568966814b145c09040a1830604a40508185033a2f8a050cb4103122cca04fc56309da145c11a409186c60522045c117040a0f7a044c3610cdd016627e8090801b022c006892d00b202241ed80d30976253c18d869b0e2211144a589411292251c1cb86270dda157406e408b915a0162044c945001a24b402c8447013d0036006894f0d6a0162006c00d0d2a2512006c00d11c6071402c808b128e15941f484bb1176190c4a789410ce614ec0448541129205d434182631296250c3c3878d0abe056424987510e86099c26e408b80b2) (q (ReplayFast.packedGroup 5 0xcc068866301da005c00384e300ce01d40128030800f2404068801701da009c2f580a50072001c04b8009800a00b45c740078066198c01385eb0519000e01385eb0086132400184e3004233a403480070cc60a32003c00700560ddc05c80430992000c010811302b6009c2f589010186005c5d740078006010c264802119d201a400380130016138c01385eb0072006c01e801f0e7a002200fc663003d006e01086870006177402184c909c6056c01385eb12021c2401b80170036018c05e8663007d00de00180430992008408980270bd62eba010c0030016010c264815b004e029401c8901011a00cc02080ed000a117404f8017005a2e32005c043099200ec21480328013028c0538143009d000e0138009006e004401c80a7007a029448080430992028c04380ab00ae026c071800b00062974128805516b600845e14037806e013401b8049001200f401385eb008a00c2026c06b009100de0528039120200dc026800500a3021c016404d804e17ac02c8009007a009c022c5bf0e7900de01385eb17e100b605080428013028c01385eb007200b4018804501a20f441c28415001200da022c0270bd624040768baf010e005a016c027012e011403b80ed120201840258017005a2e52022c027012e0dea00bc0170d2a0112021c90100da010a024c06d014a05e2007c07d001d011609a800e806f02042e3402b81021a3a014c0810a51008607f800e803b0b4c007401985b6003e04380a71202006400e889f00da065c0528039001e00844408071008900860518019120221bc465867300da065c00c88c50072003c29e81c308a21d7c029401d810200e400789010032232c437801d00da065c1e780b9007a0a4c2f480210152012402f83a7115600a44628085018201342448407016e00c2014c6730a7a070c07a819a804301b40cb89010032157401c800f08a20e74339853d03861b2c61b87470922124c37088c503b6013408a80c4803b240419b803d0bd2029c01c8019006e0334043860b16f5006604080bf0d2a00840408039001e1a542288051000a01cc0518019032e2364055805b1386034c0a680290bd6024c0ad82a70079006601c801d12fe07f40b580190b661e140488082803b012c00e802a80e7029c056807f0072003c29e82bd00a200141e982090d2a029403688bf032e128c37286d903ae0dc43158115113a02a404c808b00e50266209864300820082045c08106d60e9c12581af08920c24390837f0d1d014634a808100a2022c46c40518102026434a868300da22fc02881968133029c056401982d6006203ec07d1459015602a809880a30e3c028404d809a) (ReplayFast.packedGroup 4 0x2184c9004e17ac003803d07e602e430780010b8600d4002830100ee012c042800304d600ba002c007004e17ac01e80010b8600e4001804f001600c2001c0070002009c2f580b90c1e09f401a4001814e028c0218003007200241b5800509fa0d8400080070172183c02080a5120213240a2807b001a0b1403284590052018402a80270bd62f12006c043000600e4004836b000a13f4480807b06c205140068011010e01545da400d800e01040048663004e17ac021800300720dac00284fd120201ec05c84c902b602cc06980c7001a01e400c800e8013001c05c860f007a000c01385eb014a00e448080430ce204e4143805d0c720aec002814509fa01ec6b5800701560122003c027000e1cf40048039004e001c39e80050bd619a432780a51202010c00c801d0026054c4f2401397ea1c245fb401180720014052890100a1001e0138011000e00261bd8048800f021c6c780270bd6029401c890101da005c003836b0011001e480801701da001c00180270bd6029401c866f0d0e07042f98013012e023c04a8005002a01bc0168047004602d2009c007004e17ac0768901002e0a3401385eb014a010c26484e310d2022403a80310cc60092003c0270bd6029448080430992))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21069 : (runProg 6 (evenMask 217) (s21069,get4 s21069 0) p21069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h39 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u64 (R u56 (R u24 Z2849 24) 56) 64)
  have u54 := (R u64 (R u56 (R u24 Z2855 24) 56) 64)
  have u52 := (R u64 (R u56 (R u24 Z2858 24) 56) 64)
  have u40 := (R u64 (R u56 (R u24 Z2860 24) 56) 64)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z5601,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1737,(R Z7434 u80 80),Z1737,Z1737⟩,Z2779⟩,⟨⟨Z163,(R Z4773 u72 72),Z163,Z163⟩,⟨(R u84 Z1031 84),(R Z6110 u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z7777 u54 54) u108 108),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u24 Z370 24),Z4932,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1347,(R Z6586 u55 55),Z1347,Z1347⟩,Z2249,Z3503⟩,⟨⟨Z565,Z5209,Z565,Z565⟩,⟨(R u93 Z1490 93),Z7042,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z792,Z5687,Z792,Z792⟩,⟨(R Z1812 u103 103),(R (R (R Z7463 u40 40) u54 54) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z221 65),(R Z4816 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1106 24),(R Z6218 u55 55),(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2133,Z3321⟩,⟨⟨Z485,Z5010,Z485,Z485⟩,⟨Z1380,Z6721,Z1380,Z1380⟩,(R u109 Z2321 109),Z3589⟩,⟨⟨Z582,Z5251,Z582,Z582⟩,⟨(R u93 Z1528 93),(R Z7137 u40 40),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2518 113),(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R Z5935 u54 54),Z883,Z883⟩,⟨Z1857,(R (R Z7540 u40 40) u52 52),Z1857,Z1857⟩,Z2997⟩,⟨⟨Z291,(R Z4849 u72 72),Z291,Z291⟩,⟨Z1193,(R Z6343 u80 80),Z1193,Z1193⟩,(R Z2185 u108 108),Z3378⟩,⟨⟨Z506,Z5089,Z506,Z506⟩,⟨Z1416,(R (R Z6786 u80 80) u108 108),Z1416,Z1416⟩,(R u109 Z2356 109),Z3671⟩,⟨⟨Z618,Z5432,Z618,Z618⟩,⟨(R u93 Z1581 93),(R Z7192 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z4050⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4746 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z959 u20 20),Z6018,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1946 u40 40),(R (R Z7705 u40 40) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u124 Z3080 124)⟩,⟨⟨Z321,Z4904,Z321,Z321⟩,⟨(R u29 Z1266 29),Z6498,(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2215,Z3458⟩,⟨⟨Z539,Z5136,Z539,Z539⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z6941 u54 54) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u45 (R u39 Z2397 39) 45),Z3735⟩,⟨⟨(R Z718 u80 80),Z5515,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z7299 u40 40) u80 80),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2617 113),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z780,Z5612,Z780,Z780⟩,⟨Z1754,(R Z7444 u80 80),Z1754,Z1754⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z167 u20 20),(R Z4779 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z6138 u40 40),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z7797 u40 40) u52 52) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4966,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z6614 u40 40) u55 55),Z1354,Z1354⟩,(R Z2266 u60 60),Z3550⟩,⟨⟨Z569,Z5216,Z569,Z569⟩,⟨(R u93 Z1496 93),Z7059,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2497 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4518,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z796,Z5712,Z796,Z796⟩,⟨(R Z1817 u103 103),(R (R Z7477 u52 52) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2973 124)⟩,⟨⟨Z247,(R Z4824 u72 72),Z247,Z247⟩,⟨(R Z1143 u88 88),(R Z6262 u40 40),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2147,Z3335⟩,⟨⟨Z491,Z5036,Z491,Z491⟩,⟨Z1386,(R Z6726 u54 54),Z1386,Z1386⟩,(R (R u109 Z2328 109) u125 125),Z3595⟩,⟨⟨Z586,Z5261,Z586,Z586⟩,⟨(R u93 Z1532 93),(R (R Z7145 u40 40) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2522,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4704,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u20 20),Z5966,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1866 u108 108),(R Z7544 u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R Z295 u72 72),(R Z4854 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1200,(R Z6374 u108 108),Z1200,Z1200⟩,Z2189,Z3405⟩,⟨⟨Z510,Z5095,Z510,Z510⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6832 u108 108),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 Z2360 109),Z3680⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5455,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),(R Z7199 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2589 49),Z4078⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4754 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z968 84),Z6038,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1962,(R Z7733 u40 40),Z1962,Z1962⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4911,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z6514 u54 54),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2233,Z3464⟩,⟨⟨Z544,Z5142,Z544,Z544⟩,⟨(R u124 Z1458 124),(R Z6966 u54 54),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u127 (R u109 Z2420 109) 127),Z3756⟩,⟨⟨Z722,Z5530,Z722,Z722⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z7345 u40 40),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u124 (R u84 Z2669 84) 124),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z784,Z5636,Z784,Z784⟩,⟨Z1761,(R (R Z7448 u54 54) u80 80),Z1761,Z1761⟩,(R u127 Z2831 127)⟩,⟨⟨(R u84 Z181 84),(R Z4802 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1044 29),(R Z6150 u54 54),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,(R (R Z7810 u40 40) u54 54),Z2083,Z2083⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4982,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,(R (R Z6654 u52 52) u54 54),Z1359,Z1359⟩,(R u45 Z2306 45),Z3574⟩,⟨⟨Z574,Z5229,Z574,Z574⟩,⟨(R u29 Z1504 29),Z7066,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2510 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4532,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z802,Z5720,Z802,Z802⟩,⟨Z1827,(R Z7493 u40 40),Z1827,Z1827⟩,(R u124 Z2983 124)⟩,⟨⟨Z267,(R Z4831 u72 72),Z267,Z267⟩,⟨(R Z1147 u88 88),(R Z6278 u55 55),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2158,Z3352⟩,⟨⟨Z497,Z5061,Z497,Z497⟩,⟨Z1403,(R Z6757 u108 108),Z1403,Z1403⟩,(R u45 Z2332 45),Z3633⟩,⟨⟨Z594,Z5272,Z594,Z594⟩,⟨(R u93 Z1536 93),(R Z7156 u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2549 113),(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4737 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z924 84),Z5986,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7588,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R Z299 u72 72),(R Z4869 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6410,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,Z2199,Z3433⟩,⟨⟨Z519,Z5104,Z519,Z519⟩,⟨(R u84 Z1444 84),(R Z6850 u52 52),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2364 109),Z3716⟩,⟨⟨Z671,Z5462,Z671,Z671⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7248,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2603 113),Z4116⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4758 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,Z6066,Z988,Z988⟩,⟨Z1966,(R (R Z7741 u40 40) u108 108),Z1966,Z1966⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R Z352 u103 103),Z4916,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,(R Z6542 u108 108),Z1315,Z1315⟩,(R Z2238 u108 108),Z3489⟩,⟨⟨Z548,Z5152,Z548,Z548⟩,⟨(R u29 Z1473 29),(R Z7002 u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u64 Z2451 64),Z3761⟩,⟨⟨Z746,Z5537,Z746,Z746⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7377 u52 52) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2719 113),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4426,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z788,Z5658,Z788,Z788⟩,⟨(R u39 Z1770 39),(R (R Z7454 u80 80) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z189 u72 72),(R Z4807 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1082 93),Z6198,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),(R (R Z7844 u54 54) u55 55),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z472,Z5003,Z472,Z472⟩,⟨Z1368,(R Z6678 u54 54),Z1368,Z1368⟩,(R u109 Z2315 109),Z3581⟩,⟨⟨Z578,Z5241,Z578,Z578⟩,⟨(R u29 Z1508 29),(R Z7087 u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2514 113),(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4548,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5736,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z7531 u40 40),Z1850,Z1850⟩,(R u124 Z2987 124)⟩,⟨⟨Z281,(R Z4840 u72 72),Z281,Z281⟩,⟨Z1165,(R (R Z6322 u80 80) u108 108),Z1165,Z1165⟩,Z2180,Z3359⟩,⟨⟨Z502,Z5067,Z502,Z502⟩,⟨Z1410,(R Z6782 u80 80),Z1410,Z1410⟩,(R u45 Z2336 45),Z3644⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5292,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1564 29),(R Z7181 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2553 113),(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4741 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,(R Z6002 u108 108),Z934,Z934⟩,⟨(R Z1920 u103 103),(R (R Z7613 u54 54) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u39 Z309 39),(R Z4887 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z6426 u52 52),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,Z2209,Z3452⟩,⟨⟨Z531,Z5125,Z531,Z531⟩,⟨(R u84 Z1450 84),(R Z6876 u54 54),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 (R u39 Z2384 39) 45),Z3724⟩,⟨⟨Z695,Z5494,Z695,Z695⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z7284 u54 54),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,(R u113 Z2613 113),Z4132⟩⟩,⟨⟨⟨Z141,(R Z4766 u72 72),Z141,Z141⟩,⟨(R u84 Z1024 84),(R Z6082 u54 54),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1974,(R Z7761 u54 54),Z1974,Z1974⟩,Z3201⟩,⟨⟨(R u24 Z359 24),Z4926,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1327,(R Z6570 u40 40),Z1327,Z1327⟩,Z2243,Z3496⟩,⟨⟨Z561,Z5163,Z561,Z561⟩,⟨(R u93 Z1485 93),(R (R Z7016 u52 52) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2483 u80 80) u108 108),Z3854⟩,⟨⟨Z768,Z5591,Z768,Z768⟩,⟨Z1723,(R Z7390 u54 54),Z1723,Z1723⟩,Z2769,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z5602,Z776,Z776⟩,⟨Z1749,(R Z7435 u80 80),Z1749,Z1749⟩,Z2780⟩,⟨⟨(R Z164 u20 20),(R Z4774 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1035 84),Z6118,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u55 55),(R (R Z7778 u55 55) u108 108),(R (R (R u39 Z2001 39) u40 40) u55 55),(R (R (R u39 Z2001 39) u40 40) u55 55)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z375 u40 40),Z4935,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1349,(R (R Z6602 u40 40) u108 108),Z1349,Z1349⟩,Z2251,Z3505⟩,⟨⟨Z566,Z5211,Z566,Z566⟩,⟨(R u93 Z1491 93),(R Z7046 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2490 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z793,Z5708,Z793,Z793⟩,⟨(R Z1813 u103 103),(R (R Z7466 u40 40) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z227 65),(R Z4817 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1107 24),Z6222,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2136,Z3325⟩,⟨⟨Z486,Z5022,Z486,Z486⟩,⟨Z1383,Z6722,Z1383,Z1383⟩,(R u109 Z2322 109),Z3591⟩,⟨⟨Z583,Z5256,Z583,Z583⟩,⟨(R u93 Z1529 93),(R Z7138 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2519 113),(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z5954,Z901,Z901⟩,⟨Z1860,(R (R Z7541 u40 40) u54 54),Z1860,Z1860⟩,Z2999⟩,⟨⟨Z292,(R Z4850 u72 72),Z292,Z292⟩,⟨(R Z1195 u88 88),Z6362,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2186 u108 108),Z3382⟩,⟨⟨Z507,Z5090,Z507,Z507⟩,⟨Z1419,(R (R Z6788 u54 54) u80 80),Z1419,Z1419⟩,(R u109 Z2357 109),Z3672⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5443,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),(R (R Z7195 u80 80) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2558 113),Z4054⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4749 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z960 u20 20),Z6022,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z7713 u54 54) u108 108),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,(R u124 Z3082 124)⟩,⟨⟨Z340,Z4906,Z340,Z340⟩,⟨(R u93 Z1281 93),(R Z6502 u40 40),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2229,Z3460⟩,⟨⟨Z541,Z5138,Z541,Z541⟩,⟨(R u124 Z1455 124),(R Z6944 u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2409 109),Z3738⟩,⟨⟨(R Z719 u80 80),Z5519,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7300 u80 80) u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u124 Z2662 124),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4336,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z781,Z5619,Z781,Z781⟩,⟨Z1755,(R (R Z7445 u40 40) u80 80),Z1755,Z1755⟩,(R Z2784 u120 120)⟩,⟨⟨(R u84 Z175 84),(R Z4782 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1039 84),(R Z6139 u40 40),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z7798 u40 40) u54 54) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4968,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R (R Z6630 u52 52) u108 108),Z1355,Z1355⟩,(R Z2267 u60 60),Z3566⟩,⟨⟨Z570,Z5220,Z570,Z570⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7060 u40 40),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2506 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4520,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z797,Z5715,Z797,Z797⟩,⟨Z1818,(R (R Z7481 u54 54) u80 80),Z1818,Z1818⟩,(R u124 Z2975 124)⟩,⟨⟨Z261,(R Z4827 u72 72),Z261,Z261⟩,⟨(R Z1144 u88 88),(R Z6266 u108 108),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2150,Z3337⟩,⟨⟨Z492,Z5049,Z492,Z492⟩,⟨Z1394,Z6748,Z1394,Z1394⟩,Z2329,Z3613⟩,⟨⟨Z588,Z5262,Z588,Z588⟩,⟨(R u93 Z1533 93),(R (R Z7148 u40 40) u55 55),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2530 49),(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4733 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z920 84),(R Z5970 u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1867,(R (R Z7547 u54 54) u108 108),Z1867,Z1867⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z296 u72 72),(R Z4857 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 Z1204 24),(R Z6378 u52 52),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2191,Z3417⟩,⟨⟨Z511,Z5096,Z511,Z511⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6840 u40 40),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 Z2361 109),Z3684⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5457,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7200 u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2590 49),Z4080⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4755 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),(R Z6042 u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1963,(R Z7735 u52 52),Z1963,Z1963⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4912,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R Z6518 u55 55),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2235,Z3467⟩,⟨⟨Z545,Z5143,Z545,Z545⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z6987 u54 54),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u109 Z2421 109),Z3758⟩,⟨⟨Z724,Z5533,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7346 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R u84 Z2674 84) 124),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4381,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,Z5645,Z785,Z785⟩,⟨Z1762,(R Z7450 u80 80),Z1762,Z1762⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z182,(R Z4803 u72 72),Z182,Z182⟩,⟨(R u93 Z1070 93),(R Z6154 u55 55),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R (R Z7824 u54 54) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z455,Z4985,Z455,Z455⟩,⟨Z1360,(R (R Z6658 u52 52) u55 55),Z1360,Z1360⟩,(R u45 Z2312 45),Z3575⟩,⟨⟨Z575,Z5233,Z575,Z575⟩,⟨(R u29 Z1505 29),(R (R Z7074 u40 40) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2511 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z803,Z5723,Z803,Z803⟩,⟨Z1833,(R Z7514 u40 40),Z1833,Z1833⟩,(R u124 Z2984 124)⟩,⟨⟨Z268,(R Z4833 u72 72),Z268,Z268⟩,⟨Z1148,(R Z6294 u80 80),Z1148,Z1148⟩,Z2159,Z3353⟩,⟨⟨Z498,Z5062,Z498,Z498⟩,⟨Z1407,(R Z6764 u80 80),Z1407,Z1407⟩,(R u45 Z2333 45),Z3639⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨Z1552,(R Z7165 u54 54),Z1552,Z1552⟩,(R u113 Z2550 113),(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4738 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z925 84),Z5990,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7598 u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨Z300,(R Z4871 u72 72),Z300,Z300⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6414,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,Z2203,Z3434⟩,⟨⟨Z522,Z5115,Z522,Z522⟩,⟨(R u124 Z1446 124),(R (R Z6856 u40 40) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2365 109),Z3719⟩,⟨⟨Z682,Z5466,Z682,Z682⟩,⟨Z1606,(R Z7259 u52 52),Z1606,Z1606⟩,(R u113 Z2604 113),Z4122⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4759 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1018 84),(R Z6070 u40 40),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1968,(R (R Z7742 u40 40) u52 52),Z1968,Z1968⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z354,Z4919,Z354,Z354⟩,⟨Z1321,(R Z6546 u52 52),Z1321,Z1321⟩,(R Z2239 u108 108),Z3491⟩,⟨⟨Z551,Z5155,Z551,Z551⟩,⟨(R u29 Z1476 29),(R Z7003 u52 52),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u64 Z2454 64),Z3763⟩,⟨⟨Z747,Z5540,Z747,Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7380 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2720 113),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4428,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z789,Z5661,Z789,Z789⟩,⟨Z1789,(R (R Z7455 u52 52) u80 80),Z1789,Z1789⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z195 1),(R Z4808 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R Z6202 u40 40),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),(R Z7846 u54 54),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3317⟩,⟨⟨Z475,Z5005,Z475,Z475⟩,⟨Z1369,(R Z6681 u54 54),Z1369,Z1369⟩,(R u109 Z2317 109),Z3582⟩,⟨⟨Z579,Z5245,Z579,Z579⟩,⟨(R u29 Z1509 29),(R Z7088 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2515 113),(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5738,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R Z7532 u108 108),Z1851,Z1851⟩,(R u124 Z2988 124)⟩,⟨⟨Z282,(R Z4843 u72 72),Z282,Z282⟩,⟨Z1187,(R (R Z6326 u52 52) u80 80),Z1187,Z1187⟩,Z2182,Z3366⟩,⟨⟨Z503,Z5068,Z503,Z503⟩,⟨Z1411,(R Z6783 u80 80),Z1411,Z1411⟩,(R u45 Z2337 45),Z3647⟩,⟨⟨(R Z615 u108 108),Z5420,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1565 29),(R Z7183 u54 54),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2554 113),(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4742 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,(R Z6006 u52 52),Z936,Z936⟩,⟨Z1924,(R Z7625 u54 54),Z1924,Z1924⟩,(R u127 Z3037 127)⟩,⟨⟨(R u39 Z310 39),(R Z4889 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z6430 u54 54),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,Z2211,Z3454⟩,⟨⟨Z534,Z5127,Z534,Z534⟩,⟨Z1451,(R Z6910 u108 108),Z1451,Z1451⟩,(R u45 Z2386 45),Z3725⟩,⟨⟨Z696,Z5510,Z696,Z696⟩,⟨(R u64 Z1625 64),(R Z7285 u54 54),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u113 Z2614 113),Z4146⟩⟩,⟨⟨⟨Z152,(R Z4769 u72 72),Z152,Z152⟩,⟨(R u84 Z1025 84),(R Z6086 u55 55),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1975,(R (R Z7769 u40 40) u108 108),Z1975,Z1975⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u24 Z361 24),Z4928,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1330,(R Z6574 u108 108),Z1330,Z1330⟩,Z2244,Z3498⟩,⟨⟨Z562,Z5172,Z562,Z562⟩,⟨(R u93 Z1486 93),(R (R Z7022 u52 52) u54 54),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3855⟩,⟨⟨(R Z771 u80 80),Z5592,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1734,(R (R Z7403 u40 40) u80 80),Z1734,Z1734⟩,Z2770,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4330,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,Z5603,Z778,Z778⟩,⟨Z1750,(R (R Z7437 u80 80) u108 108),Z1750,Z1750⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z165 u20 20),(R Z4775 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6130,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u55 55),(R (R Z7782 u52 52) u54 54),(R (R (R u39 Z2002 39) u40 40) u55 55),(R (R (R u39 Z2002 39) u40 40) u55 55)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z408 1),Z4955,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R (R Z6606 u40 40) u52 52),Z1352,Z1352⟩,Z2253,Z3506⟩,⟨⟨Z567,Z5213,Z567,Z567⟩,⟨(R u93 Z1493 93),(R Z7053 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2492 49),Z3868⟩⟩,⟨⟨⟨Z35,Z4492,Z35,Z35⟩,⟨Z794,Z5710,Z794,Z794⟩,⟨(R Z1814 u103 103),(R (R (R Z7469 u54 54) u80 80) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2946⟩,⟨⟨(R u65 Z233 65),(R Z4820 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R Z6234 u80 80),Z1140,Z1140⟩,Z2138,Z3328⟩,⟨⟨Z488,Z5023,Z488,Z488⟩,⟨Z1384,(R Z6723 u40 40),Z1384,Z1384⟩,(R u109 Z2324 109),Z3593⟩,⟨⟨Z584,Z5258,Z584,Z584⟩,⟨(R u93 Z1530 93),(R Z7139 u52 52),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2520 113),(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z904 u20 20),Z5958,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1863,(R (R Z7542 u40 40) u55 55),Z1863,Z1863⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z293,(R Z4852 u72 72),Z293,Z293⟩,⟨(R Z1196 u88 88),Z6366,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2187,Z3393⟩,⟨⟨Z508,Z5091,Z508,Z508⟩,⟨Z1425,(R Z6791 u80 80),Z1425,Z1425⟩,(R u109 Z2358 109),Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5445,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7196 u52 52) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2574,Z4056⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4751 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z962,Z6030,Z962,Z962⟩,⟨Z1954,(R (R Z7714 u55 55) u108 108),Z1954,Z1954⟩,(R u124 Z3087 124)⟩,⟨⟨Z343,Z4909,Z343,Z343⟩,⟨(R u93 Z1286 93),(R Z6506 u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2231,Z3462⟩,⟨⟨Z542,Z5139,Z542,Z542⟩,⟨(R u84 Z1456 84),(R Z6951 u40 40),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u127 (R u109 Z2411 109) 127),Z3739⟩,⟨⟨(R Z720 u80 80),Z5521,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z7305 u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u124 (R u84 Z2663 84) 124),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4346,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,Z5623,Z782,Z782⟩,⟨Z1756,(R (R Z7446 u80 80) u108 108),Z1756,Z1756⟩,(R Z2786 u120 120)⟩,⟨⟨Z176,(R Z4799 u72 72),Z176,Z176⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z6142 u108 108),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7800 u40 40) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4973,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R Z6634 u54 54) u108 108),Z1356,Z1356⟩,(R u45 Z2298 45),Z3570⟩,⟨⟨Z572,Z5222,Z572,Z572⟩,⟨(R u29 Z1501 29),(R Z7061 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2507 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4526,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z798,Z5718,Z798,Z798⟩,⟨Z1820,(R (R Z7484 u55 55) u80 80),Z1820,Z1820⟩,(R u124 Z2976 124)⟩,⟨⟨Z262,(R Z4828 u72 72),Z262,Z262⟩,⟨(R Z1145 u88 88),(R Z6270 u52 52),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2151,Z3339⟩,⟨⟨Z495,Z5058,Z495,Z495⟩,⟨Z1400,(R Z6749 u80 80),Z1400,Z1400⟩,(R u45 Z2330 45),Z3620⟩,⟨⟨Z590,Z5263,Z590,Z590⟩,⟨(R u93 Z1534 93),(R Z7149 u40 40),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2531 49),(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4734 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z921 84),Z5974,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1868 u108 108),(R (R Z7548 u55 55) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z297 u72 72),(R Z4862 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z6382 u54 54),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,Z2197,Z3427⟩,⟨⟨Z512,Z5097,Z512,Z512⟩,⟨Z1442,(R Z6842 u52 52),Z1442,Z1442⟩,(R u109 Z2362 109),Z3708⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5458,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R Z7207 u40 40),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2591 49),Z4096⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4756 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z6050,Z979,Z979⟩,⟨Z1964,(R Z7736 u54 54),Z1964,Z1964⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4914,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,Z6534,Z1304,Z1304⟩,(R Z2236 u108 108),Z3471⟩,⟨⟨Z546,Z5146,Z546,Z546⟩,⟨(R u29 Z1468 29),Z6992,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3759⟩,⟨⟨Z729,Z5535,Z729,Z729⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7353,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2708 113),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z786,Z5654,Z786,Z786⟩,⟨Z1763,(R Z7451 u80 80),Z1763,Z1763⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z183 84),(R Z4804 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1076 93),(R Z6174 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2096 45),(R (R Z7825 u54 54) u108 108),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z459,Z4991,Z459,Z459⟩,⟨Z1362,(R Z6662 u52 52),Z1362,Z1362⟩,(R u109 Z2313 109),Z3577⟩,⟨⟨Z576,Z5236,Z576,Z576⟩,⟨(R u29 Z1506 29),(R (R Z7075 u80 80) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2512 113),(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5732,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,Z7522,Z1847,Z1847⟩,(R u124 Z2985 124)⟩,⟨⟨Z269,(R Z4836 u72 72),Z269,Z269⟩,⟨(R u24 Z1154 24),(R Z6310 u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2171,Z3355⟩,⟨⟨Z499,Z5064,Z499,Z499⟩,⟨Z1408,Z6768,Z1408,Z1408⟩,(R u45 Z2334 45),Z3641⟩,⟨⟨Z605,Z5279,Z605,Z605⟩,⟨Z1553,(R Z7173 u80 80),Z1553,Z1553⟩,(R u113 Z2551 113),(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4739 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z5994,Z926,Z926⟩,⟨(R u109 Z1905 109),(R Z7599 u52 52),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u39 Z304 39),(R Z4874 u72 72),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u24 Z1215 24),(R Z6418 u40 40),(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2204,Z3439⟩,⟨⟨Z524,Z5116,Z524,Z524⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6863 u52 52) u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,Z2382,Z3721⟩,⟨⟨Z693,Z5474,Z693,Z693⟩,⟨Z1618,(R (R Z7265 u40 40) u108 108),Z1618,Z1618⟩,(R u113 Z2605 113),Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4761 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),(R Z6071 u40 40),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1969,(R (R Z7748 u52 52) u108 108),Z1969,Z1969⟩,Z3158⟩,⟨⟨(R u24 Z356 24),Z4924,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1322,(R Z6550 u54 54),Z1322,Z1322⟩,(R Z2240 u108 108),Z3493⟩,⟨⟨Z559,Z5158,Z559,Z559⟩,⟨(R u29 Z1483 29),(R Z7004 u54 54),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2457 u40 40),Z3823⟩,⟨⟨Z748,Z5553,Z748,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7383 u52 52) u54 54),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2731 u125 125),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z790,Z5674,Z790,Z790⟩,⟨Z1800,(R Z7459 u80 80),Z1800,Z1800⟩,(R u113 Z2933 113)⟩,⟨⟨(R u1 Z213 1),(R Z4811 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R Z6210 u52 52),Z1095,Z1095⟩,(R u109 Z2121 109),Z3319⟩,⟨⟨Z478,Z5006,Z478,Z478⟩,⟨Z1374,(R Z6682 u54 54),Z1374,Z1374⟩,(R u109 Z2318 109),Z3585⟩,⟨⟨Z580,Z5247,Z580,Z580⟩,⟨(R u29 Z1510 29),(R Z7121 u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2516 113),(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4584,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5741,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1854,(R Z7533 u52 52),Z1854,Z1854⟩,Z2990⟩,⟨⟨Z283,(R Z4844 u72 72),Z283,Z283⟩,⟨Z1190,(R (R Z6330 u54 54) u80 80),Z1190,Z1190⟩,(R Z2183 u108 108),Z3373⟩,⟨⟨Z504,Z5071,Z504,Z504⟩,⟨Z1413,(R Z6784 u80 80),Z1413,Z1413⟩,(R u45 Z2338 45),Z3649⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5426,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),Z7185,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2555 113),(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4744 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z954,(R Z6010 u54 54),Z954,Z954⟩,⟨Z1931,Z7688,Z1931,Z1931⟩,(R u127 Z3042 127)⟩,⟨⟨Z314,(R Z4892 u72 72),Z314,Z314⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z6434 u55 55),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,Z2212,Z3455⟩,⟨⟨Z536,Z5131,Z536,Z536⟩,⟨(R u124 Z1452 124),(R Z6926 u52 52),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 (R u39 Z2393 39) 45),Z3732⟩,⟨⟨Z714,Z5512,Z714,Z714⟩,⟨(R u64 (R u24 Z1626 24) 64),(R Z7296 u80 80),(R u64 (R u24 Z1626 24) 64),(R u64 (R u24 Z1626 24) 64)⟩,(R u113 Z2615 113),Z4148⟩⟩,⟨⟨⟨Z159,(R Z4770 u72 72),Z159,Z159⟩,⟨(R u84 Z1029 84),Z6102,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u39 Z1990 39),(R (R Z7770 u40 40) u52 52),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u24 Z365 24),Z4930,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1332,(R Z6578 u52 52),Z1332,Z1332⟩,Z2246,Z3500⟩,⟨⟨Z563,Z5176,Z563,Z563⟩,⟨(R u93 Z1487 93),(R Z7029 u54 54),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2485 u80 80) u128 128),Z3856⟩,⟨⟨(R Z772 u80 80),Z5596,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1735,(R Z7409 u80 80),Z1735,Z1735⟩,Z2777,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,Z5606,Z779,Z779⟩,⟨Z1752,(R Z7442 u80 80),Z1752,Z1752⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z166 u20 20),(R Z4778 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6134,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2067,(R Z7789 u54 54),Z2067,Z2067⟩,(R u127 Z3255 127)⟩,⟨⟨Z429,Z4960,Z429,Z429⟩,⟨Z1353,(R (R Z6610 u40 40) u54 54),Z1353,Z1353⟩,Z2255,Z3547⟩,⟨⟨Z568,Z5215,Z568,Z568⟩,⟨(R u93 Z1494 93),Z7057,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2494 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4516,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,Z5711,Z795,Z795⟩,⟨Z1815,(R (R Z7472 u80 80) u108 108),Z1815,Z1815⟩,Z2965⟩,⟨⟨Z244,(R Z4821 u72 72),Z244,Z244⟩,⟨(R Z1142 u88 88),Z6242,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2146,Z3333⟩,⟨⟨Z489,Z5027,Z489,Z489⟩,⟨Z1385,(R Z6724 u108 108),Z1385,Z1385⟩,(R u109 Z2326 109),Z3594⟩,⟨⟨Z585,Z5259,Z585,Z585⟩,⟨(R u93 Z1531 93),Z7143,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2521 113),(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4702,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u20 20),Z5962,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1865 u108 108),(R Z7543 u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z294 u72 72),(R Z4853 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1198 u88 88),(R Z6370 u40 40),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R Z2188 u108 108),Z3401⟩,⟨⟨Z509,Z5093,Z509,Z509⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6798 u40 40),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2359 109),Z3679⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5447,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z7197 u54 54) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2575,Z4076⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4753 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z967 84),Z6034,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1957,(R Z7725 u54 54),Z1957,Z1957⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z347 u72 72),Z4910,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),(R Z6510 u52 52),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2232,Z3463⟩,⟨⟨Z543,Z5141,Z543,Z543⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6954 u54 54),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u109 Z2412 109),Z3741⟩,⟨⟨(R Z721 u80 80),Z5526,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z7312 u40 40),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u124 Z2668 124),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,Z5632,Z783,Z783⟩,⟨Z1759,(R (R Z7447 u52 52) u80 80),Z1759,Z1759⟩,(R u127 Z2828 127)⟩,⟨⟨(R u84 Z177 84),(R Z4800 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z6146 u52 52),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7801 u40 40) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4980,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R (R Z6638 u55 55) u108 108),Z1357,Z1357⟩,(R u45 Z2299 45),Z3572⟩,⟨⟨Z573,Z5224,Z573,Z573⟩,⟨(R u29 Z1503 29),(R Z7062 u52 52),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2509 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4528,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z799,Z5719,Z799,Z799⟩,⟨Z1822,(R Z7486 u80 80),Z1822,Z1822⟩,Z2979⟩,⟨⟨Z263,(R Z4829 u72 72),Z263,Z263⟩,⟨Z1146,(R Z6274 u54 54),Z1146,Z1146⟩,Z2152,Z3351⟩,⟨⟨Z496,Z5060,Z496,Z496⟩,⟨Z1402,Z6753,Z1402,Z1402⟩,(R u45 Z2331 45),Z3632⟩,⟨⟨Z593,Z5266,Z593,Z593⟩,⟨(R u93 Z1535 93),(R (R Z7152 u52 52) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2532 49),(R Z4008 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4736 u72 72),Z88,Z88⟩,⟨(R u84 Z922 84),Z5978,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1870 u108 108),(R Z7559 u54 54),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨Z298,(R Z4863 u72 72),Z298,Z298⟩,⟨(R u24 Z1209 24),(R Z6386 u55 55),(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2198,Z3430⟩,⟨⟨Z518,Z5100,Z518,Z518⟩,⟨(R u124 Z1443 124),(R Z6848 u40 40),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2363 109),Z3715⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5459,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7241 u108 108),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2602 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4757 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z6062,Z980,Z980⟩,⟨Z1965,(R Z7737 u55 55),Z1965,Z1965⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4915,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,(R Z6538 u40 40),Z1307,Z1307⟩,(R Z2237 u108 108),Z3488⟩,⟨⟨Z547,Z5150,Z547,Z547⟩,⟨(R u29 Z1472 29),(R Z6996 u54 54),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2435,Z3760⟩,⟨⟨Z745,Z5536,Z745,Z745⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7364 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2714 113),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4383,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,Z5657,Z787,Z787⟩,⟨Z1765,(R (R Z7453 u40 40) u80 80),Z1765,Z1765⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z187 84),(R Z4806 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1077 93),Z6178,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),(R (R Z7835 u52 52) u54 54),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z471,Z5002,Z471,Z471⟩,⟨Z1365,(R Z6666 u52 52),Z1365,Z1365⟩,(R u109 Z2314 109),Z3578⟩,⟨⟨Z577,Z5240,Z577,Z577⟩,⟨(R u29 Z1507 29),(R Z7080 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2513 113),(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1848,(R Z7523 u40 40),Z1848,Z1848⟩,(R u124 Z2986 124)⟩,⟨⟨Z270,(R Z4838 u72 72),Z270,Z270⟩,⟨Z1160,(R (R Z6318 u40 40) u80 80),Z1160,Z1160⟩,Z2172,Z3357⟩,⟨⟨Z501,Z5066,Z501,Z501⟩,⟨Z1409,(R Z6772 u108 108),Z1409,Z1409⟩,(R u45 Z2335 45),Z3642⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5283,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),Z7177,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2552 113),(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4740 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,(R Z5998 u40 40),Z927,Z927⟩,⟨(R u109 Z1906 109),(R (R Z7605 u40 40) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z3034 124)⟩,⟨⟨Z308,(R Z4884 u72 72),Z308,Z308⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z6422 u108 108),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,Z2207,Z3451⟩,⟨⟨Z528,Z5121,Z528,Z528⟩,⟨(R u124 Z1449 124),(R (R Z6869 u52 52) u54 54),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2383 45),Z3722⟩,⟨⟨Z694,Z5475,Z694,Z694⟩,⟨(R u24 Z1623 24),(R Z7275 u108 108),(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u113 Z2612 113),Z4130⟩⟩,⟨⟨⟨Z139,(R Z4763 u72 72),Z139,Z139⟩,⟨(R u84 Z1023 84),(R Z6078 u52 52),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1972,(R (R Z7749 u54 54) u108 108),Z1972,Z1972⟩,(R Z3183 u54 54)⟩,⟨⟨Z358,Z4925,Z358,Z358⟩,⟨Z1323,(R Z6554 u55 55),Z1323,Z1323⟩,Z2241,Z3495⟩,⟨⟨Z560,Z5159,Z560,Z560⟩,⟨(R u93 Z1484 93),(R (R Z7010 u40 40) u52 52),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2482 u108 108) u128 128),Z3830⟩,⟨⟨Z750,Z5572,Z750,Z750⟩,⟨Z1712,(R (R Z7384 u52 52) u55 55),Z1712,Z1712⟩,Z2768,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,Z5678,Z791,Z791⟩,⟨Z1811,(R (R (R Z7461 u40 40) u80 80) u108 108),Z1811,Z1811⟩,(R u113 Z2934 113)⟩,⟨⟨Z218,(R Z4815 u72 72),Z218,Z218⟩,⟨(R u24 Z1096 24),(R Z6214 u54 54),(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u109 Z2122 109),Z3320⟩,⟨⟨Z483,Z5007,Z483,Z483⟩,⟨Z1377,(R Z6683 u54 54),Z1377,Z1377⟩,(R u109 Z2319 109),Z3586⟩,⟨⟨Z581,Z5249,Z581,Z581⟩,⟨(R u93 Z1527 93),Z7128,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2517 113),(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5745,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R (R Z7539 u40 40) u108 108),Z1856,Z1856⟩,Z2991⟩,⟨⟨Z290,(R Z4847 u72 72),Z290,Z290⟩,⟨Z1192,(R Z6341 u80 80),Z1192,Z1192⟩,(R Z2184 u108 108),Z3375⟩,⟨⟨Z505,Z5088,Z505,Z505⟩,⟨Z1414,(R (R Z6785 u40 40) u80 80),Z1414,Z1414⟩,(R u45 Z2339 45),Z3651⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5431,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R Z7191 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2556 113),(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4745 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z957 u20 20),(R Z6014 u55 55),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z7699 u52 52),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u39 Z320 39),(R Z4896 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1255 29),Z6442,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2214,Z3456⟩,⟨⟨Z537,Z5132,Z537,Z537⟩,⟨(R u84 Z1453 84),(R (R Z6938 u40 40) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2395 45),Z3733⟩,⟨⟨Z715,Z5514,Z715,Z715⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7298 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2616 113),Z4152⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4772 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1030 84),Z6106,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u55 55),(R (R Z7776 u52 52) u108 108),(R (R (R u39 Z1998 39) u40 40) u55 55),(R (R (R u39 Z1998 39) u40 40) u55 55)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u24 Z367 24),Z4931,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1343,(R Z6582 u54 54),Z1343,Z1343⟩,Z2247,Z3501⟩,⟨⟨Z564,Z5185,Z564,Z564⟩,⟨(R u93 Z1489 93),Z7037,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3857⟩,⟨⟨(R Z773 u80 80),Z5599,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1736,(R Z7421 u80 80),Z1736,Z1736⟩,Z2778,Z4314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21069 ok21069)
